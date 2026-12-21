import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block025
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block026
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block022

section FileGBBatch
/-!
# 多包联合升段
整数张量在任意加法交换群上都有显式逆。前缀与整值共同记价。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Finset
open scoped Classical BigOperators

variable {B J A F : Type} [Fintype B] [Fintype J] [AddCommGroup A] [AddCommGroup F]
  (M : Mixer B)

def gateInverse (c : ℕ) := (M.gate (Row B → ℤ) c).symm unitRow

theorem inverse_map (c : ℕ) (f : A →+ F) (v : Row B → A) (i : Row B) :
    f ((M.gate A c).symm v i) = (M.gate F c).symm (f ∘ v) i := by
  have he : f ∘ (M.gate A c).symm v = (M.gate F c).symm (f ∘ v) := by
    apply (M.gate F c).injective
    rw [AddEquiv.apply_symm_apply]
    funext j
    rw [← M.gate_map c f]
    rw [AddEquiv.apply_symm_apply]
    rfl
  exact congrFun he i

theorem inverse_matrix (c : ℕ) (v : Row B → A) (i : Row B) :
    (M.gate A c).symm v i = ∑ j, M.gateInverse c i j • v j := by
  have h := M.inverse_map c (dot v) unitRow i
  rw [dot_id] at h
  exact h.symm

theorem right_entry (c : ℕ) (i j : Row B) :
    ∑ d, M.entry c i d * M.gateInverse c d j = unitRow i j := by
  have he := congrFun (M.matrix c (M.gateInverse c) i) j
  rw [gateInverse,AddEquiv.apply_symm_apply] at he
  simp only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id] at he
  exact he.symm

theorem left_entry (c : ℕ) (i j : Row B) :
    ∑ d, M.gateInverse c i d * M.entry c d j = unitRow i j := by
  have he := congrFun (M.inverse_matrix c (M.entry c) i) j
  rw [entry,AddEquiv.symm_apply_apply] at he
  simp only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id] at he
  exact he.symm

def weightedRows {I : Type} [Fintype I] [DecidableEq J] (r : J → I → I → ℤ)
    (v : (J → I) → A) (a : J → I) :=
  ∑ b : J → I, (∏ j, r j (a j) (b j)) • v b

theorem product_id {I : Type} [Fintype I] (a b : J → I) :
    ∏ j, unitRow (a j) (b j) = unitRow a b := by
  by_cases h : a = b
  · subst b
    simp [unitRow]
  rw [unitRow,if_neg h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (mem_univ j) (by simp [unitRow,hj])

set_option maxHeartbeats 580000 in
theorem compose_rows {I : Type} [Fintype I] [DecidableEq J] (r s : J → I → I → ℤ)
    (h : ∀ j a b, ∑ d, r j a d * s j d b = unitRow a b) (v : (J → I) → A) :
    weightedRows r (weightedRows s v) = v := by
  funext a
  unfold weightedRows
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have hc (b : J → I) :
      ∑ d : J → I, ((∏ j, r j (a j) (d j)) * ∏ j, s j (d j) (b j)) = unitRow a b := by
    calc
      _ = ∏ j, ∑ d, r j (a j) d * s j d (b j) := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun d _ => Finset.prod_mul_distrib.symm
      _ = unitRow a b := by
        simp_rw [h]
        exact product_id a b
  simp_rw [← Finset.sum_smul,hc]
  simp only [unitRow,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,mem_univ,ite_true]

def backward [DecidableEq J] (c : J → ℕ) (v : (J → Row B) → A) :=
  weightedRows (fun j => M.gateInverse (c j)) v

variable [DecidableEq J] (c : J → ℕ)

theorem undo (v : (J → Row B) → A) : M.backward c (M.tensor c v) = v :=
  compose_rows (fun j => M.gateInverse (c j)) (fun j => M.entry (c j))
    (fun j => M.left_entry (c j)) v

theorem redo (v : (J → Row B) → A) : M.tensor c (M.backward c v) = v :=
  compose_rows (fun j => M.entry (c j)) (fun j => M.gateInverse (c j))
    (fun j => M.right_entry (c j)) v

theorem determine (f : A →+ F) (x y : (J → Row B) → A)
    (h : ∀ a, f (M.tensor c x a) = f (M.tensor c y a)) : ∀ a, f (x a) = f (y a) := by
  have he : M.tensor c (f ∘ x) = M.tensor c (f ∘ y) := by
    funext a
    rw [← M.tensor_map,← M.tensor_map,h a]
  have he' := congrArg (M.backward c) he
  rw [M.undo,M.undo] at he'
  exact fun a => congrFun he' a

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board
open scoped Classical BigOperators

variable {K D : Type} [Field K] [NumberField K] [Fintype D]
  {I : Sector} {b : ℕ} (F : D → Pack K b I)

abbrev Domain := ∀ a, (F a).X
def env : Env (Domain F) := Env.pi fun a => (F a).env

theorem project (a : D) : (env F).Local (F a).env (fun x => x a) :=
  fun _ _ _ h => h a

def raw (a : D) (x : Domain F) := (F a).out (x a)

theorem typed_raw (a : D) : (env F).Typed I (raw F a) :=
  (F a).typed.comp (project F a)

def bundle (g : ∀ a, Test K (F a).env) : Test K (env F) :=
  ∑ a, (g a).pull (project F a)

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

theorem read_group (g : ∀ a, Test K (F a).env) :
    (bundle F g).read L = univ.sup (fun a =>
      ((g a).read L).comap (fun _ x => x a) : D → Read L.series (fun _ => env F)) := by
  simp only [bundle,Test.read_sum,Test.read_pull]

theorem pick {g : ∀ a, Test K (F a).env} {W : World L.series}
    {x : W.Val (fun _ => Domain F)} (h : W.Sees ((bundle F g).read L) x) (a : D) :
    W.Sees ((g a).read L) (fun d w => x d w a) := by
  rw [read_group,World.sees_finset_sup] at h
  exact ((World.sees_comap (.of_forall fun _ => project F a)).mp (h.2 a (mem_univ _))).2

theorem group_cost {Ξ : TestPrice K} (hΞ : Ξ.At v κ) (g : ∀ a, Test K (F a).env) :
    Ξ.cost (bundle F g) = ∑ a, Ξ.cost (g a) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  exact TestPrice.At.cost_pi hΞ g

variable (P : ℕ) [NeZero P] (H t : ℝ)

def prepaid := bundle F (fun a => (F a).all + Plain.prior (F a) P H)

def inspect := bundle F (fun a => Plain.assay (F a) P H t)

theorem seen {W : World L.series} {x : W.Val (fun _ => Domain F)}
    (h : W.Sees ((inspect F P H t).read L) x) (a : D) :
    (W.Sees ((F a).all.read L) (fun d w => x d w a) ∧
      W.At (up H) (fun d w i => modO P (raw F a (x d w) i))) ∧
      W.At (up t) (fun d w => raw F a (x d w)) := by
  have he := pick F L (g := fun a => Plain.assay (F a) P H t) h a
  rw [Plain.read_assay,World.sees_sup,World.sees_sup,World.sees_tap,World.sees_tap] at he
  exact ⟨⟨he.1.1,he.1.2.2⟩,he.2.2⟩

theorem low (a : D) :
    Read.tap (up t) (fun _ => raw F a) ≤ (inspect F P H t).read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,(seen F L P H t hz a).2⟩

theorem high (a : D) :
    Read.tap (up H) (fun _ y i => modO P (raw F a y i)) ≤ (inspect F P H t).read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,(seen F L P H t hz a).1.2⟩

theorem paid : (prepaid F P H).read L ≤ (inspect F P H t).read L := by
  rw [prepaid,read_group]
  refine Read.le_iff.mpr fun W z hz => ?_
  refine World.sees_finset_sup.mpr ⟨hz.assigns,fun a _ => ?_⟩
  refine (World.sees_comap (.of_forall fun _ => project F a)).mpr ⟨hz.assigns,?_⟩
  have ha := (seen F L P H t hz a).1
  rw [Test.read_add,Plain.read_prior,World.sees_sup,World.sees_tap]
  exact ⟨ha.1,ha.1.assigns,ha.2⟩

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E Y : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] [Fintype Y] {I : Sector} {b r : ℕ}
  (M : Mixer B) (c : J → ℕ) (m : J → Bool) (q : J × E → B → ℕ)
  (F : (J → Row B) → Pack K b I) (u : J × E → Period.Band Gal(K/ℚ))
  (β : Module.Basis Y ℤ (𝓞 K))
  (P : ℕ) [NeZero P] (H H₀ t : ℝ) (h R : (J → Row B) → ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

theorem output_eq (a : J → Row B) :
    transformed M c (raw F) a = Terminal.output M c F (fun j (x : Domain F) => x j) a := by
  funext z i
  unfold transformed signal Terminal.output raw Mixer.tensor
  exact sum_congr (congrArg (@Finset.univ (J → Row B)) (Subsingleton.elim _ _)) (fun _ _ => rfl)

def result (a : J → Row B) : Pack K b I where
  X := Domain F
  env := env F
  out := transformed M c (raw F) a
  typed := by
    rw [output_eq]
    exact Terminal.typed M c F (fun j (x : Domain F) => x j) a (project F)
  base := 0
  mark := 0

theorem result_out (a : J → Row B) :
    (result M c F a).out = Terminal.output M c F (fun j (x : Domain F) => x j) a :=
  output_eq M c F a

def peakTest (a : J → Row B) : Test K (env F) :=
  Plain.root (result M c F a) (h a)

theorem peak_read (a : J → Row B) :
    (peakTest M c F h a).read L =
    Read.tap (up (h a)) (fun _ => transformed M c (raw F) a) :=
  Plain.read_root (result M c F a) L (h a)

theorem peak_taps (a : J → Row B) : (peakTest M c F h a).Taps :=
  Plain.root_taps _ _

def finish : Test K (env F) :=
  prepaid F P H₀ + ∑ a, peakTest M c F h a

theorem read_finish :
    (finish M c F P H₀ h).read L =
      tops M c (raw F) h ((prepaid F P H₀).read L) := by
  simp only [finish,Test.read_add,Test.read_sum,peak_read,tops]

theorem recovered {Q : Type} [AddCommGroup Q] (f : 𝓞 K →+ Q)
    {x y : Domain F}
    (ht : ∀ a i, f ((result M c F a).out x i) = f ((result M c F a).out y i)) :
    ∀ a i, f (raw F a x i) = f (raw F a y i) :=
  fun a i => M.determine c f (fun j => raw F j x i) (fun j => raw F j y i)
    (fun j => ht j i) a

theorem recover_full (w : FinPlace K) (N k : ℕ) {x y : Domain F}
    (ht : ∀ a i, Purse.send w N k ((result M c F a).out x i) =
      Purse.send w N k ((result M c F a).out y i)) :
    ∀ a i, Purse.send w N k (raw F a x i) = Purse.send w N k (raw F a y i) :=
  recovered M c F (Purse.send w N k).toAddMonoidHom ht

variable [IsGalois ℚ K]

set_option maxHeartbeats 1250000 in
theorem raise_cost [L.WindowLaws] (U : Band) (hk : 0 < κ)
    (hd : Period.Arch.DisjointTags u)
    (hu : ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hw : ∀ i, Set.Ico (u i).lo (u i).hi ⊆ (U : Set ℝ))
    (hs : U.hi ≤ v.resPrime.val * U.lo)
    (hc : ∀ j, m j = false → (c j).Coprime v.resPrime.val)
    (hr : 1 ≤ r) (hq : ∀ e i, q e i ≤ r)
    (h0 : 0 ≤ t) (hh : ∀ a, t ≤ h a) (hH : ∀ a, h a ≤ H)
    (hT : 0 ≤ H) (hpaid : ∀ a, h a ≤ H₀)
    (ho : ∀ a k j, M.before (m k) (a k) j → h a ≤ h (Function.update a k j))
    (hcop : P.Coprime v.resPrime.val) (hR : ∀ a, log P ≤ R a)
    (hsize : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp (R a))
    (hz : ∀ a, ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (R a-log P))
    (hm : ∀ a, (F a).Marks u (initial q a) (fun I => I.scale κ hk) H) :
    ((finish M c F P H₀ h).read L).cost ≤ ((inspect F P H₀ t).read L).cost +
      Asymptotic.const L.U (b*I.mass * ∑ a, quote M m q u t h R P (Fintype.card Y) a) := by
  rw [read_finish]
  have hl : tops M c (raw F) h ((prepaid F P H₀).read L) ≤
      tops M c (raw F) h ((inspect F P H₀ t).read L) :=
    sup_le_sup (paid F L P H₀ t) le_rfl
  refine (Read.cost_mono hl).trans (sweep M c m q (raw F) u β H t h R L _ H₀ U hk
    (typed_raw F) hd hu hw hs hc hr hq h0 hh hH hT hpaid ho (NeZero.pos P)
    hcop hR hsize hz (low F L P H₀ t) (high F L P H₀ t) ?_)
  intro W z hw' a i
  exact (F a).actual u _ hk (hm a) (seen F L P H₀ t hw' a).1.1 i

set_option maxHeartbeats 1300000 in
theorem raise_price {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (U : Band) (hk : 0 < κ) (hd : Period.Arch.DisjointTags u)
    (hu : ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hw : ∀ i, Set.Ico (u i).lo (u i).hi ⊆ (U : Set ℝ))
    (hs : U.hi ≤ v.resPrime.val * U.lo)
    (hc : ∀ j, m j = false → (c j).Coprime v.resPrime.val)
    (hr : 1 ≤ r) (hq : ∀ e i, q e i ≤ r)
    (h0 : 0 ≤ t) (hh : ∀ a, t ≤ h a) (hH : ∀ a, h a ≤ H)
    (hT : 0 ≤ H) (hpaid : ∀ a, h a ≤ H₀)
    (ho : ∀ a k j, M.before (m k) (a k) j → h a ≤ h (Function.update a k j))
    (hcop : P.Coprime v.resPrime.val) (hR : ∀ a, log P ≤ R a)
    (hsize : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp (R a))
    (hz : ∀ a, ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (R a-log P))
    (hm : ∀ a, (F a).Marks u (initial q a) (fun I => I.scale κ hk) H) :
    Ξ.cost (finish M c F P H₀ h) ≤ (∑ a, Ξ.cost (Plain.assay (F a) P H₀ t)) +
      b*I.mass * ∑ a, quote M m q u t h R P (Fintype.card Y) a := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  rw [← group_cost F hΞ (fun a => Plain.assay (F a) P H₀ t)]
  let value := b*I.mass * ∑ a, quote M m q u t h R P (Fintype.card Y) a
  refine hΞ.le (.cost (finish M c F P H₀ h))
    ((TestPrice.Aff.cost (inspect F P H₀ t)).add (.const value)) fun L => ?_
  change L.testPrice.cost (finish M c F P H₀ h) ≤ L.testPrice.cost (inspect F P H₀ t) + value
  rw [← Asymptotic.const_le (u := L.U),map_add,L.const_testPrice,L.const_testPrice]
  exact raise_cost M c m q F u β P H H₀ t h R L U hk hd hu hw hs hc hr hq h0
    hh hH hT hpaid ho hcop hR hsize hz hm

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board
open scoped Classical BigOperators

variable {K D : Type} [Field K] [NumberField K] [Fintype D]
  {I : Sector} {b : ℕ} (F : D → Pack K b I)

theorem same_rms (a : D) (w : Win K (F a).env) :
    (w.pull (project F a)).rms = w.rms := by
  have eq (σ : K →+* ℂ) := @expect_pi_eval D _ (fun j => (F j).X)
    (fun _ => Fintype.ofFinite _) (fun _ => inferInstance) (Fintype.ofFinite _) a
    (fun x => ‖σ ((w.x x : K) / w.d)‖ ^ 2)
  simp only [Win.rms,Win.pull,Function.comp_apply,eq]
  rfl

theorem same_fee (a : D) (T : Test K (F a).env) :
    (T.pull (project F a)).fee = T.fee := by
  induction T using Test.induct2 <;> simp_all [same_rms] <;> exact Or.inl (Or.inl rfl)

theorem bundle_fee (g : ∀ a, Test K (F a).env) :
    (bundle F g).fee = ∑ a, (g a).fee := by
  simp only [bundle,map_sum,same_fee]

theorem bundle_pure (g : ∀ a, Test K (F a).env) (hg : ∀ a, (g a).Pure) :
    (bundle F g).Pure := by
  rw [bundle,Test.Pure,Test.all_sum]
  exact fun a _ => Pack.pure_pull (project F a) (hg a)

theorem pure_assay (P : ℕ) [NeZero P] (H t : ℝ) (a : D) (hp : (F a).all.Pure) :
    (Plain.assay (F a) P H t).Pure := by
  rw [Plain.assay,Test.Pure,Test.all_add,Test.all_add]
  exact ⟨⟨hp,(Plain.prior_taps (F a) P H).pure⟩,(Plain.root_taps (F a) t).pure⟩

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K] [Fintype B] [Fintype J] [DecidableEq J]
  {I : Sector} {b : ℕ} (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (P : ℕ) [NeZero P] (H t : ℝ) (h : (J → Row B) → ℝ)
  {v : FinPlace K} {κ : ℝ}

theorem finish_fee :
    (finish M c F P H h).fee = ∑ a, (F a).all.fee := by
  rw [finish,map_add,prepaid,bundle_fee,map_sum]
  have h₁ (a : J → Row B) := (Plain.prior_taps (F a) P H).fee
  have h₂ (a : J → Row B) := (peak_taps M c F h a).fee
  simp only [map_add,h₁,h₂,add_zero,sum_const_zero]

theorem finish_pure (hp : ∀ a, (F a).all.Pure) : (finish M c F P H h).Pure := by
  rw [finish,Test.Pure,Test.all_add,Test.all_sum]
  refine ⟨bundle_pure F (fun a => (F a).all + Plain.prior (F a) P H) ?_,
    fun a _ => (peak_taps M c F h a).pure⟩
  intro a
  rw [Test.Pure,Test.all_add]
  exact ⟨hp a,(Plain.prior_taps (F a) P H).pure⟩

def mass (s : Finset (FinPlace K)) : ℝ := ∑ v ∈ s, v.place.weight

theorem mass_pos {s : Finset (FinPlace K)} (hs : s.Nonempty) : 0 < mass s :=
  sum_pos (fun v _ => v.place.weight_pos) hs

theorem affordable (Ξ : PriceSystem K) (hk : 0 < κ)
    (hp : ∀ a, (F a).all.Pure) {s : Finset (FinPlace K)} (hs : s.Nonempty) :
    ∃ v ∈ s, Ξ.C.cost (finish M c F P H h) - (Ξ.W v κ).cost (finish M c F P H h)
      ≤ κ * ((∑ a, (F a).all.fee) / mass s) := by
  have ha := Ξ.pf_pure hk s (finish_pure M c F P H h hp)
  rw [finish_fee] at ha
  by_contra! bad
  have hm : mass s * (κ * ((∑ a, (F a).all.fee) / mass s)) = κ * (∑ a, (F a).all.fee) := by
    rw [mul_left_comm, mul_div_cancel₀ _ (mass_pos hs).ne']
  have ht := Finset.sum_lt_sum_of_nonempty hs fun v hv =>
    mul_lt_mul_of_pos_left (bad v hv) v.place.weight_pos
  rw [← Finset.sum_mul] at ht
  exact (not_lt.mpr ha) (hm.symm.trans_lt ht)

theorem cold_total (Ξ : PriceSystem K) (hk : 0 < κ) (hp : ∀ a, (F a).all.Pure)
    {s : Finset (FinPlace K)}
    (hf : Ξ.C.cost (finish M c F P H h) - (Ξ.W v κ).cost (finish M c F P H h) ≤
      κ * ((∑ a, (F a).all.fee) / mass s))
    {charge : ℝ} (hw : (Ξ.W v κ).cost (finish M c F P H h) ≤
      (∑ a, (Ξ.W v κ).cost (Plain.assay (F a) P H t)) + charge) :
    Ξ.C.cost (finish M c F P H h) ≤ (∑ a, Ξ.C.cost (Plain.assay (F a) P H t)) +
      charge + κ * ((∑ a, (F a).all.fee) / mass s) := by
  have he : (∑ a, (Ξ.W v κ).cost (Plain.assay (F a) P H t)) ≤
      ∑ a, Ξ.C.cost (Plain.assay (F a) P H t) :=
    Finset.sum_le_sum fun a _ => Ξ.dom v hk (pure_assay F P H t a (hp a))
  linarith only [hf,hw,he]

end Goldbach.Arithmetic.Terminal.Batch
end

/-!
# 将实价中的每一条带归回同一套三列表
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Board Mixer Finset NumberField
open Real (log exp)
open scoped Classical BigOperators

variable {B J E K G : Type} [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  [Field K] [NumberField K]

def offset (x : J → Row B → ℝ) (d w : ℝ) := d + Board.center x - w

def level (x : J → Row B → ℝ) (d w : ℝ) (a : J → Row B) :=
  max (offset x d w) (d + total x a)

theorem level_diff (x : J → Row B → ℝ) (d w : ℝ) (a : J → Row B) :
    level x d w a - offset x d w = clipped x d w a := rfl

theorem level_bounds [Nonempty B] (x : J → Row B → ℝ) {d w U H : ℝ}
    (hx : ∀ j i, x j i ∈ Set.Icc (0:ℝ) U)
    (hw : 0 ≤ w) (hd : w ≤ d) (h : d + Fintype.card J*U ≤ H) :
    0 ≤ offset x d w ∧ ∀ a, offset x d w ≤ level x d w a ∧ level x d w a ≤ H := by
  have h0 : 0 ≤ Board.center x :=
    sum_nonneg fun j _ => expect_nonneg fun i _ => (hx j i).1
  have hc : Board.center x ≤ Fintype.card J*U := by
    refine (sum_le_sum (s := univ) (g := fun _ : J => U)
      (fun j _ => expect_le univ_nonempty (fun i _ => (hx j i).2))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  refine ⟨by unfold offset; linarith only [hd,h0],fun a => ⟨le_max_left ..,?_⟩⟩
  have ha : total x a ≤ Fintype.card J*U := by
    refine (sum_le_sum (s := univ) (g := fun _ : J => U)
      (fun j _ => (hx j (a j)).2)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [level,offset]
  exact max_le (by linarith only [hc,hw,h]) (by linarith only [ha,h])

def moved (u : E → Period.Band G) (z : J → ℝ) (hz : ∀ j, 0 < z j) (i : J × E) :=
  (u i.2).move (z i.1) (hz i.1)

def copies (J : Type) (q : B → E → ℕ) (i : J × E) (b : B) := q b i.2

theorem moved_ratio (u : E → Period.Band G) (z : J → ℝ) (hz : ∀ j, 0 < z j) (i : J × E) :
    (moved u z hz i).hi / (moved u z hz i).lo = (u i.2).hi / (u i.2).lo :=
  mul_div_mul_right _ _ (hz i.1).ne'

variable (M : Mixer B) (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (m : J → Bool) (V : J × E → Period.Band Gal(K/ℚ))

def aligned : Prop :=
  ∀ i, (V i).hi / (V i).lo = (u i.2).hi / (u i.2).lo

theorem debit_sum (ha : aligned u V) (a : J → Row B) :
    width (withOrders V (finalOrder M m (copies J q) a)) =
      total (fun j => M.debit u q (m j)) a := by
  rw [Period.Family.width,Fintype.sum_prod_type,total]
  refine sum_congr rfl fun j _ => ?_
  rw [debit,Period.Family.width]
  refine sum_congr rfl fun i _ => ?_
  simp only [withOrders,Period.Band.width,ha (j,i),finalOrder]
  rfl

theorem input_sum (ha : aligned u V) {e z : ℝ} (hw : ∀ i, src u q i = e*z)
    (a : J → Row B) :
    width (withOrders V (initial (copies J q) a)) = e * boost z a := by
  rw [Period.Family.width,Fintype.sum_prod_type,boost,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (∑ i, (withOrders V (initial (copies J q) a) (j,i)).width) =
      width (withOrders u (fun i => (a j).elim (fun b => q b i) (fun _ => 0))) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [withOrders,Period.Band.width,ha (j,i),initial]
    rfl
  rw [he]
  rcases a j with b|b|b
  · exact hw b
  · simp [gamma,three,Period.Family.width,withOrders,Period.Band.width]
  · simp [gamma,three,Period.Family.width,withOrders,Period.Band.width]

variable {R : ℝ} {l j : ℕ} (H : Schedule.Layout M R l j (M.notch u q))

def board := fun a => roof H.t (M.notch u q) H.U (m a)

theorem inside (hR : 0 < R) {d w T : ℝ} (hw : 0 ≤ w) (hd : w ≤ d)
    (ht : d + Fintype.card J*H.U ≤ T) :
    0 ≤ offset (board M u q m H) d w ∧ ∀ a,
      offset (board M u q m H) d w ≤ level (board M u q m H) d w a ∧
      level (board M u q m H) d w a ≤ T := by
  let _ : Nonempty B := ⟨M.root⟩
  exact level_bounds _ (fun a => Board.in_range H.t (M.notch u q) H.U
    ((H.bot M.root).trans (M.peak u q H hR _)) (M.notch_nonneg u q)
    (fun i => sub_nonneg.mp (H.reduced i)) (M.peak u q H hR) (m a)) hw hd ht

theorem priority (hR : 0 < R) (d w : ℝ) (a : J → Row B) (k : J) (i : Row B)
    (hi : M.before (m k) (a k) i) :
    level (board M u q m H) d w a ≤ level (board M u q m H) d w (Function.update a k i) :=
  (sub_le_sub_iff_right (offset (board M u q m H) d w)).mp
    (M.earlier_clipped m a k hi H hR (M.notch_nonneg u q) d w)

def radiusAt (W C ℓ z : ℝ) (n k : ℕ) (a : J → Row B) :=
  W + gateLoss C ℓ n + (boost z a + M.drift J k)

def toll (J : Type) [Fintype J] (C ℓ : ℝ) (n k : ℕ) :=
  gateLoss C ℓ n + M.drift J k + log 7

set_option maxHeartbeats 650000 in
theorem terminal_cost (ha : aligned u V) {z e : ℝ} (hx : ∀ i, src u q i = e*z)
    (P n k : ℕ) (C ℓ d w W : ℝ) :
    let x := board M u q m H
    let b := e * (W-log P)
    offset x d w*b + (𝔼 a, quote M m (copies J q) V (offset x d w)
      (level x d w) (radiusAt M W C ℓ z n k) P e a) ≤
      Board.bill (src u q) (M.dst u q) H.t (M.notch u q) b d H.U m w (e*toll M J C ℓ n k) := by
  intro x b
  let cost (a : J → Row B) := e*(radiusAt M W C ℓ z n k a-log P+log 7)
  have hh (a) : cost a ≤ e * (W+toll M J C ℓ n k+boost z a-log P) := by
    unfold cost radiusAt toll
    exact le_of_eq (by ring)
  simp only [quote,level_diff,debit_sum M u q m V ha]
  refine add_le_add le_rfl (expect_le_expect fun v _ => ?_)
  have hn : 0 ≤ clipped x d w v := sub_nonneg.mpr (le_max_left ..)
  exact mul_le_mul_of_nonneg_left ((sub_le_sub (hh v) le_rfl).trans_eq
    (M.ledger u q m hx W (toll M J C ℓ n k) P v)) hn

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open Real (log exp)
open scoped Classical BigOperators

set_option maxHeartbeats 460000 in
theorem average {D : Type} [Fintype D] [Nonempty D]
    (A B F G : D → ℝ) (y s p loss rest : ℝ) (hs : 0 < s)
    (ha : ∀ i, A i - B i ≤ s * (F i + p + loss))
    (hy : y ≤ (∑ i, A i) + s * ∑ i, G i + rest) :
    (y - ∑ i, B i) / (s*Fintype.card D) - (𝔼 i, F i) ≤
      p + (𝔼 i, G i) + loss + rest/(s*Fintype.card D) := by
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht := sum_le_sum (s := univ) (fun i _ => ha i)
  rw [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at ht
  have he : y - ∑ i, B i ≤ s * ((∑ i, F i) + Fintype.card D*p + Fintype.card D*loss) +
      s * ∑ i, G i + rest := by
    linarith only [ht,hy]
  refine (sub_le_sub (div_le_div_of_nonneg_right he (mul_pos hs hd).le) le_rfl).trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  field_simp
  ring

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {I : Sector} {b r : ℕ}
  (M : Mixer B) (c : J → ℕ) (m : J → Bool)
  (F : (J → Row B) → Pack K b I)
  (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (V : J × E → Period.Band Gal(K/ℚ))
  (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (P : ℕ) [NeZero P] (H t : ℝ) (h : (J → Row B) → ℝ)
  {v : FinPlace K} {κ : ℝ}

def volume (I : Sector) (b : ℕ) (A : Type) [Fintype A] : ℝ :=
  I.mass*b*Fintype.card A

def premium (Ξ : TestPrice K) (x : Test K (env F)) (y : (J → Row B) → ℝ) :=
  (Ξ.cost x - ∑ a, Ξ.cost (F a).base) / volume I b (J → Row B) - (𝔼 a, y a)

def warmFee (s : Finset (FinPlace K)) (κ : ℝ) :=
  κ * ((∑ a, (F a).all.fee) / mass s) / volume I b (J → Row B)

theorem sum_upper (Ξ : PriceSystem K) (hk : 0 < κ) (hb : 0 < b)
    (hp : ∀ a, (F a).all.Pure)
    {s : Finset (FinPlace K)}
    (hf : Ξ.C.cost (finish M c F P H h) - (Ξ.W v κ).cost (finish M c F P H h) ≤
      κ * ((∑ a, (F a).all.fee) / mass s))
    {y G : (J → Row B) → ℝ} {p loss : ℝ}
    (hi : ∀ a, Ξ.C.cost (Plain.assay (F a) P H t) - Ξ.C.cost (F a).base ≤
      I.mass*b*(y a + p + loss))
    (hw : (Ξ.W v κ).cost (finish M c F P H h) ≤
      (∑ a, (Ξ.W v κ).cost (Plain.assay (F a) P H t)) + b*I.mass * ∑ a, G a) :
    premium F Ξ.C (finish M c F P H h) y ≤
      p + (𝔼 a, G a) + loss + warmFee F s κ := by
  let _ : Nonempty B := ⟨M.root⟩
  have hc := cold_total M c F P H t h Ξ hk hp hf hw
  rw [mul_comm (b:ℝ) I.mass] at hc
  exact average (fun a => Ξ.C.cost (Plain.assay (F a) P H t))
    (fun a => Ξ.C.cost (F a).base) y G _ _ p loss _
    (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) hi hc

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {I : Sector} {b n : ℕ}
  {η C ℓ H : ℝ} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}

theorem bounded {R : Leaf K b} {S : ℕ → Stage K b} (r : RangeBound R S β C ℓ)
    (V : E → Period.Band Gal(K/ℚ)) (Z : E → Band)
    (T : Tree η n I) (a : Path n → E → ℕ) :
    RangeBound.Bounded R C ℓ n (Fan.assemble R S β (Goldbach.Arithmetic.radius R C ℓ) H ℓ V Z T a) := by
  cases T with
  | leaf => rw [Fan.assemble]; exact r.signal
  | @join n g he u v =>
    rw [Fan.assemble]
    exact fun z => r.box n z.2

variable (q : B → E → ℕ) (a : (J → Row B) → Path n → J × E → ℕ)

theorem order_bound (ha : ∀ v j i, a v j i ≤ 1)
    (hs : ∀ v, ∑ j, a v j = initial (copies J q) v) :
    ∀ i b, copies J q i b ≤ 2^n := by
  intro i b
  let v : J → Row B := fun _ => .inl b
  have he : (∑ j, a v j) i = copies J q i b := congrFun (hs v) i
  rw [← he,Finset.sum_apply]
  exact (sum_le_sum (s := univ) (g := fun _ => 1) fun j _ => ha v j i).trans_eq
    (by simp [Fan.cardinal])

theorem width_input (V : J × E → Period.Band Gal(K/ℚ))
    (u : E → Period.Band Gal(K/ℚ)) (hv : aligned u V)
    (hs : ∀ v, ∑ j, a v j = initial (copies J q) v)
    {z : ℝ} (hw : ∀ i, src u q i = finrank ℚ K*z) (v : J → Row B) :
    width (withOrders V (∑ j, a v j)) = finrank ℚ K * boost z v := by
  rw [hs v]
  exact input_sum u q V hv hw v

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E D : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {I : Sector} {b n k : ℕ}
  {η κ δ C ℓ H h t W z : ℝ} {v : FinPlace K}

theorem compare_at (R : Leaf K b) (S : ℕ → Stage K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (r : ℕ → Fin b → ℝ) (H ℓ : ℝ) (V : E → Period.Band Gal(K/ℚ))
    (T : Tree η n I) (a : Path n → E → ℕ) {Ξ : TestPrice K} (hb : 0 < b)
    (hΞ : Ξ.At v δ) (P : ℕ) [NeZero P]
    (ht : 0 ≤ t) (hh : t ≤ h) (g : Stretch η) (hk : 0 < κ)
    (hH : 3^n*h ≤ H) (hn : 4*(n:ℝ)*η ≤ 1) (ha : ∀ j i, a j i ≤ 1)
    {d : ℝ} (hd : 0 ≤ d)
    (hc : Plain.cost R n ≤ d + width (withOrders V (∑ j, a j))) :
    let Z := windows V g n hk
    let F := Fan.assemble R S β r H ℓ V Z T (live V ∘ a)
    Ξ.cost (Plain.assay F P h t) - Ξ.cost F.base ≤
      I.mass*b*(Plain.target d (Plain.slope K P) (Plain.bands (live V ∘ a) Z) H h t +
        4*n*η*t*d) := by
  intro Z F
  refine (Plain.common R S β r H ℓ V Z T a hΞ P hb ht hh g.pos.le g.lt.le hH ha
    (Plain.wide V g n hk) hc).trans ?_
  exact mul_le_mul_of_nonneg_left (Plain.forecast_le g.pos.le ht hn hd)
    (mul_nonneg I.mass_pos.le (Nat.cast_nonneg _))

theorem radius_floor (M : Mixer B) (P : ℕ) [NeZero P]
    (hc : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hz : 0 ≤ z)
    (hm : log P + (2:ℝ)^n*log v.resPrime.val ≤ W) (a : J → Row B) :
    log P ≤ radiusAt M W C ℓ z n k a ∧
    ((v.resPrime.val^(2^n:ℕ):ℕ):ℝ) ≤ exp (radiusAt M W C ℓ z n k a-log P) := by
  have h₁ : 0 ≤ gateLoss C ℓ n := by
    have hp : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    unfold gateLoss
    positivity
  have h₂ : 0 ≤ M.drift J k := by
    unfold drift excess
    positivity
  have h₃ : 0 ≤ boost z a := by
    refine sum_nonneg fun j _ => ?_
    rcases a j with i|i|i
    · exact hz
    · exact le_rfl
    · exact le_rfl
  have hx : 0 < (v.resPrime.val:ℝ) := Nat.cast_pos.mpr v.resPrime.property.pos
  have hl : 0 ≤ log v.resPrime.val :=
    Real.log_nonneg (by exact_mod_cast v.resPrime.property.pos)
  have he : log P + (2:ℝ)^n*log v.resPrime.val ≤ radiusAt M W C ℓ z n k a := by
    unfold radiusAt
    linarith only [hm,h₁,h₂,h₃]
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hl)).trans he
  rw [Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [he]

variable (R : D → Leaf K b) (S : D → ℕ → Stage K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (C ℓ H : ℝ) (V : E → Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)
  (T : D → Tree η n I) (a : D → Path n → E → ℕ)

def packets (i : D) :=
  Fan.assemble (R i) (S i) β (Goldbach.Arithmetic.radius (R i) C ℓ) H ℓ V (windows V g n hk) (T i) (live V ∘ a i)

def fixed (P : ℕ) (h : ℝ) (i : D) :=
  H * Plain.bands (live V ∘ a i) (windows V g n hk) + h * Plain.slope K P

theorem ready (hd : Period.Arch.DisjointTags V) (ha : ∀ i j e, a i j e ≤ 1)
    (ht : 0 ≤ h) (hh : 3^n*h ≤ H) (i : D) :
    (packets R S β C ℓ H V g hk T a i).Marks V (∑ j, a i j)
      (fun D => D.scale κ hk) h :=
  Fan.package (R i) (S i) β (Goldbach.Arithmetic.radius (R i) C ℓ) H ℓ V hd g (T i) (a i) (ha i) hk h ht hh

set_option maxHeartbeats 820000 in
theorem plain_fee {Ξ : TestPrice K} (hΞ : Ξ.At v δ)
    (P : ℕ) [NeZero P] (hb : 0 < b) (ht : 0 ≤ t) (hh : t ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (ha : ∀ i j e, a i j e ≤ 1)
    (hw : 0 ≤ W) (hc : ∀ i, Plain.cost (R i) n ≤
      finrank ℚ K * W + width (withOrders V (∑ j, a i j))) (i : D) :
    let F := packets R S β C ℓ H V g hk T a i
    Ξ.cost (Plain.assay F P h t) - Ξ.cost F.base ≤ I.mass*b*
      (fixed H V g hk a P h i + t * (finrank ℚ K * (W-log P)) +
        4*n*η*t*(finrank ℚ K*W)) := by
  intro F
  refine (compare_at (R i) (S i) β (Goldbach.Arithmetic.radius (R i) C ℓ) H ℓ V (T i) (a i) hb hΞ P
    ht hh g hk hH hn (ha i) (by positivity : 0 ≤ (finrank ℚ K : ℝ) * W) (hc i)).trans_eq ?_
  unfold Plain.target fixed Plain.slope
  ring

end Goldbach.Arithmetic.Terminal.Batch
end

/-!
# 终端上界
所有叶、门、测试和读数均取下面同一批组装。分母为每包的
扇区质量乘字面坐标数，再乘字的总数。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] {I : Sector}
  {v : FinPlace K} {b n k l j : ℕ} {η κ C ℓ H h d w W z ρ : ℝ}
  (M : Mixer B) (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (m : J → Bool) (c : J → ℕ) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (R : (J → Row B) → Leaf K b) (S : (J → Row B) → ℕ → Stage K b)
  (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (V : J × E → Period.Band Gal(K/ℚ))
  (g : Stretch η) (hk : 0 < κ)
  (T : (J → Row B) → Tree η n I) (a : (J → Row B) → Path n → J × E → ℕ)

set_option maxHeartbeats 2200000 in
theorem close (Ξ : PriceSystem K) (P : ℕ) [NeZero P] (U : Band)
    (s : Finset (FinPlace K)) (hpos : s.Nonempty)
    (hb : 0 < b) (hρ : 0 < ρ) (h0 : 0 ≤ w) (hd : w ≤ d)
    (hu : ∀ v ∈ s, ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hr : ∀ i, Set.Ico (V i).lo (V i).hi ⊆ (U : Set ℝ))
    (hU : ∀ v ∈ s, U.hi ≤ v.resPrime.val * U.lo)
    (hV : Period.Arch.DisjointTags V) (hv : aligned u V)
    (hm : ∀ v ∈ s, log P + (2:ℝ)^n*log v.resPrime.val ≤ W)
    (hp : ∀ v ∈ s, P.Coprime v.resPrime.val) (hW : 0 ≤ W) (hz : 0 ≤ z)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ i, (c i:ℝ)*2^k ≤ exp z)
    (hf : ∀ v ∈ s, ∀ i, m i = false → (c i).Coprime v.resPrime.val)
    (hY : d + Fintype.card J*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (ha : ∀ y j i, a y j i ≤ 1)
    (he : ∀ y, ∑ j, a y j = initial (copies J q) y)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y)
    (hbox : ∀ y, RangeBound (R y) (S y) β C ℓ) :
    let F := packets R S β C ℓ H V g hk T a
    let x := board M u q m Y
    let b₀ := finrank ℚ K * (W-log P)
    premium F Ξ.C (finish M c F P h (level x d w)) (fixed H V g hk a P h) ≤
      Board.bill (src u q) (M.dst u q) Y.t (M.notch u q) b₀ d Y.U m w
        (finrank ℚ K * toll M J C ℓ n k) +
      4*n*η*offset x d w*(finrank ℚ K*W) + warmFee F s κ := by
  intro F x b₀
  let y₀ : J → Row B := fun _ => .inl M.root
  let x₀ := offset x d w
  let y := level x d w
  let L := radiusAt (J := J) M W C ℓ z n k
  have ht : 0 ≤ x₀ ∧ ∀ i, x₀ ≤ y i ∧ y i ≤ h := inside M u q m Y hρ h0 hd hY
  have ht' := (ht.2 y₀).1.trans (ht.2 y₀).2
  have hh := ht.1.trans ht'
  have hmarks (i) : (F i).Marks V (initial (copies J q) i) (fun A => A.scale κ hk) h := by
    rw [← he i]
    exact ready R S β C ℓ H V g hk T a hV ha hh hH i
  have hbounded (i) : RangeBound.Bounded (R i) C ℓ n (F i) :=
    bounded (hbox i) V (windows V g n hk) (T i) (live V ∘ a i)
  have hread (i) (x') (t) (j') : |coord β j' ((result M c F i).out x' t)| ≤ exp (L i) := by
    rw [result_out]
    exact pack_length M c β F (fun i (x : Domain F) => x i) hbox hbounded hsize hc hs i x' t j'
  have hcost (i) : Plain.cost (R i) n ≤
      finrank ℚ K*W + width (withOrders V (∑ j, a i j)) := by
    rw [width_input q a V u hv he hx i,Plain.cost,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (hsize i) (Nat.cast_nonneg _)
  have hmain := plain_fee R S β C ℓ H V g hk T a Ξ.C_transfer P hb ht.1 ht' hH hn ha hW hcost
  have hclean (i) : (F i).all.Pure :=
    Fan.pure (R i) (S i) β (Goldbach.Arithmetic.radius (R i) C ℓ) H ℓ V (windows V g n hk)
      (T i) (live V ∘ a i)
  obtain ⟨v,hin,hgap⟩ := affordable M c F P h y Ξ hk hclean hpos
  have hrad := radius_floor (k := k) (J := J) M P (hbox y₀).pos (hbox y₀).margin hz (hm v hin)
  have hraise := raise_price M c m (copies J q) F V β P h h x₀ y L
    (Ξ.W_transfer v hk) U hk hV (hu v hin) hr (hU v hin) (hf v hin)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (order_bound q a ha he)
    ht.1 (fun i => (ht.2 i).1) (fun i => (ht.2 i).2) hh (fun i => (ht.2 i).2)
    (priority M u q m Y hρ d w) (hp v hin) (fun i => (hrad i).1) hread (fun i => (hrad i).2) hmarks
  rw [Embeddings.card] at hraise
  have hsum := sum_upper M c F P h x₀ y Ξ hk hb hclean hgap hmain hraise
  have hu' := terminal_cost M u q m V Y hv hx P n k C ℓ d w W
  exact hsum.trans (add_le_add (add_le_add hu' le_rfl) le_rfl)

end Goldbach.Arithmetic.Terminal.Batch
end
end FileGBBatch

section FileGBWarm
/-!
# 终端的附加费用及未分歧素位

将每个窗口的倒数宽度乘入价格，可在长度趋于零时保留一个统一界。
每个有理素数的全部延拓总权为一，用它吸收整张已知试验的价格。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Module Finset WindowPrice Fan
open Real (log exp)
open scoped Classical BigOperators

def fixedCost : ℝ := (|1-Real.eulerMascheroniConstant|+1)/2

theorem fixed_pos : 0 < fixedCost := by unfold fixedCost; positivity

theorem entropy {x : ℝ} (hx : 0 < x) : -x*log x ≤ 1-x := by
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hh
  have he := mul_le_mul_of_nonneg_left hh hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one,mul_neg] at he
  simpa only [neg_mul] using he

theorem cost_psi {z : ℝ} (hz : 0 < z) (ht : z < 1) :
    (1-z)*psi z ≤ fixedCost := by
  have hp := sub_pos.mpr ht
  have he : (1-z)*(1-Real.eulerMascheroniConstant) ≤ |1-Real.eulerMascheroniConstant| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hz.le))
  rw [psi,fixedCost,← mul_div_assoc,mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [entropy hz,entropy hp,he]

theorem price (D : Band) {c : ℝ} (hc : 0 ≤ c) :
    D.width * (psi (D.lo/D.hi) + c) ≤ (fixedCost+c) / D.lo := by
  have hz := div_pos D.pos D.hi_pos
  have ht := (div_lt_one D.hi_pos).mpr D.lt
  have he : D.width = (1-D.lo/D.hi)/D.lo := by
    have h₀ := D.pos
    have h₁ := D.hi_pos
    unfold Band.width
    field_simp
  rw [he,div_mul_eq_mul_div,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (cost_psi hz ht)
    (mul_le_of_le_one_left hc (sub_le_self _ hz.le))) D.pos.le

variable {K E : Type} [Field K] [NumberField K] [Fintype E] {b n : ℕ}
  (R : Leaf K b) {S : ℕ → Stage K b} {C ℓ κ η : ℝ}
  {β : Basis (K →+* ℂ) ℤ (𝓞 K)}

def allowance (C : ℝ) := R.width + C + 1 - Pack.baseband R 0

theorem rate (C : ℝ) : Pack.baseband R (allowance R C) = R.width+C+1 := by
  unfold allowance Pack.baseband
  ring

theorem shaped (hb : 0 < b) (h : RangeBound R S β C ℓ) : R.Shaped (allowance R C) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  let A := R.width+C
  let f (i : Fin b) (σ : K →+* ℂ) (x : R.α) := ‖σ (R.sig x i)‖ ^ 2
  have hu : (𝔼 i, 𝔼 σ, 𝔼 x, f i σ x) ≤ exp A ^ 2 := by
    refine expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun σ _ =>
      expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h.signal x i σ) _
  have hp : 0 ≤ (𝔼 i, 𝔼 σ, 𝔼 x, f i σ x) :=
    expect_nonneg fun i _ => expect_nonneg fun σ _ => expect_nonneg fun x _ => sq_nonneg _
  have hn : 0 ≤ A := add_nonneg (RangeBound.width_nn R) h.pos
  have ha : 1 ≤ exp A ^ 2 := one_le_pow₀ (Real.one_le_exp_iff.mpr hn)
  change log (1 + 𝔼 i, 𝔼 σ, 𝔼 x, f i σ x) / 2 ≤ Pack.baseband R (allowance R C)
  rw [rate,div_le_iff₀ (by norm_num),Real.log_le_iff_le_exp (by positivity)]
  rw [show (R.width+C+1)*2 = A+A+2 by dsimp [A]; ring,Real.exp_add,Real.exp_add,← pow_two]
  linarith only [ha,hu,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) (sq_nonneg (exp A))]

end Goldbach.Arithmetic.Terminal.Warm
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic ProbeCalculus Cone NumberField Module Finset WindowPrice Fan
open Real (log exp)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E] {b n : ℕ}
  {C ℓ κ η L R H : ℝ} {I : Sector}

theorem scale_price (D : Band) {c t : ℝ} (hc : 0 ≤ c) (ht : c ≤ t)
    (hk : 0 < κ) (hl : 0 < L) (hd : κ*L ≤ D.lo) :
    κ * (D.width * (psi (D.lo/D.hi) + c)) ≤ (fixedCost+t) / L := by
  refine (mul_le_mul_of_nonneg_left (price D hc) hk.le).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ D.pos hl,mul_right_comm,mul_comm (fixedCost+t) D.lo]
  exact mul_le_mul hd (add_le_add le_rfl ht) (add_nonneg fixed_pos.le hc) D.pos.le

def edge (η : ℝ) (n : ℕ) (L : ℝ) := ((1-η)/2)^n * L

def unitCost (η : ℝ) (n : ℕ) (L R : ℝ) := (fixedCost + R) / edge η n L

variable (u : E → Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)

theorem edge_pos (g : Stretch η) (hl : 0 < L) : 0 < edge η n L :=
  mul_pos (pow_pos g.pos_lo n) hl

theorem unit_nonneg (g : Stretch η) (hl : 0 < L) (hr : 0 ≤ R) :
    0 ≤ unitCost η n L R :=
  div_nonneg (add_nonneg fixed_pos.le hr) (edge_pos g hl).le

theorem under (a : E → ℕ) (e : E) (he : 0 < live u a e) (hl : L ≤ (u e).lo) :
    κ*edge η n L ≤ (windows u g n hk e).lo := by
  have h : (u e).lo < (u e).hi := by
    by_contra hn
    simp [live,hn] at he
  rw [windows,Stretch.wide,actualBand,dif_pos h]
  change κ * (((1-η)/2)^n*L) ≤ ((1-η)/2)^n * (κ * (u e).lo)
  rw [mul_left_comm κ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hk.le) (pow_pos g.pos_lo n).le

theorem tariff (a : E → ℕ) (e : E) (he : 0 < live u a e)
    (hl : 0 < L) (hm : L ≤ (u e).lo) (hc : 0 ≤ C) (hr : C ≤ R) :
    κ * Pack.tariff (b := b) I.mass C (windows u g n hk e) ≤
      I.mass*b*unitCost η n L R := by
  let D := windows u g n hk e
  have h₁ := scale_price D hc hr hk (edge_pos g hl) (under u g hk a e he hm)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg I.mass_pos.le (Nat.cast_nonneg b))
  refine le_trans (le_of_eq ?_) h₂
  unfold Pack.tariff
  dsimp only [D]
  ring

theorem charge (a : E → ℕ) (hl : 0 < L) (hm : ∀ e, L ≤ (u e).lo)
    (hc : 0 ≤ C) (hr : C ≤ R) :
    κ * Pack.charge (b := b) (live u a) (windows u g n hk) I.mass C ≤
      I.mass*b*(Fintype.card E * unitCost η n L R) := by
  let d := I.mass*b*unitCost η n L R
  have hu : 0 ≤ d := mul_nonneg (mul_nonneg I.mass_pos.le (Nat.cast_nonneg _))
    (unit_nonneg g hl (hc.trans hr))
  rw [Pack.charge,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (g := fun _ => d)
    (fun e he => tariff u g hk a e (mem_filter.mp he).2 hl (hm e) hc hr)) ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hu)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold d
  ring

end Goldbach.Arithmetic.Terminal.Warm
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic ProbeCalculus Cone NumberField Module Finset WindowPrice Fan Board Batch
open Real (log exp)
open scoped Classical BigOperators

variable {K E B J : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {b n : ℕ} {η κ L C ℓ H W R : ℝ}
  {I : Sector} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}
  (u : E → Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)

def maxCost (E : Type) [Fintype E] (η : ℝ) (n : ℕ) (L R : ℝ) :=
  (2:ℝ)^n * (Fintype.card E * unitCost η n L R)

set_option maxHeartbeats 680000 in
theorem packet_fee (T : Tree η n I) (a : Path n → E → ℕ)
    {F : Leaf K b} {S : ℕ → Stage K b} (h : RangeBound F S β C ℓ)
    (hb : 0 < b) (hl : 0 < L) (hm : ∀ e, L ≤ (u e).lo) (hw : F.width+C+1 ≤ R) :
    κ * (Fan.assemble F S β (Goldbach.Arithmetic.radius F C ℓ) H ℓ u (windows u g n hk) T (live u ∘ a)).all.fee ≤
      I.mass*b*maxCost E η n L R := by
  have hp : 0 ≤ F.width + C + 1 := add_nonneg (add_nonneg (RangeBound.width_nn F) h.pos) one_pos.le
  have hf := Fan.fee F S β (Goldbach.Arithmetic.radius F C ℓ) H ℓ u (windows u g n hk) T (live u ∘ a)
    (shaped F hb h)
  rw [rate] at hf
  refine (mul_le_mul_of_nonneg_left hf hk.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := univ) (fun i _ =>
    charge (n := n) (I := I) (b := b) u g hk (a i) hl hm hp hw)).trans_eq ?_
  rw [sum_const,card_univ,Fan.cardinal,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,maxCost]
  ring

theorem rebate {F : (J → Row B) → Pack K b I} [Nonempty B]
    {s : Finset (FinPlace K)} (hs : s.Nonempty) (hb : 0 < b)
    (h : ∀ i, κ * (F i).all.fee ≤ I.mass*b*R) :
    Batch.warmFee F s κ ≤ R / Batch.mass s := by
  have ht := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at ht
  have hv : 0 < volume I b (J → Row B) :=
    mul_pos (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Batch.warmFee,← mul_div_assoc,div_right_comm]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ hv).mpr ?_) (mass_pos hs).le
  exact ht.trans_eq (by unfold volume; ring)

theorem upper {F : (J → Row B) → Leaf K b} {z : ℝ} (hz : 0 ≤ z)
    (hsize : ∀ i, (2:ℝ)^n*(F i).width ≤ W + Mixer.boost z i) (i) :
    (F i).width ≤ W + Fintype.card J*z := by
  have he : Mixer.boost z i ≤ Fintype.card J*z := by
    refine (sum_le_sum (s := univ) (g := fun _ : J => z) (f := fun j => Mixer.gamma z (i j))
      (fun j _ => ?_)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
    rcases i j with a|a|a
    · exact le_rfl
    · exact hz
    · exact hz
  exact (le_mul_of_one_le_left (RangeBound.width_nn (F i))
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ((hsize i).trans (add_le_add le_rfl he))

end Goldbach.Arithmetic.Terminal.Warm
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic ProbeCalculus Cone NumberField Module Finset WindowPrice Fan Board Batch
open Real (log exp)
open scoped Classical BigOperators

variable {K E B J : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {b n : ℕ} {η κ L C ℓ H W z : ℝ}
  {I : Sector} (M : Mixer B) {β : Basis (K →+* ℂ) ℤ (𝓞 K)}
  (u : E → Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)

include M in
set_option maxHeartbeats 600000 in
theorem sheet (T : (J → Row B) → Tree η n I) (a : (J → Row B) → Path n → E → ℕ)
    {F : (J → Row B) → Leaf K b} {S : (J → Row B) → ℕ → Stage K b}
    (h : ∀ i, RangeBound (F i) (S i) β C ℓ)
    (hb : 0 < b) (hl : 0 < L) (hm : ∀ e, L ≤ (u e).lo) (hz : 0 ≤ z)
    (hsize : ∀ i, (2:ℝ)^n*(F i).width ≤ W + Mixer.boost z i)
    {s : Finset (FinPlace K)} (hs : s.Nonempty) :
    Batch.warmFee (Batch.packets F S β C ℓ H u g hk T a) s κ ≤
      maxCost E η n L (W + Fintype.card J*z + C + 1) / Batch.mass s := by
  let _ : Nonempty B := ⟨M.root⟩
  refine rebate hs hb (fun i => packet_fee u g hk (T i) (a i) (h i) hb hl hm ?_)
  exact add_le_add (add_le_add (upper hz hsize i) le_rfl) le_rfl

end Goldbach.Arithmetic.Terminal.Warm
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period NumberField Finset
open Real (log exp)
open scoped Classical BigOperators

def primes (A N d : ℕ) := Nat.primesLE N \ (Iic A ∪ d.primeFactors)

theorem prime_mem {A N d p : ℕ} (hd : 0 < d) :
    p ∈ primes A N d ↔ p.Prime ∧ A < p ∧ p ≤ N ∧ ¬p ∣ d := by
  simp only [primes,mem_sdiff,Nat.mem_primesLE,mem_union,mem_Iic,Nat.mem_primeFactors,
    not_or,not_le]
  have hu : d ≠ 0 := hd.ne'
  tauto

theorem bad (d : ℕ) (hd : 0 < d) :
    (d.primeFactors.card : ℝ) ≤ log d / log 2 := by
  have h : 2 ^ d.primeFactors.card ≤ d := by
    refine le_trans ?_ (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
    rw [← prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have he : (2:ℝ)^d.primeFactors.card ≤ d := by exact_mod_cast h
  rw [le_div_iff₀ (Real.log_pos (by norm_num)),← Real.log_pow]
  exact Real.log_le_log (by positivity) he

theorem count {A N d : ℕ} (hN : 4 ≤ N) (hd : 0 < d) :
    (N:ℝ)*log 2/log N - (A+1:ℝ) - log d/log 2 ≤ (primes A N d).card := by
  have h : Nat.primeCounting N ≤ (primes A N d).card + (A+1) + d.primeFactors.card := by
    rw [← Nat.primesLE_card_eq_primeCounting,add_assoc]
    have ht : Nat.primesLE N ⊆ primes A N d ∪ (Iic A ∪ d.primeFactors) := by
      intro p hp
      by_cases hm : p ∈ Iic A ∪ d.primeFactors
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hm⟩)
    refine (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    simpa using card_union_le (Iic A) d.primeFactors
  have ht : (Nat.primeCounting N:ℝ) ≤
      (primes A N d).card + (A+1:ℝ) + d.primeFactors.card := by exact_mod_cast h
  linarith only [ht,Chebyshev.pi_ge_of_four_le hN,bad d hd]

variable (K : Type) [Field K] [NumberField K] {J : Type} [Fintype J]

def avoid (P : ℕ) (c : J → ℕ) := (discr K).natAbs * P * ∏ j, c j

theorem avoid_pos (P : ℕ) [NeZero P] {c : J → ℕ} (hc : ∀ j, 1 ≤ c j) :
    0 < avoid K P c := by
  have hd : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact Nat.mul_pos (Nat.mul_pos hd (NeZero.pos P)) (prod_pos fun j _ => hc j)

def places (A N P : ℕ) (c : J → ℕ) := Book.above K (primes A N (avoid K P c))

theorem places_mem {A N P : ℕ} [NeZero P] {c : J → ℕ} (hc : ∀ j, 1 ≤ c j)
    {v : FinPlace K} (hv : v ∈ places K A N P c) :
    A < v.resPrime.val ∧ v.resPrime.val ≤ N ∧ ¬v.resPrime.val ∣ avoid K P c :=
  ((prime_mem (avoid_pos K P hc)).mp (Book.above_iff.mp hv)).2

theorem amount (A N P : ℕ) [NeZero P] {c : J → ℕ} (hc : ∀ j, 1 ≤ c j) :
    Batch.mass (places K A N P c) = (primes A N (avoid K P c)).card := by
  have ht := Book.prime_above (K := K) (primes A N (avoid K P c)) (fun _ => 1)
    (fun p hp => ((prime_mem (avoid_pos K P hc)).mp hp).1)
  simpa only [Batch.mass,places,mul_one,sum_const,nsmul_eq_mul] using ht

theorem large {A N P : ℕ} [NeZero P] {c : J → ℕ} (hc : ∀ j, 1 ≤ c j) (hN : 4 ≤ N) :
    (N:ℝ)*log 2/log N - (A+1:ℝ) - log (avoid K P c)/log 2 ≤
      Batch.mass (places K A N P c) := by
  rw [amount K A N P hc]
  exact count hN (avoid_pos K P hc)

end Goldbach.Arithmetic.Terminal.Warm
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period NumberField Finset
open Real (log exp)
open scoped Classical BigOperators

variable (K : Type) [Field K] [NumberField K] {J : Type} [Fintype J]
  {P n A N : ℕ} {c : J → ℕ}

def reserve (A N d : ℕ) : ℝ := (N:ℝ)*log 2/log N - (A+1:ℝ) - log d/log 2

theorem allowed (p : Nat.Primes) (hd : ¬p.val ∣ avoid K P c) :
    ‖(discr K : ℂ_[p])‖ = 1 ∧ P.Coprime p.val ∧ ∀ j, (c j).Coprime p.val := by
  unfold avoid at hd
  refine ⟨?_,?_,?_⟩
  · rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap']
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun h => hd ?_)
    have he : p.val ∣ (discr K).natAbs :=
      Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp h)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _
  · exact (p.property.coprime_iff_not_dvd.mpr (fun h => hd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))).symm
  intro j
  exact (p.property.coprime_iff_not_dvd.mpr (fun h => hd
    (dvd_mul_of_dvd_right (h.trans (Finset.dvd_prod_of_mem c (mem_univ j))) _))).symm

variable [NeZero P]

theorem enough (hc : ∀ j, 1 ≤ c j) (hN : 4 ≤ N)
    (h : 0 < reserve A N (avoid K P c)) :
    (places K A N P c).Nonempty := by
  have hp : 0 < Batch.mass (places K A N P c) := h.trans_le (large K hc hN)
  by_contra hn
  rw [Batch.mass,Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hp
  exact lt_irrefl _ hp

theorem sound {U : Band} {W : ℝ} (hc : ∀ j, 1 ≤ c j)
    (hA : U.hi ≤ A * U.lo) (hw : log P + (2:ℝ)^n * log N ≤ W)
    (v : FinPlace K) (hv : v ∈ places K A N P c) :
    ‖(discr K : ℂ_[v.resPrime])‖ = 1 ∧ U.hi ≤ v.resPrime.val * U.lo ∧
      log P + (2:ℝ)^n * log v.resPrime.val ≤ W ∧ P.Coprime v.resPrime.val ∧
      ∀ j, (c j).Coprime v.resPrime.val := by
  obtain ⟨hl,hr,hd⟩ := places_mem K hc hv
  obtain ⟨hu,hp,hq⟩ := allowed K v.resPrime hd
  have he := Real.log_le_log (Nat.cast_pos.mpr v.resPrime.property.pos)
    (Nat.cast_le.mpr hr)
  refine ⟨hu,hA.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) U.pos.le),?_,hp,hq⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans hw

theorem headroom (hc : ∀ j, 1 ≤ c j) (hN : 4 ≤ N)
    {z : ℝ} (hs : ∀ i, (c i:ℝ) ≤ exp z) :
    (N:ℝ)*log 2/log N - (A+1:ℝ) -
      (log (discr K).natAbs + log P + Fintype.card J*z)/log 2 ≤ reserve A N (avoid K P c) := by
  have hz : 0 < (P:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : 0 < ((discr K).natAbs:ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hp (j) : 0 < (c j:ℝ) := Nat.cast_pos.mpr (hc j)
  have hprod : 0 < ∏ i, (c i:ℝ) := prod_pos fun i _ => hp i
  refine sub_le_sub le_rfl (div_le_div_of_nonneg_right ?_
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  rw [avoid,Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,
    Real.log_mul (mul_pos hd hz).ne' hprod.ne',Real.log_mul hd.ne' hz.ne',
    Real.log_prod (fun i _ => (hp i).ne')]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum (s := univ) (g := fun _ => z)
    (fun i _ => (Real.log_le_iff_le_exp (hp i)).mpr (hs i))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Goldbach.Arithmetic.Terminal.Warm
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period NumberField Finset
open Real (log exp)
open scoped Classical BigOperators

theorem geometric {d : ℕ} (hd : 6 ≤ d) : 8*d ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    rw [pow_succ]
    omega

theorem dyadic {d : ℕ} (hd : 6 ≤ d) {R : ℝ} (hr : R ≤ (2:ℝ)^d * log 2) :
    (2:ℝ)^d ≤ ((2^(2*d):ℕ):ℝ)*log 2/log (2^(2*d):ℕ) - ((2^d:ℕ)+1:ℝ) - R/log 2 := by
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hg : (8:ℝ)*d ≤ 2^d := by exact_mod_cast geometric hd
  have hu : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hh : 4*(2:ℝ)^d ≤ ((2^(2*d):ℕ):ℝ)*log 2/log (2^(2*d):ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,
      le_div_iff₀ (by positivity)]
    rw [show 2*d = d+d by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hg
      (by positivity : 0 ≤ (2:ℝ)^d*log 2)]
  have he := (div_le_iff₀ h₂).mpr hr
  have hm : (((2^d:ℕ) : ℝ)+1) ≤ 2*(2:ℝ)^d := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    linarith only [hu]
  linarith only [he,hh,hm]

variable (K : Type) [Field K] [NumberField K] {J : Type} [Fintype J]
  {P d : ℕ} [NeZero P] {c : J → ℕ} {z : ℝ}

theorem many (hc : ∀ j, 1 ≤ c j) (hs : ∀ i, (c i:ℝ) ≤ exp z) (hd : 6 ≤ d)
    (hD : log (discr K).natAbs + log P + Fintype.card J * z ≤ (2:ℝ)^d * log 2) :
    (2:ℝ)^d ≤ Batch.mass (places K (2^d) (2^(2*d)) P c) := by
  have hN : 4 ≤ 2^(2*d) := by
    exact (show (4:ℕ) ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ((dyadic hd hD).trans (headroom K hc hN hs)).trans (large K hc hN)

theorem available_set (hc : ∀ j, 1 ≤ c j) (hs : ∀ i, (c i:ℝ) ≤ exp z) (hd : 6 ≤ d)
    (hD : log (discr K).natAbs + log P + Fintype.card J * z ≤ (2:ℝ)^d * log 2) :
    (places K (2^d) (2^(2*d)) P c).Nonempty := by
  have ht := many K hc hs hd hD
  by_contra hn
  rw [Batch.mass,Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
  exact (not_le.mpr (by positivity : 0 < (2:ℝ)^d)) ht

end Goldbach.Arithmetic.Terminal.Warm
end

/-!
# 显式选择素位后的整批终端估计
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan Batch
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] {I : Sector}
  {b n k l j r : ℕ} {η κ C ℓ H h d w W z ρ L : ℝ}
  (M : Mixer B) (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (m : J → Bool) (c : J → ℕ) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (R : (J → Row B) → Leaf K b) (S : (J → Row B) → ℕ → Stage K b)
  (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (V : J × E → Period.Band Gal(K/ℚ))
  (g : Stretch η) (hk : 0 < κ)
  (T : (J → Row B) → Tree η n I) (a : (J → Row B) → Path n → J × E → ℕ)

def cooling (J E : Type) [Fintype J] [Fintype E] (η : ℝ) (n r : ℕ) (L W z C : ℝ) :=
  maxCost (J × E) η n L (W+Fintype.card J*z+C+1) / (2:ℝ)^r

include M in
theorem cooling_le (P : ℕ) [NeZero P] (hb : 0 < b) (hr : 6 ≤ r)
    (hD : log (discr K).natAbs + log P + Fintype.card J * z ≤ (2:ℝ)^r * log 2)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ i, (c i:ℝ) ≤ exp z)
    (hl : 0 < L) (hm : ∀ e, L ≤ (V e).lo) (hW : 0 ≤ W) (hz : 0 ≤ z)
    (hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y)
    (hbox : ∀ y, RangeBound (R y) (S y) β C ℓ) :
    Batch.warmFee (packets R S β C ℓ H V g hk T a) (places K (2^r) (2^(2*r)) P c) κ ≤
      cooling J E η n r L W z C := by
  have h₀ := (hbox (fun _ => .inl M.root)).pos
  have hs' := available_set K hc hs hr hD
  refine (sheet M V g hk T a hbox hb hl hm hz hsize hs').trans ?_
  have hn : 0 ≤ unitCost η n L (W + Fintype.card J*z + C + 1) :=
    unit_nonneg g hl (by positivity)
  exact div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hn))
    (by positivity) (many K hc hs hr hD)

set_option maxHeartbeats 2250000 in
theorem estimate (Ξ : PriceSystem K) (P : ℕ) [NeZero P] (U : Band)
    (hb : 0 < b) (hρ : 0 < ρ) (h0 : 0 ≤ w) (hd : w ≤ d) (hr : 6 ≤ r)
    (hD : log (discr K).natAbs + log P + Fintype.card J * z ≤ (2:ℝ)^r * log 2)
    (hU : U.hi ≤ (2:ℝ)^r * U.lo) (hl : 0 < L) (hm : ∀ e, L ≤ (V e).lo)
    (hV : Period.Arch.DisjointTags V) (hv : aligned u V)
    (hu : ∀ i, Set.Ico (V i).lo (V i).hi ⊆ (U : Set ℝ))
    (hcap : log P + (2:ℝ)^n * (2*r * log 2) ≤ W)
    (hW : 0 ≤ W) (hz : 0 ≤ z)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ i, (c i:ℝ)*2^k ≤ exp z)
    (hY : d + Fintype.card J*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (ha : ∀ y j i, a y j i ≤ 1)
    (he : ∀ y, ∑ j, a y j = initial (copies J q) y)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y)
    (hbox : ∀ y, RangeBound (R y) (S y) β C ℓ) :
    let F := packets R S β C ℓ H V g hk T a
    let x := board M u q m Y
    let b₀ := finrank ℚ K * (W-log P)
    premium F Ξ.C (finish M c F P h (level x d w)) (fixed H V g hk a P h) ≤
      Board.bill (src u q) (M.dst u q) Y.t (M.notch u q) b₀ d Y.U m w
        (finrank ℚ K * toll M J C ℓ n k) +
      4*n*η*offset x d w*(finrank ℚ K*W) + cooling J E η n r L W z C := by
  have hs' (i) : (c i:ℝ) ≤ exp z :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
      (hs i)
  have hu' : U.hi ≤ ((2^r:ℕ):ℝ) * U.lo := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hU
  have hw' : log P + (2:ℝ)^n * log (2^(2*r):ℕ) ≤ W := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact hcap
  let s := places K (2^r) (2^(2*r)) P c
  have hev := sound K hc hu' hw'
  have hs₀ : s.Nonempty := available_set K hc hs' hr hD
  have hout := Batch.close M u q m c Y R S β V g hk T a Ξ P U s hs₀ hb hρ h0 hd
    (fun v h => (hev v h).1) hu (fun v h => (hev v h).2.1) hV hv
    (fun v h => (hev v h).2.2.1) (fun v h => (hev v h).2.2.2.1) hW hz hc hs
    (fun v h i _ => (hev v h).2.2.2.2 i)
    hY hH hn ha he hx hsize hbox
  exact hout.trans (add_le_add le_rfl
    (cooling_le (H := H) M c R S β V g hk T a P hb hr hD hc hs' hl hm hW hz hsize hbox))

end Goldbach.Arithmetic.Terminal.Warm
end
end FileGBWarm

section FileGBShift
/-!
# 高度与前缀的共同平均

只在实际可能触及的长方形内对剩余费用作估计。
位移可长于平均区间。整个测试共用两个平均指标。
-/
noncomputable section
namespace Goldbach.Arithmetic.Moving
open Finset
open scoped BigOperators

variable (N m n : ℕ) (f : ℕ → ℝ) {C : ℝ}

theorem ends :
    (∑ i ∈ range N, (f (m + i) - f i)) =
    ∑ i ∈ range m, (f (N + i) - f i) := by
  have h := sum_range_add f N m
  have k := sum_range_add f m N
  rw [Nat.add_comm m N] at k
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [h,k]

def toll (N m : ℕ) (C : ℝ) := m * (2*C) / N

theorem slide (h : ∀ i < N + m, |f i| ≤ C) :
    |(𝔼 i ∈ range N, f (m + i)) - 𝔼 i ∈ range N, f i| ≤ toll N m C := by
  rw [← expect_sub_distrib,expect_eq_sum_div_card,ends,card_range,abs_div,
    Nat.abs_cast,toll]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh : (∑ _ ∈ range m, 2*C) = (m:ℝ)*(2*C) := by simp
  refine le_trans (sum_le_sum fun i hi => ?_) hh.le
  have hi' := mem_range.mp hi
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (h _ (Nat.add_lt_add_left hi' _)) (h _ (by omega))

def table (N : ℕ) (v : ℕ → ℕ → ℝ) := 𝔼 i ∈ range N, 𝔼 l ∈ range N, v i l
def move (m n : ℕ) (v : ℕ → ℕ → ℝ) (i l : ℕ) := v (m + i) (n + l)

theorem both (v : ℕ → ℕ → ℝ) (hN : 0 < N)
    (h : ∀ i < N + m, ∀ l < N + n, |v i l| ≤ C) :
    |table N (move m n v) - table N v| ≤ toll N (m+n) C := by
  let z (i : ℕ) := 𝔼 l ∈ range N, v i (n+l)
  have hp : (range N).Nonempty := nonempty_range_iff.mpr hN.ne'
  have hv (i) (hi : i < N + m) : |z i| ≤ C := by
    refine (abs_expect_le (range N) _).trans (expect_le hp fun l hl => ?_)
    have := mem_range.mp hl
    exact h i hi _ (by omega)
  have h1 : |table N (move m n v) - 𝔼 i ∈ range N, z i| ≤ toll N m C :=
    slide N m z hv
  have h2 : |(𝔼 i ∈ range N, z i) - table N v| ≤ toll N n C := by
    rw [table,← expect_sub_distrib]
    refine (abs_expect_le ..).trans (expect_le hp fun i hi => ?_)
    exact slide N n (v i) (h i (by have := mem_range.mp hi; omega))
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq
    (by simp only [toll,Nat.cast_add,add_mul,add_div]))

theorem subtract (v w : ℕ → ℕ → ℝ) :
    table N (fun i l => v i l - w i l) = table N v - table N w := by
  simp only [table,expect_sub_distrib]

theorem add (v w : ℕ → ℕ → ℝ) :
    table N (fun i l => v i l + w i l) = table N v + table N w := by
  simp only [table,expect_add_distrib]

theorem line (a : ℝ) (v : ℕ → ℕ → ℝ) :
    table N (fun i l => a * v i l) = a * table N v := by
  simp only [table,← mul_expect]

theorem constant (hN : 0 < N) (a : ℝ) : table N (fun _ _ => a) = a := by
  have hp : (range N).Nonempty := nonempty_range_iff.mpr hN.ne'
  simp only [table,expect_const hp]

theorem mono {v w : ℕ → ℕ → ℝ}
    (h : ∀ i < N, ∀ l < N, v i l ≤ w i l) : table N v ≤ table N w :=
  expect_le_expect fun i hi => expect_le_expect fun l hl =>
    h i (mem_range.mp hi) l (mem_range.mp hl)

/- A transfer formula for the raw price. Only the remainder has to be
bounded. No sign or convexity condition is imposed on the raw price. -/
theorem transfer (v a : ℕ → ℕ → ℝ) (hN : 0 < N)
    (h : ∀ i < N + m, ∀ l < N + n, |v i l - a i l| ≤ C) :
    |(table N (move m n v) - table N v) -
      (table N (move m n a) - table N a)| ≤ toll N (m+n) C := by
  have hx := both N m n (fun i l => v i l - a i l) hN h
  change |table N (fun i l => move m n v i l - move m n a i l) -
    table N (fun i l => v i l - a i l)| ≤ _ at hx
  rw [subtract,subtract,sub_sub_sub_comm] at hx
  exact hx

variable (d w : ℝ) (b : ℕ → ℝ)

def floor (d w : ℝ) (b : ℕ → ℝ) (i l : ℕ) := (d + (i:ℝ)*w) * b l

theorem height_step (v : ℕ → ℕ → ℝ) (hN : 0 < N)
    (h : ∀ i < N + m, ∀ l < N, |v i l - floor d w b i l| ≤ C) :
    |table N (move m 0 v) - table N v - (m*w) * (𝔼 l ∈ range N, b l)| ≤ toll N m C := by
  have he : table N (move m 0 (floor d w b)) - table N (floor d w b) =
      (m*w) * (𝔼 l ∈ range N, b l) := by
    rw [← subtract]
    have eq : (fun i l => move m 0 (floor d w b) i l - floor d w b i l) =
        fun _ l => m*w*b l := by
      funext i l
      simp only [move,floor,Nat.zero_add,Nat.cast_add]
      ring
    rw [eq,table,expect_const (nonempty_range_iff.mpr hN.ne'),← mul_expect]
  rw [← he]
  exact transfer N m 0 v (floor d w b) hN h

theorem prefix_step (v : ℕ → ℕ → ℝ) (hN : 0 < N) {p : ℝ}
    (hb : ∀ l, b l - b (1+l) = p)
    (h : ∀ i < N, ∀ l < N + 1, |v i l - floor d w b i l| ≤ C) :
    |table N v - table N (move 0 1 v) - p * (𝔼 i ∈ range N, (d + (i:ℝ)*w))| ≤ toll N 1 C := by
  have he : table N (move 0 1 (floor d w b)) - table N (floor d w b) =
      -(p * (𝔼 i ∈ range N, (d + (i:ℝ)*w))) := by
    rw [← subtract]
    have eq : (fun i l => move 0 1 (floor d w b) i l - floor d w b i l) =
        fun (i _ : ℕ) => -p*(d+(i:ℝ)*w) := by
      funext i l
      simp only [move,floor,Nat.zero_add]
      rw [← hb l]
      ring
    rw [eq,table]
    simp only [expect_const (nonempty_range_iff.mpr hN.ne')]
    rw [← mul_expect,neg_mul]
  have hx := transfer N 0 1 v (floor d w b) hN h
  rw [he,← abs_neg,neg_sub] at hx
  refine le_trans (le_of_eq (congrArg abs ?_)) hx
  ring

end Goldbach.Arithmetic.Moving
end
end FileGBShift

section FileGBSelect
/-!
# 同一历史下的双平均

所有顶、候选和各步共用一张有限长方形。终端只要求可实现历史的
上界，途中只用恒等延伸的下界。允许每步剔除实际不可用的候选。
-/
noncomputable section
namespace Goldbach.Arithmetic.Moving
open Finset
open scoped BigOperators

variable {C : Type} {r N : ℕ}

abbrev Cell := ℕ → ℕ → ℝ

theorem scan_amount (N : ℕ) (price : C → Cell) (s : List C) :
    table N (fun i l => Board.amount (fun c => price c i l) s) =
      Board.amount (fun c => table N (price c)) s := by
  simp only [table,Board.amount,expect_sum_comm]

theorem admissible (live : List C → Prop) (ok : List C → C → Prop)
    (h0 : live []) (hr : 0 < r)
    (next : ∀ s : List C, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (v : List C → ℝ) (price : C → ℝ) (a ε : ℝ)
    (he : ∀ s : List C, live s → s.length = r →
      a * (v s - v []) ≤ Board.amount price s + r * ε) :
    ∃ s : List C, live s ∧ s.length < r ∧
      ∀ c, ok s c → a * (v (c::s) - v s) - price c ≤ ε := by
  by_contra! h
  have go : ∀ n : ℕ, n ≤ r → ∃ s : List C, live s ∧ s.length = n ∧
      (0 < n → Board.amount price s + n*ε < a*(v s - v [])) := by
    intro n hn
    induction n with
    | zero => exact ⟨[],h0,rfl,fun h => (lt_irrefl _ h).elim⟩
    | succ n ih =>
      obtain ⟨s,hv,hs,he⟩ := ih (Nat.le_of_succ_le hn)
      have hlt : s.length < r := by rw [hs]; exact hn
      obtain ⟨c,hc,hp⟩ := h s hv hlt
      have hlo : Board.amount price s + n*ε ≤ a*(v s - v []) := by
        rcases Nat.eq_zero_or_pos n with h0|hpos
        · have hnil := List.eq_nil_of_length_eq_zero (hs.trans h0)
          simp [h0,hnil,Board.amount]
        · exact (he hpos).le
      refine ⟨c::s,next s hv hlt c hc,by simp [hs],fun _ => ?_⟩
      rw [Board.head,Nat.cast_succ]
      linarith
  obtain ⟨s,hv,hs,hg⟩ := go r le_rfl
  exact (hg hr).not_ge (he s hv hs)

def shortfall (N : ℕ) (v : List C → Cell) (base : List C → C → Cell)
    (price : C → Cell) (a : ℝ) (s : List C) (c : C) :=
  table N fun i l => a*(v (c::s) i l - base s c i l) - price c i l

set_option maxHeartbeats 410000 in
theorem chain (N : ℕ) (live : List C → Prop) (ok : List C → C → Prop)
    (h0 : live []) (hr : 0 < r)
    (next : ∀ s : List C, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (v : List C → Cell) (base : List C → C → Cell) (price : C → Cell)
    (initial tail : Cell) {a e0 e1 : ℝ} (ha : 0 ≤ a)
    (start : table N initial ≤ table N (v []) + e0)
    (step : ∀ s : List C, live s → s.length < r → ∀ c, ok s c →
      table N (v s) ≤ table N (base s c) + e1)
    (finish : ∀ s : List C, live s → s.length = r → ∀ i < N, ∀ l < N,
      a * (v s i l - initial i l) ≤
        Board.amount (fun c => price c i l) s + a * tail i l) :
    ∃ s : List C, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall N v base price a s c ≤ a * ((e0 + table N tail) / r + e1) := by
  let ε := a * ((e0 + table N tail) / r)
  have stop (s : List C) (hv : live s) (hs : s.length = r) :
      a * (table N (v s) - table N (v [])) ≤
        Board.amount (fun c => table N (price c)) s + r*ε := by
    have hb := mono N (v := fun i l => a * (v s i l - initial i l))
      (w := fun i l => Board.amount (fun c => price c i l) s + a * tail i l)
      (finish s hv hs)
    rw [line,subtract,add,scan_amount,line] at hb
    have hm : (r:ℝ)*ε = a * (e0 + table N tail) := by
      unfold ε
      rw [mul_left_comm,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]
    rw [hm]
    linarith only [hb,mul_le_mul_of_nonneg_left start ha]
  obtain ⟨s,hv,hs,he⟩ := admissible live ok h0 hr next (fun s => table N (v s))
    (fun c => table N (price c)) a ε stop
  refine ⟨s,hv,hs,fun c hc => ?_⟩
  rw [shortfall,subtract,line,subtract,mul_add a]
  change _ ≤ ε + a*e1
  linarith only [he c hc,mul_le_mul_of_nonneg_left (step s hv hs c hc) ha]

end Goldbach.Arithmetic.Moving
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Moving NumberField Finset
open scoped Classical BigOperators

variable {B E C : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K]
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
variable {R : ℝ} {h j : ℕ} (H : Schedule.Layout M R h j (M.notch u q))

def fees (mix : C → Bool) (b : ℕ → ℝ) (c : C) : Cell :=
  fun _ l => M.tagged u q (b l) H.U H.t (mix c)

def rest (b : ℕ → ℝ) (r : ℕ) (w A θ : ℝ) : Cell :=
  fun _ l => Board.remainder r (b l) H.U w A (∑ i, src u q i) θ

include M in
theorem scale_positive : 0 < Board.scale B := by
  let _ : Nonempty B := ⟨M.root⟩
  have hp : 0 < Fintype.card B := Fintype.card_pos
  unfold Board.scale
  positivity

set_option maxHeartbeats 490000 in
theorem select (hR : 0 < R) {θ : ℝ} (hθ : 0 < θ) (hs : θ * H.U ≤ 1)
    (N : ℕ) {r : ℕ} (hr : 0 < r) (mix : C → Bool) (b d : ℕ → ℝ)
    (w A : ℝ) (live : List C → Prop) (ok : List C → C → Prop)
    (h0 : live [])
    (next : ∀ s : List C, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (v : List C → Cell) (base : List C → C → Cell) {e0 e1 : ℝ}
    (start : table N (fun i l => d i * b l) ≤ table N (v []) + e0)
    (step : ∀ s : List C, live s → s.length < r → ∀ c, ok s c →
      table N (v s) ≤ table N (base s c) + e1)
    (finish : ∀ s : List C, live s → s.length = r → ∀ i < N, ∀ l < N,
      v s i l ≤ M.fullCharge u q H mix (b l) (d i) s w A) :
    ∃ s : List C, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall N v base (M.fees u q H mix b) (Board.scale B) s c ≤
        Board.scale B * ((e0 + table N (M.rest u q H b r w A θ)) / r + e1) := by
  refine chain N live ok h0 hr next v base _ _ _ M.scale_positive.le start step ?_
  intro s hv hlen i hi l hl
  have he := M.terminal u q H mix (b l) (d i) hR hθ hs w A s
  rw [hlen] at he
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (finish s hv hlen i hi l hl) (le_refl (d i*b l))) M.scale_positive.le).trans he

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic
open Goldbach.Cubic.Period NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

/- All errors below have their signs. The two mixed prices and the
reserve may depend on the place. The measured zero scale increment
and the reference increment are common. -/
structure Trial (K : Type) [Field K] [NumberField K] where
  zero : ℝ
  minus : ℝ
  arch : ℝ
  outside : ℝ
  reference : ℝ
  warm : FinPlace K → ℝ
  coldY : FinPlace K → ℝ
  warmY : FinPlace K → ℝ
  reserve : FinPlace K → ℝ
  prior : FinPlace K → ℝ

namespace Trial
variable {K : Type} [Field K] [NumberField K] (Y : Trial K)

def formula (S : Finset ℕ) :=
  Book.total S (fun v => Y.zero - Y.warm v) + Y.outside -
    (Y.minus - Y.zero + Y.arch)

def markers (S : Finset ℕ) (width leaf : ℝ) :=
  Y.arch - (Y.outside + Book.total S Y.prior + width + leaf)

def pure (increment : ℝ) := (Y.minus - Y.zero) - (increment - Y.reference)

def contact (v : FinPlace K) := Y.prior v - (Y.coldY v - Y.warmY v)

def overlap (fee : FinPlace K → ℝ) (v : FinPlace K) :=
  fee v - (Y.warmY v - Y.warm v - Y.reserve v)

def mix (increment : ℝ) (v : FinPlace K) :=
  (Y.coldY v - Y.zero - Y.reserve v) - (increment - Y.reference)

def residual (S : Finset ℕ) (fee : FinPlace K → ℝ) (width leaf x y : ℝ) :=
  Y.formula S + Y.markers S width leaf + Y.pure x +
    Book.total S (fun v => Y.contact v + Y.overlap fee v + Y.mix y v)

theorem cancel (A p T : ℕ) (fee : FinPlace K → ℝ) (width leaf x y : ℝ) :
    Y.residual (Book.run A p T) fee width leaf x y =
      Book.total (Book.run A p T) fee - width - leaf -
        (x - Y.reference) - (Book.run A p T).card * (y - Y.reference) := by
  let V := Book.run A p T
  have eq : (fun v => Y.contact v + Y.overlap fee v + Y.mix y v) =
      fee + Y.prior - (fun v => Y.zero - Y.warm v) -
        (fun _ => y - Y.reference) := by
    funext v
    simp only [contact,overlap,mix,Pi.add_apply,Pi.sub_apply]
    ring
  rw [residual,eq,map_sub,map_sub,map_add,Book.total_const]
  unfold formula markers pure
  ring

theorem upper (S : Finset ℕ) (fee : FinPlace K → ℝ) (width leaf x y : ℝ)
    {a b c : ℝ} {d e f : FinPlace K → ℝ}
    (ha : Y.formula S ≤ a) (hb : Y.markers S width leaf ≤ b) (hc : Y.pure x ≤ c)
    (hd : ∀ v ∈ Book.above K S, Y.contact v ≤ d v)
    (he : ∀ v ∈ Book.above K S, Y.overlap fee v ≤ e v)
    (hf : ∀ v ∈ Book.above K S, Y.mix y v ≤ f v) :
    Y.residual S fee width leaf x y ≤ a+b+c+Book.total S (d+e+f) := by
  refine add_le_add (add_le_add (add_le_add ha hb) hc) ?_
  change ∑ v ∈ Book.above K S, v.place.weight * (Y.contact v + Y.overlap fee v + Y.mix y v) ≤
    ∑ v ∈ Book.above K S, v.place.weight * (d v + e v + f v)
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hd v hv) (he v hv)) (hf v hv)) v.place.weight_pos.le

end Trial
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {B E : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (P : ∀ v : FinPlace K, Prism v.resPrime K) (F : FormData K) (p T : ℕ) (x : ℝ)

set_option maxHeartbeats 460000 in
theorem reconcile (hs : Arch.DisjointTags u) (hL : ∀ p, (L p x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K)
    (c : Nat.Primes) (hc : c.val ∈ Book.run F.cutoff p T) (j : ℕ)
    (b U : ℝ) (t : B → ℝ) (Y : Trial K) (leaf A D : ℝ) :
    M.netJ u q (Book.data L P F p) x - error u q (j * Real.log c.val) - leaf =
      (A - M.tagged u q b U t false) +
      (Book.run F.cutoff p T).card * (D - M.tagged u q b U t true) +
      (1 + (Book.run F.cutoff p T).card : ℝ) * (M.clean u q b U t - Y.reference) +
      Y.residual (Book.run F.cutoff p T) (M.assessed L P x u q c.val j t)
        (b * (depthSum u q / Fintype.card Gal(K/ℚ))) leaf
        (A - Fintype.card B * U * b) D := by
  rw [← M.joint_fee u q b U t x L P F p T hs hL ht hd c hc j,Y.cancel]
  unfold rightOff leftOff
  ring

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Moving
open Finset
open scoped BigOperators

variable {I : Type} [Fintype I]

def mean (N : ℕ) : (I → Cell) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 u, table N (f u)
  map_add' f g := by
    simp only [table,Pi.add_apply,expect_add_distrib]
  map_smul' c f := by
    simp only [table,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_expect]

theorem mean_le [Nonempty I] {N : ℕ} {f : I → Cell} {z : ℝ}
    (h : ∀ u, table N (f u) ≤ z) : mean N f ≤ z :=
  expect_le univ_nonempty fun u _ => h u

theorem mean_const [Nonempty I] {N : ℕ} (hn : 0 < N) (z : ℝ) :
    mean (I := I) N (fun _ _ _ => z) = z := by
  change 𝔼 _ : I, table N (fun _ _ => z) = z
  rw [expect_const univ_nonempty,constant N hn]

theorem mean_mono {N : ℕ} {f g : I → Cell}
    (h : ∀ u, ∀ i < N, ∀ l < N, f u i l ≤ g u i l) : mean N f ≤ mean N g :=
  expect_le_expect fun u _ => mono N (h u)

/- The reference is needed only in candidate average. The other two
price differences are taken before averaging over the finite grid. -/
theorem pool [Nonempty I] (N : ℕ) {f x y loss err : I → Cell} {s a b c : ℝ}
    (hs : 0 ≤ s) (eq : ∀ u i l, f u i l =
      x u i l + s * y u i l + (1+s) * loss u i l + err u i l)
    (hx : ∀ u, table N (x u) ≤ a) (hy : ∀ u, table N (y u) ≤ a)
    (hl : mean N loss ≤ b) (he : mean N err ≤ c) :
    mean N f ≤ (1+s)*(a+b) + c := by
  have hf : f = x + s • y + (1+s) • loss + err := by
    funext u i l
    exact eq u i l
  rw [hf,map_add,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (add_le_add (add_le_add (add_le_add (mean_le hx)
    (mul_le_mul_of_nonneg_left (mean_le hy) hs))
    (mul_le_mul_of_nonneg_left hl (by positivity))) he).trans_eq ?_
  ring

theorem swap (N : ℕ) (f : I → Cell) :
    mean N f = table N (fun i l => 𝔼 u, f u i l) := by
  change (𝔼 u, table N (f u)) = _
  unfold table
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_comm _ _ _

end Goldbach.Arithmetic.Moving
end
end FileGBSelect

section FileGBEnd
/-!
# 终端误差只付一次

终端可随起点、前缀变动，网格平均放在总步数的分母内。
若用统一估计，则位次平移和转冷的显式余项只在总扫尾中出现。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Moving NumberField Finset
open scoped Classical BigOperators

variable {B E C : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K]
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
variable {R : ℝ} {h j : ℕ} (H : Schedule.Layout M R h j (M.notch u q))

set_option maxHeartbeats 630000 in
theorem select_extra (hR : 0 < R) {θ : ℝ} (hθ : 0 < θ) (hs : θ * H.U ≤ 1)
    (N : ℕ) {r : ℕ} (hr : 0 < r) (mix : C → Bool) (b d : ℕ → ℝ)
    (w A : ℝ) (live : List C → Prop) (ok : List C → C → Prop)
    (h0 : live [])
    (next : ∀ s : List C, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (v : List C → Cell) (base : List C → C → Cell) (err : Cell) {e0 e1 : ℝ}
    (start : table N (fun i l => d i * b l) ≤ table N (v []) + e0)
    (step : ∀ s : List C, live s → s.length < r → ∀ c, ok s c →
      table N (v s) ≤ table N (base s c) + e1)
    (finish : ∀ s : List C, live s → s.length = r → ∀ i < N, ∀ l < N,
      v s i l ≤ M.fullCharge u q H mix (b l) (d i) s w A + err i l) :
    ∃ s : List C, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall N v base (M.fees u q H mix b) (Board.scale B) s c ≤
        Board.scale B * ((e0 + (table N (M.rest u q H b r w A θ) + table N err)) / r + e1) := by
  rw [← Moving.add]
  refine chain N live ok h0 hr next v base (M.fees u q H mix b) (fun i l => d i*b l)
    (fun i l => M.rest u q H b r w A θ i l + err i l)
    M.scale_positive.le start step ?_
  intro s hv hlen i hi l hl
  have he := M.terminal u q H mix (b l) (d i) hR hθ hs w A s
  rw [hlen] at he
  let charge := M.fullCharge u q H mix (b l) (d i) s w A
  have hv' : v s i l - d i*b l ≤ charge - d i*b l + err i l := by
    have hh : v s i l ≤ charge + err i l := finish s hv hlen i hi l hl
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left hv' M.scale_positive.le).trans ?_
  rw [mul_add,mul_add,← add_assoc]
  exact add_le_add he le_rfl

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Moving NumberField Finset Board Mixer
open Real (log)
open scoped Classical BigOperators

variable {B E D K : Type} [Fintype B] [Fintype E] [Field K] [NumberField K]
  (M : Mixer B) (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
  {ρ : ℝ} {l j : ℕ} (Y : Schedule.Layout M ρ l j (M.notch u q))
  (mix : D → Bool)

def payment (C ℓ : ℝ) (n k r : ℕ) (e : ℝ) :=
  e * (gateLoss C ℓ n + r * (M.excess / 2^k) + log 7)

def overall (E : Type) [Fintype E] (η L W z C h e : ℝ) (n r p : ℕ) :=
  4*n*η*h*(e*W) + Warm.cooling (Fin r) E η n p L W z C

set_option maxHeartbeats 550000 in
theorem collect {η C ℓ d w h b W z L e value : ℝ} {n k p r : ℕ}
    (s : List D) (hlen : s.length = r) (hρ : 0 < ρ)
    (hw : 0 ≤ w) (hd : w ≤ d) (hh : d + r*Y.U ≤ h)
    (hn : 0 ≤ η) (he : 0 ≤ e) (hW : 0 ≤ W)
    (hv : value ≤ Board.bill (src u q) (M.dst u q) Y.t (M.notch u q) b d Y.U
      (fun i => mix (s.get i)) w (e*toll M (Fin s.length) C ℓ n k) +
      4*n*η*offset (board M u q (fun i => mix (s.get i)) Y) d w*(e*W) +
      Warm.cooling (Fin s.length) E η n p L W z C) :
    value ≤ M.fullCharge u q Y mix b d s w (payment M C ℓ n k r e) +
      overall E η L W z C h e n r p := by
  let m := fun i => mix (s.get i)
  have hh' : d + Fintype.card (Fin s.length)*Y.U ≤ h := by
    rw [Fintype.card_fin,hlen]
    exact hh
  have hs := inside M u q m Y hρ hw hd hh'
  have ht := hs.2 (fun _ => .inl M.root)
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht.1.trans ht.2) (by positivity : (0:ℝ) ≤ 4*n*η))
    (mul_nonneg he hW)
  have hpay : e*toll M (Fin s.length) C ℓ n k = payment M C ℓ n k r e := by
    rw [toll,drift,Fintype.card_fin,hlen,payment]
  rw [hpay,add_assoc] at hv
  have heq : Warm.cooling (Fin s.length) E η n p L W z C =
      Warm.cooling (Fin r) E η n p L W z C := by rw [hlen]
  exact hv.trans (add_le_add le_rfl (add_le_add hp heq.le))

end Goldbach.Arithmetic.Terminal
end

/-!
# 不等顶读数的中途费用

前缀已经在高处给出。每个输出向量只需补读整数商，
无需给中途历史使用素位、标记排位或尾概率。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone NumberField Finset
open Real (log exp)
open scoped Classical BigOperators

variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Y] {I : Sector} {A : Env X} {b P : ℕ} {R t h : ℝ}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  (β : Module.Basis Y ℤ (𝓞 K))

set_option maxHeartbeats 550000 in
theorem advance (old : Read L (fun _ => A)) (x : X → Fin b → 𝓞 K)
    (hp : 0 < P) (hr : log P ≤ R) (ht : t ≤ h)
    (he : A.Typed I x) (hx : ∀ z j i, |coord β i (x z j)| ≤ exp R)
    (hl : Read.tap (up t) (fun _ => x) ≤ old)
    (hm : ∀ j, Read.tap (up h) (fun _ z => modO P (x z j)) ≤ old) :
    (old ⊔ Read.tap (up h) (fun _ => x)).cost ≤ old.cost +
      Asymptotic.const u (I.mass*b*((h-t)*(Fintype.card Y*(R-log P+log 7)))) := by
  let z : X → Fin b → 𝓞 K := fun _ _ => 0
  let q := vector β P x z
  have hq : Read.tap (up t) (fun _ => q) ≤ old := by
    refine Read.le_iff.mpr fun W y hy => ?_
    exact World.sees_tap.mpr ⟨hy.assigns,(World.sees_tap.mp (hy.mono hl)).2.map
      (fun _ w j => reveal β P (w j) 0)⟩
  have hd : Read.tap (up h) (fun _ => x) ≤ old ⊔ Read.tap (up h) (fun _ => q) := by
    refine vector_read fun j => Read.le_iff.mpr fun W y hy => ?_
    obtain ⟨ha,hb⟩ := World.sees_sup.mp hy
    have hn := modular β old (fun w => x w j) hp (hm j)
    have hk := (World.sees_tap.mp (ha.mono hn)).2
    have hw := (World.sees_tap.mp hb).2.map (fun _ w => w j)
    have hu := hk.map₂ hw (fun _ v r => v + P • r)
    refine World.sees_tap.mpr ⟨ha.assigns,hu.congr ?_⟩
    refine .of_forall fun i => funext fun w => ?_
    change rem β P (x (y i w) j) + P • reveal β P (x (y i w) j) 0 = x (y i w) j
    rw [reconstruct,smul_zero,add_zero]
  have hz : A.Typed I z := fun _ _ _ => rfl
  have hb : ∀ w j i, |coord β i (z w j)| ≤ exp (R-log P) := by
    intro w j i
    rw [show z w j = 0 from rfl,map_zero,abs_zero]
    exact (Real.exp_pos _).le
  have hu := ((tap β L hp hr ht x z he hz hx hb).sup_left old).cost
  rw [sup_eq_left.mpr hq,Fintype.card_fin] at hu
  refine (Read.cost_mono (sup_le le_sup_left hd)).trans (hu.trans_eq ?_)
  congr 2
  ring

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open Real (log exp)
open scoped Classical BigOperators

variable {K B J Y : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype Y] {I : Sector} {b : ℕ}
  (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (β : Basis Y ℤ (𝓞 K)) (P : ℕ) [NeZero P] (H t : ℝ)
  (h : (J → Row B) → ℝ) {R : ℝ}
  {v : FinPlace K} {δ : ℝ} (L : ScaledModel v δ)

theorem read_mono {g : (J → Row B) → ℝ} (hh : ∀ a, h a ≤ g a) :
    (finish M c F P H h).read L ≤ (finish M c F P H g).read L := by
  rw [read_finish,read_finish,tops,tops]
  refine sup_le_sup le_rfl (Finset.sup_le fun a ha => ?_)
  exact lower_tap (hh a) (Finset.le_sup
    (f := fun i => Read.tap (up (g i)) (fun _ => transformed M c (raw F) i)) ha)

theorem price_mono {Ξ : TestPrice K} (hΞ : Ξ.At v δ)
    {g : (J → Row B) → ℝ} (hh : ∀ a, h a ≤ g a) :
    Ξ.cost (finish M c F P H h) ≤ Ξ.cost (finish M c F P H g) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine hΞ.le (.cost (finish M c F P H h)) (.cost (finish M c F P H g)) fun L => ?_
  change L.testPrice.cost (finish M c F P H h) ≤ L.testPrice.cost (finish M c F P H g)
  rw [← Asymptotic.const_le (u := L.U),L.const_testPrice,L.const_testPrice]
  exact Read.cost_mono (read_mono M c F P H h L hh)

theorem premium_mono {Ξ : TestPrice K} (hΞ : Ξ.At v δ)
    {g : (J → Row B) → ℝ} (hh : ∀ a, h a ≤ g a) (a : (J → Row B) → ℝ) :
    premium F Ξ (finish M c F P H h) a ≤ premium F Ξ (finish M c F P H g) a :=
  sub_le_sub (div_le_div_of_nonneg_right
    (sub_le_sub (price_mono M c F P H h hΞ hh) le_rfl)
    (mul_nonneg (mul_nonneg I.mass_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) le_rfl

set_option maxHeartbeats 750000 in
theorem first_read (hr : log P ≤ R) (hh : ∀ a, t ≤ h a) (hH : ∀ a, h a ≤ H)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    ((finish M c F P H h).read L).cost ≤ ((inspect F P H t).read L).cost +
      Asymptotic.const L.U (I.mass*b*∑ a, (h a-t)*(Fintype.card Y*(R-log P+log 7))) := by
  let out (a : J → Row B) : Read L.series (fun _ => env F) :=
    Read.tap (up (h a)) (fun _ => transformed M c (raw F) a)
  let fee (a : J → Row B) := I.mass*b*((h a-t)*(Fintype.card Y*(R-log P+log 7)))
  let D := (inspect F P H t).read L
  rw [read_finish,tops,Finset.mul_sum]
  refine (Read.cost_mono (sup_le_sup (paid F L P H t) le_rfl)).trans ?_
  refine read_all D out (fun _ => 0) fee ?_
  intro old ho a _
  refine advance β old (result M c F a).out (NeZero.pos P) hr (hh a)
    (result M c F a).typed (hx a) (vector_read ?_) ?_
  · exact fun i => (floor_signal M c (raw F) t D a (low F L P H t) i).trans ho
  · exact fun i => lower_tap (hH a)
      ((residue_signal M c (raw F) H D a (high F L P H t) i).trans ho)

set_option maxHeartbeats 550000 in
theorem first_price {Ξ : TestPrice K} (hΞ : Ξ.At v δ)
    (hr : log P ≤ R) (hh : ∀ a, t ≤ h a) (hH : ∀ a, h a ≤ H)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    Ξ.cost (finish M c F P H h) ≤ (∑ a, Ξ.cost (Plain.assay (F a) P H t)) +
      I.mass*b*∑ a, (h a-t)*(Fintype.card Y*(R-log P+log 7)) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  rw [← group_cost F hΞ (fun a => Plain.assay (F a) P H t)]
  let charge := I.mass*b*∑ a, (h a-t)*(Fintype.card Y*(R-log P+log 7))
  refine hΞ.le (.cost (finish M c F P H h))
    ((TestPrice.Aff.cost (inspect F P H t)).add (.const charge)) fun L => ?_
  change L.testPrice.cost (finish M c F P H h) ≤ L.testPrice.cost (inspect F P H t) + charge
  rw [← Asymptotic.const_le (u := L.U),map_add,L.const_testPrice,L.const_testPrice]
  exact first_read M c F β P H t h L hr hh hH hx

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] {I : Sector} {b n k : ℕ}
  {η κ C ℓ H h d D W z : ℝ} (M : Mixer B)

def excessWidth (J : Type) [Fintype J] (z C ℓ : ℝ) (n k : ℕ) :=
  gateLoss C ℓ n + (Fintype.card J * z + M.drift J k)

theorem upper_radius (hz : 0 ≤ z) (v : J → Row B) :
    radiusAt M W C ℓ z n k v ≤ W + excessWidth M J z C ℓ n k := by
  have hu : boost z v ≤ Fintype.card J*z := by
    rw [boost,← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun j _ => ?_
    rcases v j with i|i|i
    · exact le_rfl
    · exact hz
    · exact hz
  rw [radiusAt,excessWidth,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add hu le_rfl))

theorem positive_width (hc : 0 ≤ C) (hl : 0 ≤ ℓ) (hz : 0 ≤ z) :
    0 ≤ excessWidth M J z C ℓ n k := by
  have hx : 0 ≤ (2:ℝ)^n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold excessWidth gateLoss drift excess
  positivity

theorem upper_mean {A : Type} [Fintype A] [Nonempty A]
    (t : A → ℝ) (P : ℕ) (W e d D l : ℝ) (hl : 0 ≤ l)
    (he : 0 ≤ e) (ht : ∀ a, t a ≤ d+D) :
    d*(e*(W-log P)) + (𝔼 a, (t a-d)*(e*((W+l)-log P+log 7))) ≤
      (𝔼 a, t a)*(e*(W-log P)) + D*(e*(l+log 7)) := by
  have hp : 0 ≤ e*(l+log 7) :=
    mul_nonneg he (add_nonneg hl (Real.log_nonneg (by norm_num)))
  have hq : (𝔼 a, t a) - d ≤ D :=
    sub_le_iff_le_add.mpr ((expect_le univ_nonempty (fun a _ => ht a)).trans_eq (add_comm _ _))
  rw [← expect_mul,expect_sub_distrib,Fintype.expect_const]
  linarith only [mul_le_mul_of_nonneg_right hq hp]

def rough (J : Type) [Fintype J] (C ℓ z D e : ℝ) (n k : ℕ) :=
  D*(e*(excessWidth M J z C ℓ n k + log 7))

namespace Batch

variable (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ) (c : J → ℕ)
  (R : (J → Row B) → Leaf K b) (S : (J → Row B) → ℕ → Stage K b)
  (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (V : J × E → Period.Band Gal(K/ℚ))
  (g : Stretch η) (hk : 0 < κ)
  (T : (J → Row B) → Tree η n I) (a : (J → Row B) → Path n → J × E → ℕ)

set_option maxHeartbeats 1400000 in
theorem midway (Ξ : PriceSystem K) (P : ℕ) [NeZero P]
    (t : (J → Row B) → ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (ht : ∀ i, d ≤ t i) (ht' : ∀ i, t i ≤ d+D)
    (hh : d + D ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (hv : aligned u V)
    (hP : log P ≤ W) (hz : 0 ≤ z)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ i, (c i:ℝ)*2^k ≤ exp z)
    (ha : ∀ y j i, a y j i ≤ 1)
    (he : ∀ y, ∑ j, a y j = initial (copies J q) y)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y)
    (hbox : ∀ y, RangeBound (R y) (S y) β C ℓ) :
    let F := packets R S β C ℓ H V g hk T a
    premium F Ξ.C (finish M c F P h t) (fixed H V g hk a P h) ≤
      (𝔼 i, t i)*(finrank ℚ K*(W-log P)) +
        rough M J C ℓ z D (finrank ℚ K) n k + 4*n*η*d*(finrank ℚ K*W) := by
  intro F
  let _ : Nonempty B := ⟨M.root⟩
  let y₀ : J → Row B := fun _ => .inl M.root
  let l := excessWidth M J z C ℓ n k
  have hl : 0 ≤ l := positive_width M (hbox y₀).pos (hbox y₀).margin hz
  have hW : 0 ≤ W := (Real.log_nonneg (by exact_mod_cast NeZero.pos P : (1:ℝ) ≤ P)).trans hP
  have hbounded (i) : RangeBound.Bounded (R i) C ℓ n (F i) :=
    bounded (hbox i) V (windows V g n hk) (T i) (live V ∘ a i)
  have hread (i) (x') (s) (j) : |coord β j ((result M c F i).out x' s)| ≤ exp (W+l) := by
    rw [result_out]
    exact (pack_length M c β F (fun i (x : Domain F) => x i)
        hbox hbounded hsize hc hs i x' s j).trans (Real.exp_le_exp.mpr (upper_radius M hz i))
  have hcost (i) : Plain.cost (R i) n ≤
      finrank ℚ K * W + width (withOrders V (∑ j, a i j)) := by
    rw [width_input q a V u hv he hx i,Plain.cost,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (hsize i) (Nat.cast_nonneg _)
  have hu := plain_fee R S β C ℓ H V g hk T a Ξ.C_transfer P hb hd
    ((ht y₀).trans ((ht' y₀).trans hh)) hH hn ha hW hcost
  have hcst := first_price M c F β P h d t Ξ.C_transfer
    (hP.trans (le_add_of_nonneg_right hl)) ht (fun i => (ht' i).trans hh) hread
  rw [Embeddings.card] at hcst
  let e := (finrank ℚ K : ℝ)
  let y := fixed H V g hk a P h
  let charge := fun i => (t i-d)*(e*(W+l-log P+log 7))
  have hmean := average (fun i => Ξ.C.cost (Plain.assay (F i) P h d))
    (fun i => Ξ.C.cost (F i).base) y charge (Ξ.C.cost (finish M c F P h t))
    (I.mass*b) (d*(e*(W-log P))) (4*n*η*d*(e*W)) 0
    (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) hu (by rw [add_zero]; exact hcst)
  rw [zero_div,add_zero] at hmean
  exact hmean.trans (add_le_add (upper_mean t P W e d D l hl (Nat.cast_nonneg _) ht') le_rfl)

end Batch
end Goldbach.Arithmetic.Terminal
end

/-!
# 实际历史

读数的顶为起点加上实际历史各字母给的平移。
只有最后一次上估才把它们抬到截断水平。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan Batch
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] {I : Sector}
  {b n k l j r : ℕ} {η κ C ℓ H h d w W z ρ L : ℝ}
  (M : Mixer B) (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (m : J → Bool) (c : J → ℕ) (Y : Schedule.Layout M ρ l j (M.notch u q))

def height (x : J → Row B → ℝ) (d : ℝ) (a : J → Row B) := d + total x a

theorem mean_height [Nonempty B] (x : J → Row B → ℝ) (d : ℝ) :
    (𝔼 a, height x d a) = d + center x := by
  simp only [height,expect_add_distrib,Fintype.expect_const,total,expect_sum_comm,at_one,Board.center]

theorem height_limits (hρ : 0 < ρ) (d : ℝ) (a : J → Row B) :
    d ≤ height (board M u q m Y) d a ∧
    height (board M u q m Y) d a ≤ d + Fintype.card J*Y.U := by
  have he (j) : board M u q m Y j (a j) ∈ Set.Icc (0:ℝ) Y.U :=
    Board.in_range Y.t (M.notch u q) Y.U ((Y.bot M.root).trans (M.peak u q Y hρ _))
      (M.notch_nonneg u q) (fun i => sub_nonneg.mp (Y.reduced i))
      (M.peak u q Y hρ) (m j) (a j)
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun j _ => (he j).1),add_le_add le_rfl ?_⟩
  exact (sum_le_sum (s := univ) (fun j _ => (he j).2)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

variable (R : (J → Row B) → Leaf K b) (S : (J → Row B) → ℕ → Stage K b)
  (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (V : J × E → Period.Band Gal(K/ℚ))
  (g : Stretch η) (hk : 0 < κ)
  (T : (J → Row B) → Tree η n I) (a : (J → Row B) → Path n → J × E → ℕ)

def score (Ξ : PriceSystem K) (C ℓ H h d : ℝ) (P : ℕ) [NeZero P] :=
  let F := packets R S β C ℓ H V g hk T a
  premium F Ξ.C (finish M c F P h (height (board M u q m Y) d)) (fixed H V g hk a P h)

set_option maxHeartbeats 970000 in
theorem running (Ξ : PriceSystem K) (P : ℕ) [NeZero P]
    (hb : 0 < b) (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hh : d + Fintype.card J*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (hv : aligned u V)
    (hP : log P ≤ W) (hz : 0 ≤ z)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ i, (c i:ℝ)*2^k ≤ exp z)
    (ha : ∀ y j i, a y j i ≤ 1)
    (he : ∀ y, ∑ j, a y j = initial (copies J q) y)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y)
    (hbox : ∀ y, RangeBound (R y) (S y) β C ℓ) :
    score M u q m c Y R S β V g hk T a Ξ C ℓ H h d P -
        (d + center (board M u q m Y))*(finrank ℚ K*(W-log P)) ≤
      rough M J C ℓ z (Fintype.card J*Y.U) (finrank ℚ K) n k +
        4*n*η*d*(finrank ℚ K*W) := by
  let _ : Nonempty B := ⟨M.root⟩
  have ht := height_limits M u q m Y hρ d
  have hi := midway M u q c R S β V g hk T a Ξ P (height (board M u q m Y) d)
    hb hd (fun i => (ht i).1) (fun i => (ht i).2) hh hH hn hv hP hz hc hs ha he hx hsize hbox
  rw [mean_height,add_assoc,add_comm] at hi
  exact sub_le_iff_le_add.mpr hi

variable [IsGalois ℚ K]

set_option maxHeartbeats 1450000 in
theorem ending (Ξ : PriceSystem K) (P : ℕ) [NeZero P] (U : Band)
    (hb : 0 < b) (hρ : 0 < ρ) (h0 : 0 ≤ w) (hd : w ≤ d) (hr : 6 ≤ r)
    (hD : log (discr K).natAbs + log P + Fintype.card J * z ≤ (2:ℝ)^r * log 2)
    (hU : U.hi ≤ (2:ℝ)^r * U.lo) (hl : 0 < L) (hm : ∀ e, L ≤ (V e).lo)
    (hV : Period.Arch.DisjointTags V) (hv : aligned u V)
    (hu : ∀ i, Set.Ico (V i).lo (V i).hi ⊆ (U : Set ℝ))
    (hcap : log P + (2:ℝ)^n * (2*r * log 2) ≤ W)
    (hW : 0 ≤ W) (hz : 0 ≤ z)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ i, (c i:ℝ)*2^k ≤ exp z)
    (hY : d + Fintype.card J*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (ha : ∀ y j i, a y j i ≤ 1)
    (he : ∀ y, ∑ j, a y j = initial (copies J q) y)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y)
    (hbox : ∀ y, RangeBound (R y) (S y) β C ℓ) :
    score M u q m c Y R S β V g hk T a Ξ C ℓ H h d P ≤
      Board.bill (src u q) (M.dst u q) Y.t (M.notch u q)
        (finrank ℚ K*(W-log P)) d Y.U m w (finrank ℚ K * toll M J C ℓ n k) +
      4*n*η*offset (board M u q m Y) d w*(finrank ℚ K*W) +
      Warm.cooling J E η n r L W z C := by
  let F := packets R S β C ℓ H V g hk T a
  let x := board M u q m Y
  have heq (i) : height x d i ≤ level x d w i := le_max_right _ _
  refine (premium_mono M c F P h (height x d) Ξ.C_transfer heq _).trans ?_
  exact Warm.estimate M u q m c Y R S β V g hk T a Ξ P U hb hρ h0 hd hr hD hU hl hm
    hV hv hu hcap hW hz hc hs hY hH hn ha he hx hsize hbox

end Goldbach.Arithmetic.Terminal
end

/-!
# 截断参数的一次性余项

m 可直接取 120。所有前缀只用同一个满容量作尾部上界。
-/
noncomputable section
namespace Goldbach.Arithmetic.Board
open Real Finset
open scoped Classical BigOperators

def spread (r : ℕ) (U : ℝ) := (1+U)*√(r:ℝ)

def cutoff (r m : ℕ) (U : ℝ) := spread r U * (m*log r)

def reserve (r m : ℕ) (U b P A : ℝ) :=
  cutoff r m U * A + (exp 1*spread r U/(r:ℝ)^m) * max 0 (b+r*P+A)

variable {r m : ℕ} {U b B : ℝ}

theorem spread_pos (hr : 0 < r) (hu : 0 ≤ U) : 0 < spread r U := by
  unfold spread
  positivity

theorem cutoff_nonneg (hr : 0 < r) (hu : 0 ≤ U) : 0 ≤ cutoff r m U :=
  mul_nonneg (spread_pos hr hu).le
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hr)))

theorem spread_le (hr : 0 < r) (hu : 0 ≤ U) : (spread r U)⁻¹ * U ≤ 1 := by
  have hm : 1 ≤ √(r:ℝ) := Real.le_sqrt_of_sq_le (by rw [one_pow];exact_mod_cast hr)
  rw [inv_mul_eq_div,div_le_iff₀ (spread_pos hr hu),one_mul,spread]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) hm)

theorem variance (hr : 0 < r) (hu : 0 ≤ U) :
    r * ((spread r U)⁻¹ * U)^2 ≤ 1 := by
  rw [inv_mul_eq_div,div_pow,← mul_div_assoc,div_le_iff₀
    (sq_pos_of_pos (spread_pos hr hu)),one_mul,spread,mul_pow,
    sq_sqrt (Nat.cast_nonneg _),mul_comm (r:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hu (le_add_of_nonneg_left zero_le_one) _) (Nat.cast_nonneg _)

theorem tail (hr : 0 < r) (hu : 0 ≤ U) :
    exp (r*((spread r U)⁻¹*U)^2 - (spread r U)⁻¹*cutoff r m U)/(spread r U)⁻¹ ≤
      exp 1*spread r U/(r:ℝ)^m := by
  rw [cutoff,inv_mul_cancel_left₀ (spread_pos hr hu).ne',exp_sub,exp_nat_mul (log (r:ℝ)) m,
    exp_log (Nat.cast_pos.mpr hr),div_inv_eq_mul,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (variance hr hu)) (spread_pos hr hu).le) (by positivity)

theorem reserve_le (hr : 0 < r) (hu : 0 ≤ U) (hb : b ≤ B) (m : ℕ) (P A : ℝ) :
    remainder r b U (cutoff r m U) A P (spread r U)⁻¹ ≤ reserve r m U B P A := by
  unfold remainder reserve
  refine add_le_add le_rfl (mul_le_mul (tail hr hu) ?_ (le_max_left ..)
    (div_nonneg (mul_nonneg (exp_pos _).le (spread_pos hr hu).le) (by positivity)))
  exact max_le_max le_rfl (add_le_add (add_le_add hb le_rfl) le_rfl)

end Goldbach.Arithmetic.Board
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Moving NumberField Finset Board Mixer
open Real (log)
open scoped Classical BigOperators

variable {B E D K : Type} [Fintype B] [Fintype E] [Field K] [NumberField K]
  (M : Mixer B) (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
  {ρ : ℝ} {l j : ℕ} (Y : Schedule.Layout M ρ l j (M.notch u q))

def allowance (C ℓ η L W z h e : ℝ) (n k r m p : ℕ) (e₀ e₁ : ℝ) :=
  Board.scale B * ((e₀ + (Board.reserve r m Y.U (e*W) (∑ i, src u q i)
      (payment M C ℓ n k r e) + overall E η L W z C h e n r p)) / r + e₁)

set_option maxHeartbeats 1150000 in
theorem draw {C ℓ η L W z h e : ℝ} (n k m p : ℕ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (he : 0 ≤ e) (hW : 0 ≤ W)
    {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (mix : D → Bool) (b d : ℕ → ℝ)
    (hb : ∀ t < N, b t ≤ e*W)
    (hd : ∀ i < N, cutoff r m Y.U ≤ d i)
    (hh : ∀ i < N, d i + r*Y.U ≤ h)
    (live : List D → Prop) (ok : List D → D → Prop)
    (h0 : live [])
    (next : ∀ s : List D, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (v : List D → Cell) (base : List D → D → Cell) {e₀ e₁ : ℝ}
    (start : table N (fun i t => d i * b t) ≤ table N (v []) + e₀)
    (step : ∀ s : List D, live s → s.length < r → ∀ c, ok s c →
      table N (v s) ≤ table N (base s c) + e₁)
    (finish : ∀ s : List D, live s → s.length = r → ∀ i < N, ∀ t < N,
      let f := fun j => mix (s.get j)
      v s i t ≤ Board.bill (src u q) (M.dst u q) Y.t (M.notch u q)
        (b t) (d i) Y.U f (cutoff r m Y.U) (e*toll M (Fin s.length) C ℓ n k) +
        4*n*η*offset (board M u q f Y) (d i) (cutoff r m Y.U)*(e*W) +
        Warm.cooling (Fin s.length) E η n p L W z C) :
    ∃ s : List D, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall N v base (M.fees u q Y mix b) (Board.scale B) s c ≤
        allowance M u q Y C ℓ η L W z h e n k r m p e₀ e₁ := by
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  let A := payment M C ℓ n k r e
  let w := cutoff r m Y.U
  let θ := (Goldbach.Arithmetic.Board.spread r Y.U)⁻¹
  let err := overall E η L W z C h e n r p
  let cap := Board.reserve r m Y.U (e*W) (∑ i, src u q i) A
  have hl : table N (M.rest u q Y b r w A θ) ≤ cap := by
    refine (Moving.mono N (w := fun _ _ => cap) ?_).trans_eq (Moving.constant N hN cap)
    exact fun _ _ t ht => Board.reserve_le hr hu (hb t ht) m _ _
  have st (s : List D) (hs : live s) (hw : s.length = r) (i : ℕ) (hi : i < N)
      (t : ℕ) (ht : t < N) :
      v s i t ≤ M.fullCharge u q Y mix (b t) (d i) s w A + err :=
    collect M u q Y mix s hw hρ (cutoff_nonneg hr hu) (hd i hi) (hh i hi) hη he hW
      (finish s hs hw i hi t ht)
  obtain ⟨s,hs,ht,ho⟩ := M.select_extra u q Y hρ (inv_pos.mpr (spread_pos hr hu))
    (spread_le hr hu) N hr mix b d w A live ok h0 next v base (fun _ _ => err) start step st
  refine ⟨s,hs,ht,fun c hc => (ho c hc).trans ?_⟩
  rw [Moving.constant N hN err]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl (add_le_add hl le_rfl))
      (Nat.cast_nonneg _)) le_rfl) M.scale_positive.le

end Goldbach.Arithmetic.Terminal
end
end FileGBEnd
