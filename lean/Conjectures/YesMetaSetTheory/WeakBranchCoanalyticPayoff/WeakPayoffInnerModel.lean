import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakTailLimitPayoff
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 直极限良基性收益在相对实数模型中的绝对性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal InnerModel.Relative Descriptive Model.Forcing.Internal
universe u v

section Image

variable {M : Structure.{u}} {N : Structure.{v}}
    (K : M.Models KP) (L : N.Models KP) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)


include inj full

private theorem wlp_entry_image_l {x y F : M.Domain} :
    M.PairMember (kp_pair_l K) x y F ↔ N.PairMember (kp_pair_l L) (e x) (e y) (e F) :=
  image_entry_iff_l e inj full (KP.exists_pair K) L.1 x y F

private theorem wlp_np_image_l {J x y i : M.Domain} :
    Np_d (kp_pair_l K) J x y i ↔ Np_d (kp_pair_l L) (e J) (e x) (e y) (e i) := by
  have edge (a : M.Domain) := wlp_entry_image_l K L e inj full (x := a) (y := i) (F := J)
  constructor
  · rintro ⟨a, pair, row⟩
    exact ⟨e a, image_kpair_l e full pair, (edge a).mp row⟩
  · rintro ⟨a, pair, row⟩
    obtain ⟨b, hb⟩ := (kp_pair_l K).total x y
    have eq : e b = a := kpair_unique_l N L.1 (image_kpair_l e full hb) pair
    rw [← eq] at row
    exact ⟨b, hb, (edge b).mpr row⟩

private theorem wlp_field_image_l {ω J z o p x : M.Domain} :
    Wlp_field_d (kp_pair_l K) ω J z o p x ↔ Wlp_field_d (kp_pair_l L) (e ω) (e J) (e z) (e o) (e p) (e x) := by
  constructor
  · rintro ⟨i, hi, pair, row⟩
    exact ⟨e i, (KP.kp_mem_image_l e inj full).mpr hi, (wlp_np_image_l K L e inj full).mp pair,
      (wlp_entry_image_l K L e inj full).mp row⟩
  · rintro ⟨i, hi, pair, row⟩
    obtain ⟨j, hj, rfl⟩ := (full ω i).mp hi
    exact ⟨j, hj, (wlp_np_image_l K L e inj full).mpr pair, (wlp_entry_image_l K L e inj full).mpr row⟩

private theorem wlp_edge_image_l {ω J o p x y : M.Domain} :
    Wlp_edge_d (kp_pair_l K) ω J o p x y ↔ Wlp_edge_d (kp_pair_l L) (e ω) (e J) (e o) (e p) (e x) (e y) := by
  constructor
  · rintro ⟨i, hi, xy, j, hj, oj, row⟩
    exact ⟨e i, (KP.kp_mem_image_l e inj full).mpr hi, (wlp_np_image_l K L e inj full).mp xy,
      e j, (KP.kp_mem_image_l e inj full).mpr hj, (wlp_np_image_l K L e inj full).mp oj,
      (wlp_entry_image_l K L e inj full).mp row⟩
  · rintro ⟨i, hi, xy, j, hj, oj, row⟩
    obtain ⟨a, ha, rfl⟩ := (full ω i).mp hi
    obtain ⟨b, hb, rfl⟩ := (full ω j).mp hj
    exact ⟨a, ha, (wlp_np_image_l K L e inj full).mpr xy, b, hb,
      (wlp_np_image_l K L e inj full).mpr oj, (wlp_entry_image_l K L e inj full).mpr row⟩

omit inj in
private theorem wlp_forall_image_l {A : M.Domain}
    {P : M.Domain → Prop} {Q : N.Domain → Prop}
    (agreement : ∀ x, P x ↔ Q (e x)) :
    (∀ x, M.mem x A → P x) ↔ (∀ y, N.mem y (e A) → Q y) :=
  (forall_congr' fun x => imp_congr Iff.rfl (agreement x)).trans (full_forall_mem_l e full).symm

private theorem wlp_descent_image_l {ω J z o p f : M.Domain} :
    Wlp_descent_d (kp_pair_l K) ω J z o p f ↔ Wlp_descent_d (kp_pair_l L) (e ω) (e J) (e z) (e o) (e p) (e f) := by
  have entry (x y : M.Domain) := wlp_entry_image_l K L e inj full (x := x) (y := y) (F := f)
  have succ (j i : M.Domain) : M.SuccessorOf j i ↔ N.SuccessorOf (e j) (e i) :=
    image_successor_iff_l K L.1 e inj full
  refine and_congr ?_ ?_
  · apply wlp_forall_image_l e full
    intro i
    apply wlp_forall_image_l e full
    intro x
    exact imp_congr (entry i x) (wlp_field_image_l K L e inj full)
  · apply wlp_forall_image_l e full
    intro i
    apply wlp_forall_image_l e full
    intro j
    apply wlp_forall_image_l e full
    intro x
    apply wlp_forall_image_l e full
    intro y
    exact imp_congr (succ j i) (imp_congr (entry i x)
      (imp_congr (entry j y) (wlp_edge_image_l K L e inj full)))

/-- 同一个实数码在成员满的两个模型中有同一个良基性收益。 -/
theorem wlp_wins_image_l {ω B J z o p : M.Domain} :
    Wlp_wins_d (kp_pair_l K) ω B J z o p ↔ Wlp_wins_d (kp_pair_l L) (e ω) (e B) (e J) (e z) (e o) (e p) :=
  wlp_forall_image_l e full (fun _ => not_congr (wlp_descent_image_l K L e inj full))

private theorem wlp_npair_image_l {ω J : M.Domain} (pairing : Npair_d (kp_pair_l K) ω J) :
    Npair_d (kp_pair_l L) (e ω) (e J) := by
  obtain ⟨P, product, bij⟩ := pairing
  have product' : N.IsCartesianProduct (kp_pair_l L) (e P) (e ω) (e ω) :=
    image_product_l (hEM := K.1) (hPM := KP.exists_pair K) (hEN := L.1) (hPN := KP.exists_pair L)
      e inj full product
  refine ⟨e P, product', KP.kp_injection_image_l K L e inj full bij.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (full ω y).mp hy
  obtain ⟨a, ha, ax⟩ := bij.2 x hx
  exact ⟨e a, (KP.kp_mem_image_l e inj full).mpr ha, (wlp_entry_image_l K L e inj full).mp ax⟩

private theorem wlp_payoff_image_l {ω B J z o U : M.Domain}
    (defines : ∀ p, M.mem p U ↔ M.mem p B ∧ Wlp_wins_d (kp_pair_l K) ω B J z o p) :
    ∀ p, N.mem p (e U) ↔ N.mem p (e B) ∧ Wlp_wins_d (kp_pair_l L) (e ω) (e B) (e J) (e z) (e o) p := by
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := (full U p).mp hp
    obtain ⟨hb, win⟩ := (defines x).mp hx
    exact ⟨(KP.kp_mem_image_l e inj full).mpr hb, (wlp_wins_image_l K L e inj full).mp win⟩
  · rintro ⟨hp, win⟩
    obtain ⟨x, hx, rfl⟩ := (full B p).mp hp
    exact (KP.kp_mem_image_l e inj full).mpr
      ((defines x).mpr ⟨hx, (wlp_wins_image_l K L e inj full).mpr win⟩)

end Image

section LReal

variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem wlp_payoff_in_lreal_l {ω B S : M.Domain} (seed : Lr_seed_d Z ω B S) :
    ∃ J z o U, Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J ∧ M.mem z ω ∧ M.mem o ω ∧ o ≠ z ∧ La_d S U ∧
      ∀ p, M.mem p U ↔ M.mem p B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o p := by
  have hB := seed.1
  have tc := seed.2
  let K := ZF.models_kpi_l Z
  let L := la_model_l S K
  let Z₀ : L.Models ZF := la_model_zf_l S Z tc.1
  let k := ZF.modelsKP Z
  let k₀ := ZF.modelsKP Z₀
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef : ∀ a y, M.mem y (e a) ↔ ∃ b, L.mem b a ∧ e b = y := la_full_l S K tc.1
  have reals : ∀ x, La_d S x → (Fn0_d ω ω x ↔ M.mem x B) := by
    intro x _
    exact ⟨fun h => (hB.2 x).mpr (fn0_function_l k h),
      fun h => fn0_of_function_l k ((hB.2 x).mp h)⟩
  obtain ⟨w, b, ew, eb, space⟩ := la_reals_l S Z hB.1 tc reals
  obtain ⟨j, hj⟩ := npair_exists_l (kp_pair_l k₀) Z₀ space.1
  obtain ⟨z, empty, zw⟩ := space.1.1.1
  obtain ⟨o, next, ow⟩ := space.1.1.2 z zw
  obtain ⟨U, defines⟩ := wlp_payoff_exists_l Z₀ w b j z o
  have copyPair := wlp_npair_image_l k₀ k e ei ef hj
  have copyZero : M.mem (e z) (e w) := (KP.kp_mem_image_l e ei ef).mpr zw
  have copyOne : M.mem (e o) (e w) := (KP.kp_mem_image_l e ei ef).mpr ow
  have copyEmpty (x : M.Domain) : ¬ M.mem x (e z) := by
    intro hx
    obtain ⟨t, ht, _⟩ := (ef z x).mp hx
    exact empty t ht
  have copyNext : M.SuccessorOf (e o) (e z) := (image_successor_iff_l k₀ Z.1 e ei ef).mp next
  have different : e o ≠ e z := fun eq =>
    copyEmpty (e z) (Eq.mp (congrArg (M.mem (e z)) eq) copyNext.predecessor_mem)
  have copyPayoff := wlp_payoff_image_l k₀ k e ei ef defines
  have eqW : e w = ω := ew
  have eqB : e b = B := eb
  rw [eqW] at copyPair copyZero copyOne
  rw [eqW, eqB] at copyPayoff
  exact ⟨e j, e z, e o, e U, copyPair, copyZero, copyOne, different, U.property, copyPayoff⟩

/-- 在由背景全部实数生成的 L(ℝ) 中取一个实际收益集。
    它对每个有可数代表域的直极限给出同一判据，并在背景中逐边读回原定向系统。 -/
theorem lr_di_limit_real_payoff_l {ω B S : M.Domain} (seed : Lr_seed_d Z ω B S) :
    ∃ J z o U, Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J ∧ M.mem z ω ∧ M.mem o ω ∧ o ≠ z ∧ Lr_d Z U ∧
      (∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) ∧
      ∀ {A p T R q C E : M.Domain}, Di_limit_d A p T R q C E → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω →
        ∃ f w, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C ω ∧ M.mem w B ∧
          (∀ i, Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i f) ∧
          (∀ a b c d i j, Rd_entry_d a c q → Rd_entry_d b d q → Rd_entry_d c i f → Rd_entry_d d j f →
            (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p T R a b)) ∧
          (Wf_rel_d C E ↔ M.mem w U) := by
  obtain ⟨J, z, o, U, pair, zw, ow, different, hU, payoff⟩ := wlp_payoff_in_lreal_l Z seed
  refine ⟨J, z, o, U, pair, zw, ow, different, (lr_iff_l Z seed U).mpr hU, payoff, ?_⟩
  intro A p T R q C E diagram count
  exact di_limit_real_payoff_l Z seed.1 pair zw ow different diagram count payoff

end LReal
end YesMetaZFC.SetTheory.LargeCardinal
