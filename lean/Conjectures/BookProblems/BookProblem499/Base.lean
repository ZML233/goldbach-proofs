import Mathlib
/- The countable ordinal lemmas and the interval product argument are adapted
from Conjectures.BookProblems.BookProblem489, Apache-2.0.
Copyright (c) 2026 Deklan Webster, Lucas Wiman and David R. MacIver. -/
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Ordinal
namespace Local499
def O : Type := (ω₁ : Ordinal.{0}).ToType

namespace O

noncomputable instance : LinearOrder O :=
  inferInstanceAs (LinearOrder (ω₁ : Ordinal.{0}).ToType)

instance : WellFoundedLT O :=
  inferInstanceAs (WellFoundedLT (ω₁ : Ordinal.{0}).ToType)

noncomputable def mk : Set.Iio (ω₁ : Ordinal.{0}) ≃o O :=
  Ordinal.ToType.mk

noncomputable def toOrd (x : O) : Ordinal.{0} :=
  (mk.symm x : Ordinal.{0})

theorem toOrd_lt_omega_one (x : O) : toOrd x < ω₁ :=
  (mk.symm x).property

theorem toOrd_mk (o : Set.Iio (ω₁ : Ordinal.{0})) : toOrd (mk o) = o := by
  simp [toOrd]

theorem mk_toOrd (x : O) : mk ⟨toOrd x, toOrd_lt_omega_one x⟩ = x :=
  mk.apply_symm_apply x

theorem toOrd_strictMono : StrictMono toOrd := fun _ _ h ↦ mk.symm.strictMono h

theorem toOrd_lt_toOrd {x y : O} : toOrd x < toOrd y ↔ x < y :=
  toOrd_strictMono.lt_iff_lt

theorem toOrd_le_toOrd {x y : O} : toOrd x ≤ toOrd y ↔ x ≤ y :=
  toOrd_strictMono.le_iff_le

theorem toOrd_injective : Function.Injective toOrd :=
  toOrd_strictMono.injective

noncomputable instance : OrderBot O where
  bot := mk ⟨0, Ordinal.omega_pos 1⟩
  bot_le x := mk.le_symm_apply.1 (show (0 : Ordinal) ≤ toOrd x from zero_le)

noncomputable instance : ConditionallyCompleteLinearOrderBot O :=
  WellFoundedLT.conditionallyCompleteLinearOrderBot O

noncomputable instance : SuccOrder O :=
  SuccOrder.ofLinearWellFoundedLT O

instance instUncountable : Uncountable O := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  change Cardinal.aleph0 < Cardinal.mk (ω₁ : Ordinal.{0}).ToType
  rw [Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

theorem countable_Iio (a : O) : (Iio a).Countable :=
  ((Cardinal.countable_Iio_of_lt_omega_one (toOrd_lt_omega_one a)).preimage
    toOrd_injective).mono fun _ hx ↦ toOrd_lt_toOrd.2 hx

theorem countable_Iic (a : O) : (Iic a).Countable := by
  rw [← insert_Iio]
  exact (countable_Iio a).insert a

theorem bddAbove_of_countable {s : Set O} (hs : s.Countable) : BddAbove s := by
  have := hs.to_subtype
  have ho : ⨆ x : s, toOrd x < ω₁ := Ordinal.iSup_lt_omega_one fun x ↦ toOrd_lt_omega_one x
  exact ⟨mk ⟨_, ho⟩, fun x hx ↦ mk.symm_apply_le.1 <|
    Ordinal.le_iSup (fun x : s ↦ toOrd x) ⟨x, hx⟩⟩

instance instNoMaxOrder : NoMaxOrder O :=
  ⟨fun a ↦ by
    by_contra! h
    exact not_countable_univ ((countable_Iic a).mono fun b _ ↦ h b)⟩

end O
open Cardinal hiding univ
theorem mkO : #O = ℵ₁ := by
  change #(Ordinal.omega (1 : Ordinal.{0})).ToType = ℵ₁
  rw [mk_toType, Ordinal.card_omega]

abbrev L := unitInterval
def tag : O ↪ L := ((Cardinal.le_def _ _).mp
    (show #O ≤ #L by rw [mkO,mk_unitInterval]; exact aleph_one_le_continuum)).some

def rad (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma radpos (n : ℕ) : 0 < rad n := by unfold rad; positivity

lemma radlim : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Sample where
  f : C(L, ℝ)
  s : ℕ → Finset O

def region (p : Sample) (m : ℕ) (A : Set O) : Set ℝ :=
  {r ∈ Icc (0:ℝ) 1 | ∃ x ∈ A, x ∈ p.s m ∧ dist r (p.f (tag x)) < rad m}

def mass (p : Sample) (m : ℕ) (A : Set O) := volume.real (region p m A)

def Null (p : Sample) (A : Set O) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, mass p m A < ε

variable {A B : Set O} {p : Sample}

lemma reg_fin (p : Sample) (m : ℕ) (A : Set O) : volume (region p m A) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show region p m A ⊆ Icc (0:ℝ) 1 from fun _ h => h.1)).trans_lt
    isCompact_Icc.measure_lt_top)

lemma mass_mono (p : Sample) (m : ℕ) (h : A ⊆ B) : mass p m A ≤ mass p m B := by
  apply measureReal_mono _ (reg_fin _ _ _)
  rintro r ⟨hr,x,hx,hh⟩
  exact ⟨hr,x,h hx,hh⟩

lemma mass_union (p : Sample) (m : ℕ) (A B : Set O) :
    mass p m (A ∪ B) ≤ mass p m A + mass p m B := by
  have h : region p m (A ∪ B) = region p m A ∪ region p m B := by
    ext r
    simp only [region, mem_setOf_eq, mem_union]
    grind
  unfold mass
  rw [h]
  exact measureReal_union_le _ _

lemma Null.mono (hb : Null p B) (h : A ⊆ B) : Null p A :=
  fun ε he => (hb ε he).mono fun m hm => (mass_mono p m h).trans_lt hm

lemma Null.union (ha : Null p A) (hb : Null p B) : Null p (A ∪ B) := by
  intro ε he
  filter_upwards [ha _ (half_pos he), hb _ (half_pos he)] with m h k
  exact (mass_union p m A B).trans_lt (by linarith)

lemma null_tag (p : Sample) (h : (closure (tag '' A)).Countable) : Null p A := by
  let S := p.f '' closure (tag '' A)
  have hs : IsCompact S := isClosed_closure.isCompact.image p.f.continuous
  have hz : volume S = 0 := (h.image _).measure_zero _
  have ht := tendsto_measure_cthickening_of_isCompact (μ := volume) hs
  rw [hz] at ht
  have ht' := (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp (ht.comp radlim)
  rw [ENNReal.toReal_zero] at ht'
  intro ε he
  filter_upwards [ht'.eventually (gt_mem_nhds he)] with m hm
  have sub : region p m A ⊆ Metric.cthickening (rad m) S := by
    rintro r ⟨_,x,hx,_,hr⟩
    exact Metric.thickening_subset_cthickening _ _
      (Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ (subset_closure
        (mem_image_of_mem tag hx)),hr⟩)
  exact (measureReal_mono sub (hs.cthickening.measure_lt_top.ne)).trans_lt hm

def CSet := {s : Set O // s.Countable}

lemma choose_sample (D : Set O) : ∃ q : Sample, (∀ m x, x ∈ q.s m → x ∈ D) ∧
    (¬ (closure (tag '' D)).Countable → ¬ Null q D) := by
  classical
  by_cases hc : (closure (tag '' D)).Countable
  · exact ⟨⟨0,fun _ => ∅⟩, by simp, fun h => (h hc).elim⟩
  obtain ⟨e,he,ce,ie⟩ := isClosed_closure.exists_nat_bool_injection_of_not_countable hc
  obtain ⟨g,cg,sg⟩ := exists_nat_bool_continuous_surjective_of_compact L
  obtain ⟨f,hf⟩ := ContinuousMap.exists_extension' (ce.isClosedEmbedding ie)
    (⟨fun a => (g a : ℝ),continuous_subtype_val.comp cg⟩ : C((ℕ → Bool),ℝ))
  have cov (m : ℕ) : Icc (0:ℝ) 1 ⊆ ⋃ x ∈ D, Metric.ball (f (tag x)) (rad m) := by
    intro r hr
    obtain ⟨a,ha⟩ := sg ⟨r,hr⟩
    have hfa : f (e a) = r := (congrFun hf a).trans (congrArg Subtype.val ha)
    obtain ⟨_,hh,x,hx,rfl⟩ := mem_closure_iff.mp (he (mem_range_self a))
      (f ⁻¹' Metric.ball r (rad m)) (Metric.isOpen_ball.preimage f.continuous)
      (by simp [hfa,radpos])
    exact mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball.mpr (by rw [dist_comm]; exact hh)⟩
  choose s hs hfin hu using fun m => isCompact_Icc.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (cov m)
  let q : Sample := ⟨f, fun m => (hfin m).toFinset⟩
  refine ⟨q,fun m x hx => hs m ((hfin m).mem_toFinset.mp hx),fun _ hn => ?_⟩
  obtain ⟨m,hm⟩ := (hn 1 one_pos).exists
  have eq : region q m D = Icc (0:ℝ) 1 := by
    refine Subset.antisymm (fun _ h => h.1) fun r hr => ?_
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hu m hr)
    exact ⟨hr,x,hs m hx,(hfin m).mem_toFinset.mpr hx,h⟩
  simp [mass,eq,Real.volume_real_Icc] at hm


def Small (p : O → Sample) (A : Set O) : Prop :=
  ∀ δ : O, ⊥ < δ → ∃ b < δ, ∀ i < δ, Null (p i) ((A ∩ Iio δ) \ Iic b)

structure Plan where
  p : O → Sample
  level : O → ℕ
  left : O → Set O
  right : O → Set O
  cover : O → Set O

def Rich (g : Plan) : Prop :=
  (∀ A : Set O, ¬ A.Countable → ∃ B ⊆ A, B.Countable ∧ ¬ Small g.p B) ∧
  (∀ A B : Set O, A.Countable → B.Countable → ∀ n : ℕ, ∀ b : O, ∃ x > b,
    g.level x = n+1 ∧ g.left x = A ∧ g.right x = B) ∧
  (∀ A : Set O, A.Countable → ∀ b : O, ∃ x > b, g.cover x = A) ∧
  ¬ {x | g.level x = 0}.Countable

structure Row where
  U : ℕ → Set O
  C : Set O

abbrev Rows := O → Row

def Avoid (r : Rows) (x : O) (S : Set O) : Prop :=
  ∃ k, Disjoint ((r x).U k) S

def RelClosed (r : Rows) (x : O) (A : Set O) : Prop :=
  ∀ y < x, y ∉ A → Avoid r y A

def Guard (r : Rows) (x : O) (C : Set O) : Prop :=
  C ⊆ Iio x ∧ RelClosed r x C ∧ ∀ y ∈ C, ∃ k, (r y).U k ⊆ C

def Controlled (n : ℕ) (U : ℕ → Set O) : Prop :=
  ∃ f : Finset L, f.card ≤ 3^n ∧ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ y ∈ U k, ∃ a ∈ f, dist (tag y) a < ε

def Demand (g : Plan) (x : O) : Prop :=
  g.left x ⊆ Iio x ∧ g.right x ⊆ Iio x ∧ ¬ Small g.p (g.left x) ∧ ¬ Small g.p (g.right x) ∧
    (∀ y ∈ g.left x ∪ g.right x, g.level y + 1 = g.level x)

structure Basic (g : Plan) (r : Rows) (x : O) (U : ℕ → Set O) : Prop where
  self : ∀ k, x ∈ U k
  anti : Antitone U
  lower : ∀ k y, y ∈ U k → y ≠ x → y < x ∧ g.level y < g.level x
  refineU : ∀ k y, y ∈ U k → y ≠ x → ∃ j, (r y).U j ⊆ U k
  finite : ∀ k m, ∃ F : Finset (O × ℕ),
    (∀ q ∈ F, q.1 < x ∧ (r q.1).U q.2 ⊆ U k) ∧
    ∀ y ∈ U k, y ∉ U m → ∃ q ∈ F, y ∈ (r q.1).U q.2
  avoidU : ∀ y < x, ∃ k, Disjoint (U k) ((r y).U 0)
  avoidC : ∀ y < x, ∃ k, Disjoint (U k) (r y).C
  control : Controlled (g.level x) U
  thin : ∀ k, (closure (tag '' U k)).Countable
  hit : Demand g x → ∀ k, (U k ∩ g.left x).Nonempty ∧ (U k ∩ g.right x).Nonempty

def Thin (g : Plan) (A : Set O) := ∀ n : ℕ, Small g.p (A ∩ {y | g.level y = n})

def Target (g : Plan) (r : Rows) (x : O) (A : Set O) : Prop :=
  A ⊆ Iio x ∧ Thin g A ∧ RelClosed r x A

structure Good (g : Plan) (r : Rows) (x : O) (v : Row) : Prop where
  base : Basic g r x v.U
  guard : Guard r x v.C
  small : Thin g v.C
  avoid : ∃ k, Disjoint (v.U k) v.C
  cover : Target g r x (g.cover x) → g.cover x ⊆ v.C

def Past (g : Plan) (r : Rows) (x : O) := ∀ y < x, Good g r y (r y)

structure Fan (g : Plan) (r : Rows) (x : O) (C A : Set O) (s : ℕ → O × ℕ) : Prop where
  mem : ∀ i, (s i).1 ∈ A
  sep : ∀ i, Disjoint ((r (s i).1).U (s i).2) C
  avoidU : ∀ y < x, ∀ᶠ i in atTop, Disjoint ((r (s i).1).U (s i).2) ((r y).U 0)
  avoidC : ∀ y < x, ∀ᶠ i in atTop, Disjoint ((r (s i).1).U (s i).2) (r y).C
  lim : ∃ F : Finset L, 2 * F.card + 1 ≤ 3^(g.level x) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ (r (s i).1).U (s i).2, ∃ a ∈ F, dist (tag y) a < ε

def FanGoal := ∀ (g : Plan) (r : Rows) (x : O), Past g r x → ∀ C : Set O, Guard r x C → Thin g C →
  ∀ A : Set O, A ⊆ Iio x → ¬ Small g.p A → (∀ y ∈ A, g.level y + 1 = g.level x) → ∃ s, Fan g r x C A s

def CutGoal := ∀ (g : Plan) (r : Rows) (x : O), Past g r x →
  ∀ A : Set O, Target g r x A → ∃ C : Set O, Guard r x C ∧ Thin g C ∧ A ⊆ C

def BaseGoal := ∀ (g : Plan) (r : Rows) (x : O), Past g r x → ∀ C : Set O, Guard r x C → Thin g C →
  ∃ U, Basic g r x U ∧ ∃ k, Disjoint (U k) C

def ExistsRows := ∀ g : Plan, ∃ r : Rows, ∀ x : O, Good g r x (r x)

def Op (r : Rows) (A : Set O) := ∀ x ∈ A, ∃ k, (r x).U k ⊆ A

def Want : Prop := ∃ (X : Type) (_ : TopologicalSpace X), (T4Space X ∧ ¬ NormalSpace (X × unitInterval)) ∧ LocallyCompactSpace X

def ShrinkGoal := ∀ (g : Plan) (r : Rows) (x : O), Past g r x →
  ∀ y < x, ∀ J : Finset O, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ∈ J, ∀ m : ℕ,
    mass (g.p i) m ((r y).U k \ {y}) ≤ ε

end Local499
