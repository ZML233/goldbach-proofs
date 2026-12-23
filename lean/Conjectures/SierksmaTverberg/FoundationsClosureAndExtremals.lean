import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.BigOperators.Pi

/-
Counting Tverberg partitions on labeled configurations.

The extremal configuration has one central point and a column of
coincident labels at each vertex. Each column defines a bijection to the
blocks after adjoining the central point. Normalizing one column counts
each family exactly once.

For seven planar points we use the colorful lifting into six dimensions.
A generic ray counts the facets of each selection modulo two. With any
two choices per label each incident facet cancels with its other extension.
Tests on pairs and triples of labels reduce the only possible obstruction
with fewer than four partitions to three disjoint pairs and a remaining
label. Normalizing the weight of that label in the three certificates
and adding them contradicts general position. A separate density argument
and closedness of the counting condition remove general position.
-/

open Finset
open scoped Classical
noncomputable section
namespace Tver

abbrev Pt (d : ℕ) := Fin d → ℝ
abbrev Labels (d r : ℕ) := Fin ((r-1)*(d+1)+1)
abbrev Family (ι : Type) := Finset (Finset ι)

variable {ι V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {r : ℕ}

def meets (P : ι → V) (F : Family ι) : Prop :=
  ∃ y : V, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set ι))

def good (r : ℕ) (P : ι → V) (F : Family ι) : Prop :=
  F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
  (∀ i : ι, ∃! B, B ∈ F ∧ i ∈ B) ∧ meets P F

def countT (r : ℕ) (P : ι → V) := Nat.card {F : Family ι // good r P F}

def minimum (d r : ℕ) :=
  sInf {m : ℕ | ∃ P : Labels d r → Pt d, countT r P = m}

def ordered (P : ι → V) (Q : Fin r → Finset ι) : Prop :=
  (∀ i, (Q i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
  (∀ k, ∃ i, k ∈ Q i) ∧ ∃ z, ∀ i, z ∈ convexHull ℝ (P '' (Q i : Set ι))

lemma affine_meets (e : V ≃ᵃ[ℝ] W) (P : ι → V) (F : Family ι) :
    meets (e ∘ P) F ↔ meets P F := by
  have hi (B : Finset ι) : convexHull ℝ ((e ∘ P) '' (B : Set ι)) =
      e '' (convexHull ℝ (P '' (B : Set ι))) := by
    rw [Set.image_comp]
    exact (e.toAffineMap.image_convexHull _).symm
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨e.symm z, fun B hb => ?_⟩
    obtain ⟨y,hy,rfl⟩ := hi B ▸ hz B hb
    rwa [e.symm_apply_apply]
  · rintro ⟨z,hz⟩
    exact ⟨e z,fun B hb => by rw [hi]; exact Set.mem_image_of_mem _ (hz B hb)⟩

lemma affine_count (e : V ≃ᵃ[ℝ] W) (P : ι → V) (r : ℕ) :
    countT r (e ∘ P) = countT r P := by
  unfold countT good
  simp only [affine_meets]

lemma ordered_inj {P : ι → V} {Q : Fin r → Finset ι} (h : ordered P Q) :
    Function.Injective Q := by
  intro i j hij
  by_contra hn
  obtain ⟨x,hx⟩ := h.1 i
  exact disjoint_left.mp (h.2.1 i j hn) hx (hij ▸ hx)

lemma good_disjoint {P : ι → V} {F : Family ι} (h : good r P F)
    {A B : Finset ι} (ha : A ∈ F) (hb : B ∈ F) (hn : A ≠ B) : Disjoint A B := by
  refine disjoint_left.mpr fun i hi hj => hn ?_
  exact (h.2.2.1 i).unique ⟨ha,hi⟩ ⟨hb,hj⟩

lemma ordered_iff [DecidableEq ι] (P : ι → V) (Q : Fin r → Finset ι) :
    ordered P Q ↔ Function.Injective Q ∧ good r P (univ.image Q) := by
  constructor
  · intro h
    have hq := ordered_inj h
    obtain ⟨hne,hd,hcover,z,hz⟩ := h
    refine ⟨hq,by rw [card_image_of_injective _ hq,card_univ,Fintype.card_fin],
      ?_,?_,z,?_⟩
    · intro B hb; obtain ⟨i,_,rfl⟩ := mem_image.mp hb; exact hne i
    · intro k
      obtain ⟨i,hi⟩ := hcover k
      refine ⟨Q i,⟨mem_image_of_mem _ (mem_univ i),hi⟩,?_⟩
      rintro B ⟨hb,hk⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact congrArg Q (by by_contra hn; exact disjoint_left.mp (hd j i hn) hk hi)
    · intro B hb; obtain ⟨i,_,rfl⟩ := mem_image.mp hb; exact hz i
  · rintro ⟨hin,hg⟩
    have mem (i : Fin r) : Q i ∈ univ.image Q := mem_image_of_mem _ (mem_univ i)
    obtain ⟨z,hz⟩ := hg.2.2.2
    refine ⟨fun i => hg.2.1 _ (mem i),
      fun i j h => good_disjoint hg (mem i) (mem j) (mt (@hin i j) h),?_,z,fun i => hz _ (mem i)⟩
    intro k
    obtain ⟨B,⟨hb,hk⟩,_⟩ := hg.2.2.1 k
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ⟨i,hk⟩

def orders (r : ℕ) (P : ι → V) :=
  Σ F : {F : Family ι // good r P F}, (Fin r ≃ ↥(F.val))

def label (P : ι → V) (w : orders r P) : Fin r → Finset ι :=
  fun i => (w.2 i).val

lemma label_image (P : ι → V) (w : orders r P) : univ.image (label P w) = w.1.val := by
  ext B
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (w.2 i).property
  · intro h
    obtain ⟨i,hi⟩ := w.2.surjective ⟨B,h⟩
    exact mem_image.mpr ⟨i,mem_univ i,congrArg Subtype.val hi⟩

lemma label_inj (P : ι → V) : Function.Injective (label (r := r) P) := by
  rintro ⟨F,e⟩ ⟨G,g⟩ h
  have hf : F = G := Subtype.ext ((label_image P ⟨F,e⟩).symm.trans
    ((congrArg (fun v => univ.image v) h).trans (label_image P ⟨G,g⟩)))
  subst G
  have he : e = g := Equiv.ext fun i => Subtype.ext (congrFun h i)
  rw [he]

lemma label_range (P : ι → V) : Set.range (label (r := r) P) = {Q | ordered P Q} := by
  ext Q
  change Q ∈ Set.range (label P) ↔ ordered P Q
  rw [ordered_iff]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨fun _ _ h => w.2.injective (Subtype.ext h),by rw [label_image]; exact w.1.property⟩
  · rintro ⟨hin,hg⟩
    let F : {F : Family ι // good r P F} := ⟨univ.image Q,hg⟩
    let f : Fin r → ↥(F.val) := fun i => ⟨Q i,mem_image_of_mem _ (mem_univ i)⟩
    have hf : Function.Bijective f := by
      refine ⟨fun _ _ h => hin (congrArg Subtype.val h),?_⟩
      rintro ⟨B,hb⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact ⟨i,rfl⟩
    exact ⟨⟨F,Equiv.ofBijective f hf⟩,rfl⟩

lemma count_ordered [Fintype ι] (r : ℕ) (P : ι → V) :
    Set.ncard {Q : Fin r → Finset ι | ordered P Q} = r.factorial * countT r P := by
  rw [← label_range,Set.ncard_range_of_injective (label_inj P)]
  unfold orders
  rw [Nat.card_sigma]
  have hc (F : {F : Family ι // good r P F}) :
      Nat.card (Fin r ≃ ↥(F.val)) = r.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Finset.equivFinOfCardEq F.property.1).symm,
      Fintype.card_fin]
  simp only [hc,sum_const,card_univ,smul_eq_mul,countT,Nat.card_eq_fintype_card]
  exact mul_comm _ _


end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {ι E : Type} [AddCommGroup E] [Module ℝ E] {d r : ℕ}

/-- A convex combination on a specified label set, keeping repetitions of points. -/
def mix (P : ι → E) (B : Finset ι) (a : ↥B → ℝ) : E :=
  ∑ i : ↥B, a i • P i.val

lemma in_block (P : ι → E) (B : Finset ι) (y : E) :
    y ∈ convexHull ℝ (P '' (B : Set ι)) ↔ ∃ a : stdSimplex ℝ ↥B, mix P B a.val = y := by
  let f : (↥B → ℝ) →ₗ[ℝ] E := {
    toFun := mix P B
    map_add' := by intro a b; simp [mix,add_smul,sum_add_distrib]
    map_smul' := by intro c a; simp [mix,smul_smul,Finset.smul_sum] }
  let u : ↥B → ↥B → ℝ := fun i j => if i = j then 1 else 0
  have he (i : ↥B) : f (u i) = P i.val := by
    change mix P B (u i) = _
    simp [u,mix,ite_smul]
  have him : f '' (Set.range u) = P '' (B : Set ι) := by
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val,i.property,(he i).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨u ⟨i,hi⟩,Set.mem_range_self _,he _⟩
  rw [← him,← f.image_convexHull]
  have hh : convexHull ℝ (Set.range u) = stdSimplex ℝ ↥B :=
    convexHull_basis_eq_stdSimplex ℝ _
  rw [hh]
  exact ⟨fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩, fun ⟨a,e⟩ => ⟨a.val,a.property,e⟩⟩

lemma closed_meet (F : Family ι) : IsClosed {P : ι → Pt d | meets P F} := by
  let K := ∀ b : ↥F, stdSimplex ℝ ↥(b.val)
  let m := fun (b : ↥F) (p : (ι → Pt d) × K) => mix p.1 b.val (p.2 b).val
  have hc (b : ↥F) : Continuous (m b) := by
    unfold m mix
    refine continuous_finsetSum _ fun i _ => ?_
    have c₁ : Continuous (fun p : (ι → Pt d) × K => p.2 b) :=
      (continuous_apply b).comp continuous_snd
    have c₂ : Continuous (fun p : (ι → Pt d) × K => (p.2 b).val) := c₁.subtype_val
    have c₃ : Continuous (fun p : (ι → Pt d) × K => p.1 i.val) :=
      (continuous_apply i.val).comp continuous_fst
    exact ((continuous_apply i).comp c₂).smul c₃
  let U := {p : (ι → Pt d) × K | ∀ b c : ↥F, m b p = m c p}
  have hu : IsClosed U := by
    unfold U
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun c => isClosed_eq (hc b) (hc c)
  have he : {P : ι → Pt d | meets P F} = Prod.fst '' U := by
    ext P
    constructor
    · rintro ⟨y,hy⟩
      have h (b : ↥F) := (in_block P b.val y).mp (hy b.val b.property)
      choose a ha using h
      exact ⟨(P,a),fun b c => (ha b).trans (ha c).symm,rfl⟩
    · rintro ⟨⟨P,a⟩,hp,rfl⟩
      by_cases hF : F.Nonempty
      · obtain ⟨b,hb⟩ := hF
        exact ⟨m ⟨b,hb⟩ (P,a),fun c hc =>
          (in_block P c _).mpr ⟨a ⟨c,hc⟩,hp ⟨c,hc⟩ ⟨b,hb⟩⟩⟩
      · exact ⟨0,fun b hb => (hF ⟨b,hb⟩).elim⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hu

lemma closed_good (r : ℕ) (F : Family ι) :
    IsClosed {P : ι → Pt d | good r P F} := by
  have aux (p : Prop) (s : Set (ι → Pt d)) (h : IsClosed s) :
      IsClosed {P | p ∧ P ∈ s} := by
    by_cases hp : p
    · simpa [hp] using h
    simp [hp]
  exact aux _ _ (aux _ _ (aux _ _ (closed_meet F)))

lemma count_fin [Fintype ι] (P : ι → E) (r : ℕ) :
    countT r P = (univ.filter (good r P)).card := by
  rw [countT,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma lower_iff [Fintype ι] (P : ι → E) (r m : ℕ) :
    m ≤ countT r P ↔ ∃ s : Finset (Family ι), s.card = m ∧ ∀ F ∈ s, good r P F := by
  rw [count_fin]
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq h
    exact ⟨t,he,fun F hf => (mem_filter.mp (ht hf)).2⟩
  · rintro ⟨t,rfl,ht⟩
    exact card_le_card fun F hF => mem_filter.mpr ⟨mem_univ F,ht F hF⟩

lemma closed_count [Fintype ι] (d r m : ℕ) :
    IsClosed {P : ι → Pt d | m ≤ countT r P} := by
  let J := {s : Finset (Family ι) // s.card = m}
  have he : {P : ι → Pt d | m ≤ countT r P} =
      ⋃ s : J, ⋂ F ∈ s.val, {P | good r P F} := by
    ext P
    simp only [Set.mem_ofPred_eq, lower_iff, Set.mem_iUnion,Set.mem_iInter]
    exact ⟨fun ⟨s,h,hs⟩ => ⟨⟨s,h⟩,hs⟩,fun ⟨s,hs⟩ => ⟨s.val,s.property,hs⟩⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun s =>
    isClosed_iInter fun F => isClosed_iInter fun _ => closed_good _ _

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {ι V : Type} [AddCommGroup V] [Module ℝ V] {d r : ℕ}

lemma count_euclid (d r : ℕ) (x : Labels d r → EuclideanSpace ℝ (Fin d)) (_ : 1 ≤ r) :
    Set.ncard {Q : Fin r → Finset (Labels d r) | ordered x Q} =
      r.factorial * countT r (fun k => (WithLp.equiv 2 (Pt d)) (x k)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Pt d)).toAffineEquiv
  change _ = _ * countT r (e ∘ x)
  rw [affine_count,count_ordered]

lemma good_card [Fintype ι] {F : Family ι} {P : ι → V} (h : good r P F) :
    ∑ B ∈ F, B.card = Fintype.card ι := by
  have he : F.biUnion id = univ := by
    ext i
    obtain ⟨B,⟨hb,hi⟩,_⟩ := h.2.2.1 i
    exact ⟨fun _ => mem_univ _, fun _ => mem_biUnion.mpr ⟨B,hb,hi⟩⟩
  have hd : (F : Set (Finset ι)).PairwiseDisjoint id :=
    fun _ ha _ hb hn => good_disjoint h ha hb hn
  simpa only [id_eq] using (card_biUnion hd).symm.trans ((congrArg card he).trans card_univ)

lemma only_one [Fintype ι] (P : ι → V) (F : Family ι) (hg : good r P F)
    (hu : ∀ G, good r P G → G = F) : countT r P = 1 := by
  rw [count_fin,card_eq_one]
  refine ⟨F, ?_⟩
  ext G
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨hu _, fun e => e.symm ▸ hg⟩

lemma min_of_all {n : ℕ} (h : ∀ P : Labels d r → Pt d, countT r P = n) :
    minimum d r = n := by
  have he : {m : ℕ | ∃ P : Labels d r → Pt d, countT r P = m} = {n} := by
    ext m
    exact ⟨fun ⟨P,hp⟩ => hp.symm.trans (h P), fun hm => ⟨0,(h 0).trans (Eq.symm hm)⟩⟩
  rw [minimum,he,csInf_singleton]

lemma no_dimension (r : ℕ) (_ : 1 ≤ r) :
    (∀ P : Labels 0 r → Pt 0, countT r P = 1) ∧ minimum 0 r = 1 := by
  suffices hall : ∀ P : Labels 0 r → Pt 0, countT r P = 1 from ⟨hall,min_of_all hall⟩
  intro P
  have hcard : Fintype.card (Labels 0 r) = r := by
    rw [Fintype.card_fin]; omega
  let F : Family (Labels 0 r) := univ.image fun i => {i}
  refine only_one P F ?_ ?_
  · refine ⟨?_,?_,?_,0,?_⟩
    · unfold F
      rw [card_image_of_injective _ (by intro i j h; simpa using h),card_univ,hcard]
    · intro B h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact singleton_nonempty _
    · intro i
      refine ⟨{i},⟨mem_image_of_mem _ (mem_univ _),mem_singleton_self _⟩,?_⟩
      rintro B ⟨hb,hi⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      rw [mem_singleton.mp hi]
    · intro B hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact subset_convexHull ℝ _ ⟨i,mem_singleton_self _,Subsingleton.elim _ _⟩
  · intro G hg
    have hc : ∀ B ∈ G, 1 = B.card := by
      apply (sum_eq_sum_iff_of_le (fun B hb => card_pos.mpr (hg.2.1 B hb))).mp
      rw [good_card hg,hcard,sum_const,smul_eq_mul,mul_one,hg.1]
    apply eq_of_subset_of_card_le
    · intro B hb
      obtain ⟨i,rfl⟩ := card_eq_one.mp (hc B hb).symm
      exact mem_image_of_mem _ (mem_univ i)
    · unfold F
      rw [hg.1]
      exact card_image_le.trans (card_univ.trans hcard).le

lemma single_block (d : ℕ) :
    (∀ P : Labels d 1 → Pt d, countT 1 P = 1) ∧ minimum d 1 = 1 := by
  suffices hall : ∀ P : Labels d 1 → Pt d, countT 1 P = 1 from ⟨hall,min_of_all hall⟩
  intro P
  let i : Labels d 1 := ⟨0,by omega⟩
  refine only_one P {univ} ?_ ?_
  · refine ⟨card_singleton _,?_,?_,P i,?_⟩
    · intro B h; rw [mem_singleton.mp h]; exact ⟨i,mem_univ i⟩
    · exact fun k => ⟨univ,⟨mem_singleton_self _,mem_univ _⟩,fun _ h => mem_singleton.mp h.1⟩
    · intro B h
      rw [mem_singleton.mp h]
      exact subset_convexHull ℝ _ ⟨i,mem_univ _,rfl⟩
  · intro G hg
    obtain ⟨B,rfl⟩ := card_eq_one.mp hg.1
    have he : B = univ := by
      apply eq_univ_of_forall
      intro k
      obtain ⟨A,⟨ha,hk⟩,_⟩ := hg.2.2.1 k
      rwa [← mem_singleton.mp ha]
    rw [he]

lemma two_blocks (d : ℕ) (P : Labels d 2 → Pt d) (_ : 1 ≤ d) : 1 ≤ countT 2 P := by
  have hd : ¬ AffineIndependent ℝ P := by
    intro h
    have hh := h.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range P))) 1)
    simp [Labels,Pt] at hh
  obtain ⟨I,y,hy,hz⟩ := Convex.radon_partition hd
  let A := I.toFinset
  let B := (Iᶜ).toFinset
  have ha : A.Nonempty := by
    rw [← coe_nonempty,show (A : Set _) = I from Set.coe_toFinset _]
    exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨y,hy⟩)
  have hb : B.Nonempty := by
    rw [← coe_nonempty,show (B : Set _) = Iᶜ from Set.coe_toFinset _]
    exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨y,hz⟩)
  have hn : A ≠ B := by
    obtain ⟨i,hi⟩ := ha
    intro e
    have hj : i ∈ B := e ▸ hi
    simp [A,B] at hi hj
    exact hj hi
  rw [count_fin]
  apply card_pos.mpr
  refine ⟨{A,B},mem_filter.mpr ⟨mem_univ _,?_,?_,?_,y,?_⟩⟩
  · simp [hn]
  · intro C hc
    rcases mem_insert.mp hc with e|h
    · exact e.symm ▸ ha
    exact (mem_singleton.mp h).symm ▸ hb
  · intro i
    by_cases hi : i ∈ I
    · refine ⟨A,by simp [A,hi],?_⟩
      intro C hc
      rcases mem_insert.mp hc.1 with e|h
      · exact e
      have := hc.2
      rw [mem_singleton.mp h] at this
      simp [B,hi] at this
    · refine ⟨B,by simp [B,hi],?_⟩
      intro C hc
      rcases mem_insert.mp hc.1 with e|h
      · have := hc.2
        rw [e] at this
        simp [A,hi] at this
      exact mem_singleton.mp h
  · intro C hc
    rcases mem_insert.mp hc with e|h
    · rw [e]; simpa only [A,Set.coe_toFinset] using hy
    rw [mem_singleton.mp h]; simpa only [B,Set.coe_toFinset] using hz

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


abbrev Box (d k : ℕ) := Option (Option (Fin d) × Fin k)
abbrev Shuffles (d k : ℕ) := Fin d → Equiv.Perm (Fin k)

variable {ι E : Type} [AddCommGroup E] [Module ℝ E] {d k : ℕ}

lemma box_card (d k : ℕ) : Fintype.card (Box d k) = k * (d+1) + 1 := by
  simp [Box,mul_comm]

def boxEquiv (d k : ℕ) : Box d k ≃ Labels d (k+1) :=
  Fintype.equivOfCardEq (by simp [Box,Labels,mul_comm])

def slot (e : Box d k ≃ ι) (a : Option (Fin d)) : Option (Fin k) → ι
  | none => e none
  | some i => e (some (a,i))

def perm (σ : Shuffles d k) : Option (Fin d) → Equiv.Perm (Fin k)
  | none => Equiv.refl _
  | some j => σ j

def row (e : Box d k ≃ ι) (σ : Shuffles d k) (i : Option (Fin k)) : Finset ι :=
  univ.image (fun a => slot e a (Equiv.optionCongr (perm σ a) i))

def grid (e : Box d k ≃ ι) (σ : Shuffles d k) : Family ι :=
  univ.image (row e σ)

lemma slot_cover (e : Box d k ≃ ι) (x : ι) : ∃ a i, slot e a i = x := by
  obtain ⟨_|⟨a,i⟩,rfl⟩ := e.surjective x
  · exact ⟨none,none,rfl⟩
  · exact ⟨a,some i,rfl⟩

lemma in_row (e : Box d k ≃ ι) (σ : Shuffles d k) (a : Option (Fin d))
    (i j : Option (Fin k)) :
    slot e a i ∈ row e σ j ↔ Equiv.optionCongr (perm σ a) j = i := by
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := mem_image.mp h
    cases i <;> cases j <;> simp [slot] at hb ⊢
    obtain ⟨rfl,hh⟩ := hb
    exact hh
  · intro h
    exact mem_image.mpr ⟨a,mem_univ _,congrArg (slot e a) h⟩

lemma base_row (e : Box d k ≃ ι) (σ : Shuffles d k) (i j : Option (Fin k)) :
    slot e none i ∈ row e σ j ↔ j = i := by
  rw [in_row]
  cases j <;> rfl

lemma row_inj (e : Box d k ≃ ι) (σ : Shuffles d k) : Function.Injective (row e σ) := by
  intro i j hij
  exact (base_row e σ j i).mp (by rw [hij,base_row])

lemma grid_inj (e : Box d k ≃ ι) : Function.Injective (grid e) := by
  intro σ τ h
  have hr (i : Option (Fin k)) : row e σ i = row e τ i := by
    have hm : row e σ i ∈ grid e τ := h ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    have he : j = i := (base_row e τ i j).mp (by rw [hj,base_row])
    exact he ▸ hj.symm
  funext a
  apply Equiv.ext
  intro i
  have hm : slot e (some a) (some (τ a i)) ∈ row e σ (some i) := by
    rw [hr,in_row]; rfl
  exact Option.some.inj ((in_row _ _ _ _ _).mp hm)

lemma row_member (e : Box d k ≃ ι) (σ : Shuffles d k) (a : Option (Fin d)) (i : Fin k) :
    e (some (a,perm σ a i)) ∈ row e σ (some i) :=
  (in_row e σ a (some _) _).mpr rfl

lemma grid_good (e : Box d k ≃ ι) (P : ι → E) (σ : Shuffles d k)
    (h : ∀ i, P (e none) ∈ convexHull ℝ (P '' (row e σ (some i) : Set ι))) :
    good (k+1) P (grid e σ) := by
  refine ⟨?_,?_,?_,P (e none),?_⟩
  · unfold grid
    rw [card_image_of_injective _ (row_inj e σ),card_univ,Fintype.card_option,Fintype.card_fin]
  · intro B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ⟨_,(base_row e σ i i).mpr rfl⟩
  · intro x
    obtain ⟨a,i,rfl⟩ := slot_cover e x
    let j := (Equiv.optionCongr (perm σ a)).symm i
    refine ⟨row e σ j,⟨mem_image_of_mem _ (mem_univ j),(in_row _ _ _ _ _).mpr
      (Equiv.apply_symm_apply _ _)⟩,?_⟩
    rintro B ⟨hb,hx⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    exact congrArg (row e σ) ((Equiv.optionCongr (perm σ a)).eq_symm_apply.mpr
      ((in_row _ _ _ _ _).mp hx))
  · intro B hb
    obtain ⟨_|i,_,rfl⟩ := mem_image.mp hb
    · exact subset_convexHull ℝ _ ⟨_,(base_row e σ none none).mpr rfl,rfl⟩
    exact h i

lemma shuffle_card (d k : ℕ) : Fintype.card (Shuffles d k) = k.factorial ^ d := by
  simp [Shuffles,Fintype.card_fun,Fintype.card_perm]

lemma grid_lower [Fintype ι] (e : Box d k ≃ ι) (P : ι → E)
    (h : ∀ σ i, P (e none) ∈ convexHull ℝ (P '' (row e σ (some i) : Set ι))) :
    k.factorial ^ d ≤ countT (k+1) P := by
  rw [countT,Nat.card_eq_fintype_card,← shuffle_card]
  exact Fintype.card_le_of_injective
    (fun σ => (⟨grid e σ,grid_good e P σ (h σ)⟩ : {F // good (k+1) P F}))
    (fun _ _ h => grid_inj e (congrArg Subtype.val h))

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {ι E : Type} [AddCommGroup E] [Module ℝ E] {d k r : ℕ}
  {P : ι → E} {F : Family ι}

/-- The block containing one label. -/
def own (h : good r P F) (x : ι) : ↥F :=
  ⟨(h.2.2.1 x).choose,(h.2.2.1 x).choose_spec.1.1⟩

lemma own_iff (h : good r P F) (x : ι) (b : ↥F) :
    own h x = b ↔ x ∈ b.val := by
  have hm : x ∈ (own h x).val := (h.2.2.1 x).choose_spec.1.2
  exact ⟨fun e => e ▸ hm, fun hx => Subtype.ext
    ((h.2.2.1 x).unique ⟨(own h x).property,hm⟩ ⟨b.property,hx⟩)⟩

def hits (e : Box d k ≃ ι) (F : Family ι) (a : Option (Fin d)) :=
  ∀ B ∈ F, ∃ i, slot e a i ∈ B

lemma column_bij (e : Box d k ≃ ι) (h : good (k+1) P F) (a : Option (Fin d))
    (ha : hits e F a) : Function.Bijective (own h ∘ slot e a) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_option,Fintype.card_fin,Fintype.card_coe,h.1]⟩
  intro b
  obtain ⟨i,hi⟩ := ha _ b.property
  exact ⟨i,(own_iff _ _ _).mpr hi⟩

lemma grid_recover (e : Box d k ≃ ι) (h : good (k+1) P F) (hall : ∀ a, hits e F a) :
    ∃ σ, grid e σ = F := by
  let f (a : Option (Fin d)) := Equiv.ofBijective _ (column_bij e h a (hall a))
  let q (a : Option (Fin d)) := (f none).trans (f a).symm
  have hq (a : Option (Fin d)) (i : Option (Fin k)) : f a (q a i) = f none i :=
    Equiv.apply_symm_apply _ _
  have hz (a : Option (Fin d)) : q a none = none :=
    (f a).injective (hq a none)
  let σ : Shuffles d k := fun j => (q (some j)).removeNone
  have hp (a : Option (Fin d)) (i : Option (Fin k)) :
      f a (Equiv.optionCongr (perm σ a) i) = f none i := by
    cases i with
    | none => rfl
    | some i =>
      cases a with
      | none => rfl
      | some j =>
        let u := q (some j)
        have hu : ∃ x, u (some i) = some x := by
          cases h₁ : u (some i) with
          | some x => exact ⟨x,rfl⟩
          | none => exact False.elim (Option.some_ne_none i (u.injective (h₁.trans (hz _).symm)))
        change f (some j) (some (u.removeNone i)) = _
        rw [Equiv.removeNone_some u hu]
        exact hq _ _
  have hr (i : Option (Fin k)) : row e σ i = (f none i).val := by
    ext x
    obtain ⟨a,j,rfl⟩ := slot_cover e x
    rw [in_row,← own_iff h _ (f none i)]
    change _ ↔ f a j = f none i
    exact ⟨fun hh => hh ▸ hp a i, fun hh => (f a).injective ((hp a i).trans hh.symm)⟩
  refine ⟨σ,?_⟩
  ext B
  constructor
  · intro hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    rw [hr]; exact (f none i).property
  · intro hb
    obtain ⟨i,hi⟩ := (f none).surjective ⟨B,hb⟩
    exact mem_image.mpr ⟨i,mem_univ _,(hr i).trans (congrArg Subtype.val hi)⟩

lemma grid_exact [Fintype ι] (e : Box d k ≃ ι) (P : ι → E)
    (h : ∀ σ i, P (e none) ∈ convexHull ℝ (P '' (row e σ (some i) : Set ι)))
    (cover : ∀ F, good (k+1) P F → ∀ a, hits e F a) :
    countT (k+1) P = k.factorial ^ d := by
  let g (σ) : {F // good (k+1) P F} := ⟨grid e σ,grid_good e P σ (h σ)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => grid_inj e (congrArg Subtype.val h),?_⟩
    rintro ⟨F,hf⟩
    obtain ⟨σ,hσ⟩ := grid_recover e hf (cover F hf)
    exact ⟨σ,Subtype.ext hσ⟩
  rw [countT,Nat.card_eq_fintype_card,← Fintype.card_of_bijective hg,shuffle_card]

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {d k : ℕ} {ι : Type}

def vertex : Option (Fin d) → Pt d
  | none => fun _ => -1
  | some a => fun j => if j = a then 1 else 0

def pos (e : Box d k ≃ ι) (x : ι) : Pt d :=
  match e.symm x with
  | none => 0
  | some (a,_) => vertex a

lemma pos_zero (e : Box d k ≃ ι) : pos e (e none) = 0 := by simp [pos]

lemma pos_cell (e : Box d k ≃ ι) (a : Option (Fin d)) (i : Fin k) :
    pos e (e (some (a,i))) = vertex a := by simp [pos]

lemma simplex_grid (e : Box d k ≃ ι) (σ : Shuffles d k) (i : Fin k) :
    pos e (e none) ∈ convexHull ℝ (pos e '' (row e σ (some i) : Set ι)) := by
  have hv (a : Option (Fin d)) : vertex a ∈ convexHull ℝ (pos e '' (row e σ (some i) : Set ι)) :=
    subset_convexHull ℝ _ ⟨_,row_member e σ a i,pos_cell e a _⟩
  let w := fun _ : Option (Fin d) => (d+1 : ℝ)⁻¹
  have hw : ∑ a, w a = 1 := by
    have hd : (d:ℝ)+1 ≠ 0 := by positivity
    simp [w,hd]
  have ht : ∑ a : Option (Fin d), vertex a = 0 := by
    funext j
    simp [Fintype.sum_option,Finset.sum_apply,vertex]
  have h := (convex_convexHull ℝ _).sum_mem
    (fun a _ => show 0 ≤ w a by unfold w; positivity) hw (fun a _ => hv a)
  unfold w at h
  rwa [← Finset.smul_sum,ht,smul_zero,← pos_zero e] at h

def coord : Option (Fin d) → Pt d → ℝ
  | none => fun _ => 0
  | some j => fun y => y j

/-- Barycentric coordinates, scaled to be one at the center. -/
def mass (a : Option (Fin d)) (y : Pt d) : ℝ := 1 - ∑ j, y j + (d+1:ℝ) * coord a y

lemma mass_vertex (a b : Option (Fin d)) :
    mass a (vertex b) = if a = b then (d+1:ℝ) else 0 := by
  cases a <;> cases b <;> simp [mass,vertex,coord] <;> (try split_ifs) <;> ring

lemma mass_zero (a : Option (Fin d)) : mass a 0 = 1 := by
  cases a <;> simp [mass,coord]

lemma exists_mass_pos (y : Pt d) : ∃ a, 0 < mass a y := by
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset (Option (Fin d)))
    (fun a => coord a y) ⟨none,mem_univ _⟩
  have h₁ : 0 ≤ coord a y := ha none (mem_univ _)
  have h₂ : ∑ j, y j ≤ (d : ℝ) * coord a y := by
    simpa using (sum_le_sum (s := univ) (f := y) (g := fun _ => coord a y)
      fun j _ => ha (some j) (mem_univ _))
  exact ⟨a,by unfold mass; linarith⟩

lemma mass_affine (a : Option (Fin d)) (x y : Pt d) (u v : ℝ) (h : u + v = 1) :
    mass a (u • x + v • y) = u * mass a x + v * mass a y := by
  have he : coord a (u • x + v • y) = u * coord a x + v * coord a y := by
    cases a <;> simp [coord]
  simp only [mass,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum]
  linarith

lemma convex_mass_nonpos (a : Option (Fin d)) : Convex ℝ {x | mass a x ≤ 0} := by
  intro x hx y hy u v hu hv h
  change mass a _ ≤ 0
  rw [mass_affine _ _ _ _ _ h]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hy)

lemma convex_mass_le (a b : Option (Fin d)) : Convex ℝ {x | mass a x ≤ mass b x} := by
  intro x hx y hy u v hu hv h
  change mass a _ ≤ mass b _
  rw [mass_affine _ _ _ _ _ h,mass_affine _ _ _ _ _ h]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)

lemma positive_hits (e : Box d k ≃ ι) {F : Family ι} {y : Pt d}
    (hy : ∀ B ∈ F, y ∈ convexHull ℝ (pos e '' (B : Set ι)))
    (a : Option (Fin d)) (ha : 0 < mass a y) : hits e F a := by
  intro B hb
  by_contra hn
  apply ha.not_ge
  refine convexHull_min ?_ (convex_mass_nonpos a) (hy B hb)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,_|i,rfl⟩ := slot_cover e x
  · exact False.elim (hn ⟨none,hx⟩)
  have hne : a ≠ b := fun h => hn ⟨some i,h.symm ▸ hx⟩
  change mass a (pos e (e (some (b,i)))) ≤ 0
  rw [pos_cell,mass_vertex,if_neg hne]

lemma all_hits (e : Box d k ≃ ι) (F : Family ι) (h : good (k+1) (pos e) F) :
    ∀ a, hits e F a := by
  obtain ⟨y,hy⟩ := h.2.2.2
  obtain ⟨a,ha⟩ := exists_mass_pos y
  have hi := (column_bij e h a (positive_hits e hy a ha)).1
  let B := own h (e none)
  intro b
  apply positive_hits e hy
  apply lt_of_lt_of_le ha
  refine convexHull_min ?_ (convex_mass_le a b) (hy _ B.property)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,_|i,rfl⟩ := slot_cover e x
  · change mass a (pos e (e none)) ≤ mass b (pos e (e none))
    rw [pos_zero,mass_zero,mass_zero]
  · have hn : a ≠ c := by
      rintro rfl
      exact Option.some_ne_none i (hi (a₁ := some i) (a₂ := none)
        ((own_iff h _ B).mpr hx))
    change mass a (pos e (e (some (c,i)))) ≤ mass b (pos e (e (some (c,i))))
    rw [pos_cell,mass_vertex,if_neg hn,mass_vertex]
    split_ifs <;> positivity

lemma extremal (d r : ℕ) (_ : 1 ≤ d) (hr : 2 ≤ r) :
    (∃ P : Labels d r → Pt d, countT r P = (r-1).factorial ^ d) ∧
      minimum d r ≤ (r-1).factorial ^ d := by
  suffices h : ∃ P : Labels d r → Pt d, countT r P = (r-1).factorial ^ d from
    ⟨h,Nat.sInf_le (s := {m | ∃ P : Labels d r → Pt d, countT r P = m}) h⟩
  cases r with
  | zero => omega
  | succ k =>
    let e := boxEquiv d k
    exact ⟨pos e,grid_exact e (pos e) (simplex_grid e) (all_hits e)⟩

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {k : ℕ}

def place : Box 1 k → Labels 1 (k+1)
  | none => ⟨k,by simp [Labels]; omega⟩
  | some (none,i) => ⟨i,by simp [Labels]; omega⟩
  | some (some _,i) => ⟨k+1+i.val,by simp [Labels]; omega⟩

lemma place_bijective (k : ℕ) : Function.Bijective (place (k := k)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [box_card,Fintype.card_fin]; simp⟩
  rintro (_|⟨_|a,i⟩) (_|⟨_|b,j⟩) h <;> simp [place,Fin.ext_iff] at h ⊢ <;> omega

lemma between (u v z : Pt 1) (hu : u 0 ≤ z 0) (hv : z 0 ≤ v 0) :
    z ∈ segment ℝ u v := by
  have hz : z 0 ∈ segment ℝ (u 0) (v 0) := by
    rw [segment_eq_Icc (hu.trans hv)]
    exact ⟨hu,hv⟩
  obtain ⟨a,b,ha,hb,hab,h⟩ := hz
  refine ⟨a,b,ha,hb,hab,?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact h

lemma line_aux (P : Labels 1 (k+1) → Pt 1) : k.factorial ≤ countT (k+1) P := by
  let f := fun i => P i 0
  let e := (Equiv.ofBijective _ (place_bijective k)).trans (Tuple.sort f)
  rw [← pow_one k.factorial]
  apply grid_lower e P
  intro σ i
  let j := perm σ (some 0) i
  apply segment_subset_convexHull (𝕜 := ℝ)
    (Set.mem_image_of_mem P (show e (some (none,i)) ∈ row e σ (some i) from
      row_member e σ none i))
    (Set.mem_image_of_mem P (show e (some (some 0,j)) ∈ row e σ (some i) from
      row_member e σ (some 0) i))
  apply between
  · exact Tuple.monotone_sort f (show place (some (none,i)) ≤ place none from i.isLt.le)
  · exact Tuple.monotone_sort f (show place none ≤ place (some (some 0,j)) from
      show k ≤ k+1+j.val by omega)

lemma on_line (r : ℕ) (P : Labels 1 r → Pt 1) (hr : 2 ≤ r) :
    (r - 1).factorial ≤ countT r P := by
  cases r with
  | zero => omega
  | succ k => exact line_aux P

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


abbrev X := Fin 7
abbrev C := Fin 3
abbrev Coeff := X → ℝ
abbrev Painting := X → C

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def lin {ι : Type} [Fintype ι] (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun w := ∑ i, w i • v i
  map_add' := by intro a b; simp [add_smul,sum_add_distrib]
  map_smul' := by intro a b; simp [smul_smul,Finset.smul_sum]

lemma lin_apply {ι : Type} [Fintype ι] (v : ι → E) (w : ι → ℝ) :
    lin v w = ∑ i, w i • v i := rfl

def success (g : Coeff →ₗ[ℝ] E) := ∃ w, 0 ≤ w ∧ w ≠ 0 ∧ g w = 0

def full (g : Coeff →ₗ[ℝ] E) :=
  ∀ w, 0 ≤ w → w ≠ 0 → g w = 0 → ∀ i, 0 < w i

lemma direction {α : Type} (u : α → ℝ) (hu : u ≠ 0) :
    ∃ a : ℝ, ∃ i, (a • u) i < 0 := by
  by_contra! h
  apply hu
  funext i
  have h₀ := h 1 i
  have h₁ := h (-1) i
  simp only [one_smul,Pi.smul_apply,neg_smul,Pi.neg_apply,smul_eq_mul,one_mul] at h₀ h₁
  change u i = 0
  exact le_antisymm (by linarith) h₀

/-- Move along a line inside the orthant up to its first newly tight coordinate. -/
lemma pivot {α : Type} [Fintype α] (w u : α → ℝ) (hw : 0 ≤ w)
    (hs : ∀ i, u i < 0 → 0 < w i) (hn : ∃ i, u i < 0) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ w + t • u ∧ ∃ j, u j < 0 ∧ (w + t • u) j = 0 := by
  let S := univ.filter (fun i => u i < 0)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun i => w i / (-u i))
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hj' := (mem_filter.mp hj).2
  let t := w j / (-u j)
  have ht : 0 < t := div_pos (hs j hj') (neg_pos.mpr hj')
  refine ⟨t,ht,?_,j,hj',?_⟩
  · intro l
    change 0 ≤ w l + t * u l
    rcases lt_or_ge (u l) 0 with hl|hl
    · have : t * (-u l) ≤ w l :=
        (le_div_iff₀ (neg_pos.mpr hl)).mp (hmin l (mem_filter.mpr ⟨mem_univ _,hl⟩))
      linarith
    exact add_nonneg (hw l) (mul_nonneg ht.le hl)
  · change w j + t * u j = 0
    have : t * (-u j) = w j := div_mul_cancel₀ _ (neg_ne_zero.mpr hj'.ne)
    linarith

lemma ker_witness [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 6) (g : Coeff →ₗ[ℝ] E) :
    ∃ w, g w = 0 ∧ w ≠ 0 := by
  have h : Module.finrank ℝ E < Module.finrank ℝ Coeff := by
    rw [hd,Module.finrank_pi,Fintype.card_fin]; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt h)

lemma full_injective {g : Coeff →ₗ[ℝ] E} (hf : full g) (hs : success g)
    {u : Coeff} (hu : g u = 0) (i : X) (hi : u i = 0) : u = 0 := by
  obtain ⟨w,hw,hn,hg⟩ := hs
  have hp := hf w hw hn hg
  by_contra h
  obtain ⟨a,j,hj⟩ := direction u h
  obtain ⟨t,_,ht,l,_,hl⟩ := pivot w (a • u) hw (fun k _ => hp k) ⟨j,hj⟩
  have ht' : w + t • a • u ≠ 0 := by
    intro he
    have := congrFun he i
    simp [hi] at this
    exact (hp i).ne' this
  exact (hf _ ht ht' (by simp [hu,hg]) l).ne' hl

lemma lin_restrict {ι : Type} [Fintype ι] (v : ι → E) (B : Finset ι) (a : ↥B → ℝ) :
    lin v (fun i => if h : i ∈ B then a ⟨i,h⟩ else 0) = lin (fun i : ↥B => v i.val) a := by
  rw [lin_apply,lin_apply]
  let w : ι → ℝ := fun i => if h : i ∈ B then a ⟨i,h⟩ else 0
  calc
    _ = ∑ i ∈ B, w i • v i := by
      apply (sum_subset (subset_univ B) _).symm
      intro i _ hi
      simp [w,hi]
    _ = _ := by
      rw [← Finset.sum_attach]
      exact sum_congr (show B.attach = univ from Finset.attach_eq_univ) (by
        intro i _
        simp only [w,dif_pos i.property])

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {E : Type} [AddCommGroup E] [Module ℝ E] {g : Coeff →ₗ[ℝ] E} {z : E}

def regular (g : Coeff →ₗ[ℝ] E) (z : E) :=
  ∀ w, g w = z → ∀ i, w i = 0 → ∀ j, w j = 0 → j = i

def hit (g : Coeff →ₗ[ℝ] E) (z : E) (i : X) :=
  ∃ w, 0 ≤ w ∧ g w = z ∧ w i = 0

lemma line_rigid (hz : regular g z) {i : X} (hi : hit g z i)
    {u : Coeff} (hu : g u = 0) (h : u i = 0) : u = 0 := by
  obtain ⟨w,hw,he,hw₀⟩ := hi
  by_contra hn
  obtain ⟨a,k,hk⟩ := direction u hn
  have ha : (a • u) i = 0 := by simp [h]
  have pos (l) (hl : (a • u) l < 0) : 0 < w l := by
    apply (show 0 ≤ w l from hw l).lt_of_ne
    intro hh
    rw [hz w he i hw₀ l hh.symm,ha] at hl
    exact lt_irrefl _ hl
  obtain ⟨t,_,_,l,hl,hl'⟩ := pivot w (a • u) hw pos ⟨k,hk⟩
  have eq := hz _ (show g (w + t • a • u) = z by simp [hu,he]) i
    (by simp [ha,hw₀,h]) l hl'
  rw [eq,ha] at hl
  exact lt_irrefl _ hl

lemma line_param (hz : regular g z) {i : X} (hi : hit g z i)
    {u : Coeff} (hu : g u = 0) (hu₁ : u i = 1) {w v : Coeff}
    (he : g v = g w) (hw₀ : w i = 0) : v = w + v i • u := by
  apply sub_eq_zero.mp
  apply line_rigid hz hi
  · simp [he,hu]
  · simp [hu₁,hw₀]

lemma one_hit (hz : regular g z) (hf : full g) (hs : success g)
    {i : X} (hi : hit g z i) {j : X} (hj : hit g z j) : j = i := by
  obtain ⟨w,hw,he,hw₀⟩ := hi
  obtain ⟨v,hv,hv',hv₀⟩ := hj
  obtain ⟨u,hu,hn,hg⟩ := hs
  have hp := hf u hu hn hg
  let b := (u i)⁻¹ • u
  have h₁ : b i = 1 := by simp [b,(hp i).ne']
  have h₀ : g b = 0 := by simp [b,hg]
  have hparam := line_param hz ⟨w,hw,he,hw₀⟩ h₀ h₁ (hv'.trans he.symm) hw₀
  have h₂ : 0 ≤ v i * b j := mul_nonneg (hv i) (mul_nonneg (inv_nonneg.mpr (hu i)) (hu j))
  have hh : w j + v i * b j = 0 := (congrFun hparam.symm j).trans hv₀
  exact hz _ he i hw₀ j (le_antisymm (by linarith) (hw j))

lemma corner_unique (hz : regular g z) {i : X} (hi : hit g z i)
    {u : Coeff} (hu : g u = 0) (hu₁ : u i = 1)
    {w : Coeff} (hw : 0 ≤ w) (he : g w = z) (hw₀ : w i = 0) {v b : Coeff} {j : X}
    (hv : 0 ≤ v) (hv' : g v = z) (hv₀ : v j = 0) (hj : j ≠ i)
    (hb : 0 ≤ b) (hb' : g b = z) (hle : v i ≤ b i) : b j = 0 := by
  have pv := line_param hz hi hu hu₁ (hv'.trans he.symm) hw₀
  have pb := line_param hz hi hu hu₁ (hb'.trans he.symm) hw₀
  have hvj : w j + v i * u j = 0 := (congrFun pv.symm j).trans hv₀
  have hwj : 0 < w j := (show 0 ≤ w j from hw j).lt_of_ne
    fun h => hj (hz w he i hw₀ j h.symm)
  have huj : u j ≤ 0 := by
    by_contra! h
    linarith [mul_nonneg (show 0 ≤ v i from hv i) h.le]
  have hbj : b j = w j + b i * u j := congrFun pb j
  exact le_antisymm (by linarith [mul_le_mul_of_nonpos_right hle huj]) (hb j)

lemma hit_pair [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 6)
    (hz : regular g z) (hn : ¬ success g) {i : X} (hi : hit g z i) :
    ∃ j, j ≠ i ∧ hit g z j ∧ ∀ l, hit g z l → l ≠ i → l = j := by
  obtain ⟨a,ha,hna⟩ := ker_witness hd g
  have hai : a i ≠ 0 := fun h => hna (line_rigid hz hi ha h)
  let u := (a i)⁻¹ • a
  have h₁ : u i = 1 := by simp [u,hai]
  have h₀ : g u = 0 := by simp [u,ha]
  have hm : ∃ l, u l < 0 := by
    by_contra! h
    exact hn ⟨u,h,fun e => by rw [e,Pi.zero_apply] at h₁; exact zero_ne_one h₁,h₀⟩
  obtain ⟨w,hw,he,hw₀⟩ := hi
  have hp : ∀ j, u j < 0 → 0 < w j := by
    intro j hj
    apply (show 0 ≤ w j from hw j).lt_of_ne
    intro hh
    rw [hz w he i hw₀ j hh.symm,h₁] at hj
    exact one_pos.not_gt hj
  obtain ⟨t,_,ht,j,hj,hvj⟩ := pivot w u hw hp hm
  let v := w + t • u
  have hv : g v = z := by simp [v,h₀,he]
  have hn' : j ≠ i := by rintro rfl; linarith
  refine ⟨j,hn',⟨v,ht,hv,hvj⟩,?_⟩
  rintro l ⟨b,hb,hb',hbl⟩ hl
  have hi : hit g z i := ⟨w,hw,he,hw₀⟩
  rcases le_total (v i) (b i) with hvb|hbv
  · exact hz b hb' j (corner_unique hz hi h₀ h₁ hw he hw₀ ht hv hvj hn' hb hb' hvb) l hbl
  · exact hz v hv j hvj l (corner_unique hz hi h₀ h₁ hw he hw₀ hb hb' hbl hl ht hv hbv)

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma dense_outside (U : Submodule ℝ E) (hu : Module.finrank ℝ U < Module.finrank ℝ E) :
    Dense (U : Set E)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h
  have he := U.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h)
  rw [he,finrank_top] at hu
  exact lt_irrefl _ hu

lemma pick_ray (hd : Module.finrank ℝ E = 6) (v : Painting → X → E) :
    ∃ z, ∀ q, regular (lin (v q)) z := by
  let S := Painting × {B : Finset X // B.card ≤ 5}
  let M (s : S) := LinearMap.range (lin (fun i : ↥s.2.val => v s.1 i.val))
  have hdense (s : S) : Dense (M s : Set E)ᶜ := by
    apply dense_outside
    apply lt_of_le_of_lt (LinearMap.finrank_range_le _)
    rw [hd,Module.finrank_pi,Fintype.card_coe]
    exact Nat.lt_succ_of_le s.2.property
  have hopen (s : S) : IsOpen (M s : Set E)ᶜ :=
    (M s).isClosed_of_finiteDimensional.isOpen_compl
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨z,?_⟩
  intro q w he i hi j hj
  by_contra hne
  let B := (univ.erase i).erase j
  have hc : B.card ≤ 5 := by
    simp [B,card_erase_of_mem,mem_erase,hne,X]
  have hn := Set.mem_iInter.mp hz (q,⟨B,hc⟩)
  apply hn
  refine ⟨fun b => w b.val,?_⟩
  change lin (fun b : ↥B => v q b.val) (fun b => w b.val) = z
  rw [← lin_restrict (v q) B (fun b => w b.val)]
  refine Eq.trans ?_ he
  apply congrArg (lin (v q))
  funext l
  by_cases h : l = i
  · subst l; simp [hi]
  by_cases h' : l = j
  · subst l; simp [hj]
  simp [B,h,h']

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


abbrev Bit := ZMod 2

def bit (p : Prop) : Bit := if p then 1 else 0

lemma bit_true {p : Prop} (hp : p) : bit p = 1 := by simp [bit,hp]

lemma bit_false {p : Prop} (hp : ¬ p) : bit p = 0 := by simp [bit,hp]

lemma bit_add (b : Bit) : b + b = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide,zero_mul]

lemma bit_sum {α : Type} (s : Finset α) (p : α → Prop) :
    ∑ i ∈ s, bit (p i) = ((s.filter p).card : Bit) := by
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : Coeff →ₗ[ℝ] E} {z : E}

lemma exists_hit (hd : Module.finrank ℝ E = 6) (hf : full g) (hs : success g) (z : E) :
    ∃ i, hit g z i := by
  let f : Coeff →ₗ[ℝ] E × ℝ := g.prod (LinearMap.proj 0)
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    exact full_injective hf hs (congrArg Prod.fst hw) 0 (congrArg Prod.snd hw)
  have hd' : Module.finrank ℝ Coeff = Module.finrank ℝ (E × ℝ) := by
    rw [Module.finrank_prod,hd,Module.finrank_self,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp hin (z,0)
  have hv' : g v = z := congrArg Prod.fst hv
  obtain ⟨u,hu,hn,hg⟩ := hs
  have hp := hf u hu hn hg
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => v i / u i) univ_nonempty
  let t := v i / u i
  refine ⟨i,v - t • u,?_,by simp [hv',hg],?_⟩
  · intro j
    exact sub_nonneg.mpr ((le_div_iff₀ (hp j)).mp (hi j (mem_univ _)))
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hp i).ne').symm

lemma facet_count (hd : Module.finrank ℝ E = 6) (hz : regular g z) (hf : full g) :
    ∑ i, bit (hit g z i) = bit (success g) := by
  rw [bit_sum]
  by_cases hs : success g
  · obtain ⟨i,hi⟩ := exists_hit hd hf hs z
    have he : univ.filter (hit g z) = {i} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨one_hit hz hf hs hi,fun e => e.symm ▸ hi⟩
    rw [he,card_singleton,bit_true hs,Nat.cast_one]
  rw [bit_false hs]
  by_cases hex : ∃ i, hit g z i
  · obtain ⟨i,hi⟩ := hex
    obtain ⟨j,hn,hj,hu⟩ := hit_pair hd hz hs hi
    have he : univ.filter (hit g z) = {j,i} := by
      ext l
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hl; by_cases h : l = i
        · exact Or.inr h
        exact Or.inl (hu l hl h)
      · rintro (rfl|rfl) <;> assumption
    rw [he,card_pair hn]
    decide
  · rw [filter_eq_empty_iff.mpr (fun i _ hi => hex ⟨i,hi⟩),card_empty,Nat.cast_zero]

def allowed (t q : Painting) := ∀ i, q i ≠ t i

def other (a b : C) : C :=
  if 0 ≠ a ∧ 0 ≠ b then 0 else if 1 ≠ a ∧ 1 ≠ b then 1 else 2

lemma other_spec : ∀ a b : C, b ≠ a →
    other a b ≠ a ∧ other a b ≠ b ∧ other a (other a b) = b := by decide

def flipAt (t q : Painting) (i : X) := Function.update q i (other (t i) (q i))

lemma hit_congr (V : X → C → E) (z : E) (q q' : Painting) (i : X)
    (he : ∀ j, j ≠ i → q j = q' j) :
    hit (lin (fun j => V j (q j))) z i ↔ hit (lin (fun j => V j (q' j))) z i := by
  have hh (w : Coeff) (hw : w i = 0) :
      lin (fun j => V j (q j)) w = lin (fun j => V j (q' j)) w := by
    rw [lin_apply,lin_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · simp [h,hw]
    rw [he j h]
  exact ⟨fun ⟨w,hw,h,h₀⟩ => ⟨w,hw,(hh w h₀).symm.trans h,h₀⟩,
    fun ⟨w,hw,h,h₀⟩ => ⟨w,hw,(hh w h₀).trans h,h₀⟩⟩

lemma cancel_facet (V : X → C → E) (z : E) (t : Painting) (i : X) :
    ∑ q ∈ univ.filter (allowed t), bit (hit (lin (fun j => V j (q j))) z i) = 0 := by
  apply sum_involution (fun q _ => flipAt t q i)
  · intro q _
    have e := hit_congr V z q (flipAt t q i) i (fun j h => by simp [flipAt,h])
    rw [e,bit_add]
  · intro q hq _
    have hn := (other_spec _ _ ((mem_filter.mp hq).2 i)).2.1
    intro hh
    apply hn
    simpa [flipAt] using congrFun hh i
  · intro q hq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp hq).2
    intro j
    by_cases hj : j = i
    · subst j; simpa [flipAt] using (other_spec _ _ (h i)).1
    simpa [flipAt,hj] using h j
  · intro q hq
    have hn := (other_spec _ _ ((mem_filter.mp hq).2 i)).2.2
    simp [flipAt,hn]

lemma parity (hd : Module.finrank ℝ E = 6) (V : X → C → E)
    (hf : ∀ q : Painting, full (lin fun j => V j (q j))) (t : Painting) :
    ∑ q ∈ univ.filter (allowed t), bit (success (lin fun j => V j (q j))) = 0 := by
  obtain ⟨z,hz⟩ := pick_ray hd (fun q j => V j (q j))
  calc
    _ = ∑ q ∈ univ.filter (allowed t), ∑ i, bit (hit (lin fun j => V j (q j)) z i) :=
      sum_congr rfl fun q _ => (facet_count hd (hz q) (hf q)).symm
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun i _ => cancel_facet V z t i

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma in_hull (v : X → E) (p : E) :
    p ∈ convexHull ℝ (Set.range v) ↔ ∃ w : Coeff, 0 ≤ w ∧ ∑ i, w i = 1 ∧ lin v w = p := by
  let u : X → Coeff := fun i j => if i = j then 1 else 0
  have h : Set.range v = lin v '' Set.range u := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [Function.comp,lin_apply,u,ite_smul]
  rw [h,← (lin v).image_convexHull,show convexHull ℝ (Set.range u) = stdSimplex ℝ X from
    convexHull_basis_eq_stdSimplex ℝ X]
  exact ⟨fun ⟨w,⟨hw,h⟩,he⟩ => ⟨w,hw,h,he⟩,fun ⟨w,hw,h,he⟩ => ⟨w,⟨hw,h⟩,he⟩⟩

lemma sparsify (hd : Module.finrank ℝ E = 6) (v : X → E) (p : E)
    (hn : ¬ success (lin v)) (hp : p ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Coeff, 0 ≤ w ∧ ∑ i, w i = 1 ∧ ‖lin v w‖ ≤ ‖p‖ ∧ ∃ i, w i = 0 := by
  obtain ⟨w,hw,he,rfl⟩ := (in_hull _ _).mp hp
  by_cases h : ∃ i, w i = 0
  · exact ⟨w,hw,he,le_rfl,h⟩
  have hex : ∃ a : Coeff, lin v a = 0 ∧ a ≠ 0 ∧ 0 ≤ ∑ i, a i := by
    obtain ⟨a,ha,ha'⟩ := ker_witness hd (lin v)
    rcases le_total 0 (∑ i, a i) with h|h
    · exact ⟨a,ha,ha',h⟩
    exact ⟨-a,by simp [ha],neg_ne_zero.mpr ha',by simpa using h⟩
  obtain ⟨a,ha,ha',ha₀⟩ := hex
  have hneg : ∃ i, a i < 0 := by
    by_contra! hall
    exact hn ⟨a,hall,ha',ha⟩
  obtain ⟨t,ht,hb,i,_,hi⟩ := pivot w a hw
    (fun i _ => (show 0 ≤ w i from hw i).lt_of_ne (fun hh => h ⟨i,hh.symm⟩)) hneg
  let b := w + t • a
  let s := ∑ j, b j
  have hs : 1 ≤ s := by
    simp only [s,b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,he]
    exact le_add_of_nonneg_right (mul_nonneg ht.le ha₀)
  have hs' : 0 < s := by linarith
  refine ⟨s⁻¹ • b,fun j => mul_nonneg (inv_nonneg.mpr hs'.le) (hb j),?_,?_,i,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hs'.ne'
  · rw [map_smul,norm_smul,show lin v b = lin v w from by simp [b,ha],
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs')]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)
  · change s⁻¹ * (w + t • a) i = 0
    rw [hi,mul_zero]

lemma at_minimum {K : Set E} (h : Convex ℝ K) (p : E) (hp : p ∈ K)
    (hm : ∀ x ∈ K, ‖p‖ ≤ ‖x‖) (y : E) (hy : y ∈ K) :
    ‖p‖ ^ 2 ≤ ⟪p,y⟫_ℝ := by
  haveI : Nonempty K := ⟨⟨p,hp⟩⟩
  have he : ‖(0:E) - p‖ = ⨅ w : K, ‖(0:E) - w.val‖ := by
    apply le_antisymm
    · exact le_ciInf (fun w => by simpa using hm w.val w.property)
    · exact ciInf_le (f := fun w : K => ‖(0:E) - w.val‖)
        ⟨0,fun _ ⟨_,hw⟩ => hw ▸ norm_nonneg _⟩ ⟨p,hp⟩
  have h' := (norm_eq_iInf_iff_real_inner_le_zero h hp).mp he y hy
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h'
  linarith

lemma colorful_inner (hd : Module.finrank ℝ E = 6) (V : X → C → E)
    (hz : ∀ i, V i 0 + V i 1 + V i 2 = 0) :
    ∃ q : Painting, success (lin fun i => V i (q i)) := by
  by_contra! hn
  let S (q : Painting) := convexHull ℝ (Set.range (fun i => V i (q i)))
  have hc (q) : IsCompact (S q) := (Set.finite_range _).isCompact_convexHull ℝ
  have hs : (⋃ q, S q).Nonempty :=
    ⟨_,Set.mem_iUnion.mpr ⟨fun _ => 0,subset_convexHull ℝ _ (Set.mem_range_self (0 : X))⟩⟩
  obtain ⟨p,hp,hm⟩ := (isCompact_iUnion hc).exists_isMinOn hs (continuous_norm.continuousOn)
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨w,hw,hsum,hmin,i,hi⟩ := sparsify hd _ p (hn q) hq
  let x := lin (fun j => V j (q j)) w
  have hh (c : C) : ‖x‖ ^ 2 ≤ ⟪x,V i c⟫_ℝ := by
    let r := Function.update q i c
    have hx : x ∈ S r := by
      refine (in_hull _ _).mpr ⟨w,hw,hsum,?_⟩
      unfold x
      rw [lin_apply,lin_apply]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · simp [h,hi]
      simp [r,h]
    apply at_minimum (convex_convexHull ℝ _) x hx
      (fun y hy => hmin.trans (hm (Set.mem_iUnion.mpr ⟨r,hy⟩)))
    exact subset_convexHull ℝ _ ⟨i,by simp [r]⟩
  have he : ⟪x,V i 0⟫_ℝ + ⟪x,V i 1⟫_ℝ + ⟪x,V i 2⟫_ℝ = 0 := by
    rw [← inner_add_right,← inner_add_right,hz,inner_zero_right]
  have hzero : x = 0 := by
    rw [← norm_eq_zero]
    nlinarith [hh 0,hh 1,hh 2]
  exact hn q ⟨w,hw,fun hw' => by simp [hw'] at hsum,hzero⟩

lemma colorful {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hd : Module.finrank ℝ W = 6) (V : X → C → W) (hz : ∀ i, V i 0 + V i 1 + V i 2 = 0) :
    ∃ q : Painting, success (lin fun i => V i (q i)) := by
  have he : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 := by simp
  let e : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) := LinearEquiv.ofFinrankEq _ _ (hd.trans he.symm)
  obtain ⟨q,w,hw,hn,hl⟩ := colorful_inner he (fun i c => e (V i c))
    (fun i => by rw [← map_add,← map_add,hz,map_zero])
  refine ⟨q,w,hw,hn,e.injective ?_⟩
  simpa only [lin_apply,map_sum,map_smul,map_zero] using hl

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


abbrev Plane := Pt 2
abbrev Homog := Plane × ℝ
abbrev Double := Homog × Homog
abbrev Config := X → Plane

def part (q : Painting) (c : C) : Finset X := univ.filter (fun i => q i = c)

@[simp] lemma mem_part (q : Painting) (c : C) (i : X) : i ∈ part q c ↔ q i = c := by
  simp [part]

def homogeneous (p : Plane) : Homog := (p,1)

def token (P : Config) (i : X) (c : C) : Double :=
  let v := homogeneous (P i)
  ((if c = 0 then v else 0) - (if c = 2 then v else 0),
   (if c = 1 then v else 0) - (if c = 2 then v else 0))

lemma double_rank : Module.finrank ℝ Double = 6 := by
  simp [Double,Homog,Plane,Pt,Module.finrank_prod]

lemma token_sum (P : Config) (i : X) : token P i 0 + token P i 1 + token P i 2 = 0 := by
  apply Prod.ext <;> norm_num [token]

def form (P : Config) (q : Painting) : Coeff →ₗ[ℝ] Double := lin fun i => token P i (q i)

def amount (P : Config) (q : Painting) (w : Coeff) (c : C) : Homog :=
  ∑ i ∈ part q c, w i • homogeneous (P i)

lemma amount_coords (P : Config) (q : Painting) (w : Coeff) (c : C) :
    amount P q w c = (∑ i ∈ part q c, w i • P i, ∑ i ∈ part q c, w i) := by
  ext <;> simp [amount,homogeneous,Prod.fst_sum,Prod.snd_sum]

lemma form_eq (P : Config) (q : Painting) (w : Coeff) :
    form P q w = (amount P q w 0 - amount P q w 2,amount P q w 1 - amount P q w 2) := by
  apply Prod.ext <;> simp only [form,lin_apply,token,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd,smul_sub,smul_ite,smul_zero,sum_sub_distrib,amount,part,sum_filter]

lemma form_zero (P : Config) (q : Painting) (w : Coeff) :
    form P q w = 0 ↔ ∀ c, amount P q w c = amount P q w 2 := by
  rw [form_eq,Prod.mk_eq_zero,sub_eq_zero,sub_eq_zero]
  exact ⟨fun h c => by fin_cases c <;> first | exact h.1 | exact h.2 | rfl,
    fun h => ⟨h 0,h 1⟩⟩

lemma common_amount {P : Config} {q : Painting} {w : Coeff}
    (hw : 0 ≤ w) (hn : w ≠ 0) (he : form P q w = 0) :
    ∃ (s : ℝ) (p : Plane), 0 < s ∧ ∀ c, (∑ i ∈ part q c, w i • P i) = p ∧
      (∑ i ∈ part q c, w i) = s := by
  have hx : ∃ j, 0 < w j := by
    by_contra! h
    exact hn (funext fun j => le_antisymm (h j) (hw j))
  obtain ⟨j,hj⟩ := hx
  refine ⟨∑ i ∈ part q (q j), w i,∑ i ∈ part q (q j), w i • P i,?_,?_⟩
  · exact sum_pos' (fun i _ => hw i) ⟨j,(mem_part _ _ _).mpr rfl,hj⟩
  intro c
  have h := (form_zero _ _ _).mp he
  have hc := (h c).trans (h (q j)).symm
  rwa [amount_coords,amount_coords,Prod.mk.injEq] at hc

lemma weighted_hull (P : Config) (B : Finset X) (w : Coeff) (hw : 0 ≤ w)
    {s : ℝ} {p : Plane} (hs : 0 < s) (he : (∑ i ∈ B, w i • P i) = p)
    (ht : (∑ i ∈ B, w i) = s) : s⁻¹ • p ∈ convexHull ℝ (P '' (B : Set X)) := by
  have hsum : ∑ i ∈ B, s⁻¹ * w i = 1 := by rw [← Finset.mul_sum,ht,inv_mul_cancel₀ hs.ne']
  have h := (convex_convexHull ℝ (P '' (B : Set X))).sum_mem
    (fun i _ => mul_nonneg (inv_nonneg.mpr hs.le) (hw i)) hsum
    (fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem P hi))
  simpa only [← smul_smul,← Finset.smul_sum,he] using h

lemma good_paint {P : Config} {q : Painting} (hs : success (form P q)) : ordered P (part q) := by
  obtain ⟨w,hw,hn,he⟩ := hs
  obtain ⟨s,p,hs,h⟩ := common_amount hw hn he
  refine ⟨?_,?_,fun i => ⟨q i,by simp⟩,s⁻¹ • p,fun c => weighted_hull P _ w hw hs (h c).1 (h c).2⟩
  · intro c
    by_contra he'
    have := (h c).2
    rw [not_nonempty_iff_eq_empty.mp he',sum_empty] at this
    exact hs.ne this
  · intro c b hcb
    exact disjoint_left.mpr fun i hi hj => hcb (((mem_part _ _ _).mp hi).symm.trans
      ((mem_part _ _ _).mp hj))

lemma paint_good {P : Config} {q : Painting} (ho : ordered P (part q)) : success (form P q) := by
  obtain ⟨p,hp⟩ := ho.2.2.2
  have hw (c : C) := (in_block _ _ _).mp (hp c)
  choose a ha using hw
  let w : Coeff := fun i => (a (q i)).val ⟨i,by simp⟩
  have he (c : C) (i : ↥(part q c)) : w i.val = (a c).val i := by
    obtain ⟨i,hi⟩ := i
    obtain rfl := (mem_part _ _ _).mp hi
    rfl
  have h (c : C) : amount P q w c = (p,1) := by
    rw [amount_coords]
    apply Prod.ext
    · change (∑ i ∈ part q c, w i • P i) = p
      rw [← sum_attach,attach_eq_univ]
      exact (sum_congr rfl (fun i _ => congrArg (fun t : ℝ => t • P i.val) (he c i))).trans (ha c)
    · change ∑ i ∈ part q c, w i = 1
      rw [← sum_attach,attach_eq_univ]
      exact (sum_congr rfl (fun i _ => he c i)).trans (a c).property.2
  refine ⟨w,fun i => (a (q i)).property.1 _,?_,(form_zero _ _ _).mpr fun c => (h c).trans (h 2).symm⟩
  intro hz
  have := h 0
  simp [amount_coords,hz] at this

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


abbrev Delta := Plane × Plane
abbrev Ambient := Delta × (C → ℝ)

def offset (c : C) (z : Delta) : Plane := if c = 0 then z.1 else if c = 1 then z.2 else 0

def shifted (P : Config) (q : Painting) (z : Delta) : Config := fun i => P i - offset (q i) z

def tint (c : C) : Plane →ₗ[ℝ] Delta :=
  if c = 0 then LinearMap.inl ℝ _ _
  else if c = 1 then LinearMap.inr ℝ _ _
  else -LinearMap.inl ℝ _ _ - LinearMap.inr ℝ _ _

def marker (c : C) (p : Plane) : Ambient := (tint c p,Pi.single c 1)

def missing (q : Painting) (k : X) : Family X := univ.image fun c => (part q c).erase k

def columnSpace (P : Config) (q : Painting) (k : X) : Submodule ℝ Ambient :=
  Submodule.span ℝ (Set.range (fun i : ↥(univ.erase k) => marker (q i.val) (P i.val)))

lemma mark_inside (P : Config) (q : Painting) {k i : X} (hi : i ≠ k) :
    marker (q i) (P i) ∈ columnSpace P q k :=
  Submodule.subset_span ⟨⟨i,mem_erase.mpr ⟨hi,mem_univ i⟩⟩,rfl⟩

lemma mark_convex (U : Submodule ℝ Ambient) (c : C) (v : Plane) :
    Convex ℝ {y | marker c (y+v) ∈ U} := by
  intro x hx y hy a b ha hb hab
  have he : a • x + b • y + v = a • (x+v) + b • (y+v) := by
    rw [smul_add,smul_add,add_add_add_comm (a • x),← add_smul,hab,one_smul]
  have e : marker c (a • x + b • y + v) = a • marker c (x+v) + b • marker c (y+v) := by
    rw [he]
    apply Prod.ext <;> simp [marker,map_add,map_smul,← add_smul,hab]
  change marker c _ ∈ U
  rw [e]
  exact U.add_mem (U.smul_mem a hx) (U.smul_mem b hy)

def tags : C → ℝ := Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1

lemma displacement {P : Config} {q : Painting} {k : X} {z : Delta}
    (h : meets (shifted P q z) (missing q k)) : (z,tags) ∈ columnSpace P q k := by
  obtain ⟨y,hy⟩ := h
  have hm (c : C) : marker c (y + offset c z) ∈ columnSpace P q k := by
    have hc := hy ((part q c).erase k) (mem_image_of_mem _ (mem_univ c))
    refine convexHull_min ?_ (mark_convex (columnSpace P q k) c (offset c z)) hc
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨hn,hc⟩ := mem_erase.mp hi
    obtain rfl := (mem_part _ _ _).mp hc
    change marker (q i) (shifted P q z i + offset (q i) z) ∈ columnSpace P q k
    rw [shifted,sub_add_cancel]
    exact mark_inside _ _ hn
  have he : marker 0 (y + offset 0 z) + marker 1 (y + offset 1 z) +
      marker 2 (y + offset 2 z) = (z,tags) := by
    apply Prod.ext
    · apply Prod.ext <;> norm_num [marker,tint,offset,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
    · rfl
  rw [← he]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hm 0) (hm 1)) (hm 2)

lemma column_top {P : Config} {q : Painting} {k : X}
    (h : meets P (missing q k))
    (hd : ∀ z : Delta, (z,(0:C → ℝ)) ∈ columnSpace P q k) : columnSpace P q k = ⊤ := by
  let U := columnSpace P q k
  obtain ⟨y,hy⟩ := h
  have htag (c : C) : ((0:Delta),Pi.single c (1:ℝ)) ∈ U := by
    have hc := hy ((part q c).erase k) (mem_image_of_mem _ (mem_univ c))
    obtain ⟨i,hi⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨y,hc⟩)
    obtain ⟨hn,hp⟩ := mem_erase.mp hi
    obtain rfl := (mem_part _ _ _).mp hp
    have he : marker (q i) (P i) - (tint (q i) (P i),0) =
        ((0:Delta),Pi.single (q i) (1:ℝ)) := by apply Prod.ext <;> simp [marker]
    rw [← he]
    exact U.sub_mem (mark_inside P q hn) (hd _)
  apply top_unique
  rintro ⟨z,v⟩ _
  have hv : ((0:Delta),v) ∈ U := by
    have he : ((0:Delta),v) = ∑ c : C, v c • (((0:Delta),Pi.single c (1:ℝ)) : Ambient) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum,Prod.smul_snd]
        exact pi_eq_sum_univ' v
    rw [he]
    exact U.sum_mem fun c _ => U.smul_mem _ (htag c)
  have he : (z,v) = (z,(0:C → ℝ)) + ((0:Delta),v) := by simp
  rw [he]
  exact U.add_mem (hd _) hv

lemma dense_miss (q : Painting) (k : X) :
    Dense {P : Config | meets P (missing q k)}ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h
  obtain ⟨P,hP⟩ := Set.nonempty_iff_ne_empty.mpr h
  have hp : meets P (missing q k) := interior_subset hP
  have hz : shifted P q 0 = P := by
    funext i; simp [shifted,offset]
  let W := (columnSpace P q k).comap (LinearMap.inl ℝ Delta (C → ℝ))
  have he : W = ⊤ := by
    apply W.eq_top_of_nonempty_interior'
    refine ⟨0,?_⟩
    have hc : Continuous (shifted P q) := by
      unfold shifted offset
      apply continuous_pi
      intro i
      split_ifs <;> fun_prop
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_interior.preimage hc).mem_nhds
        (show shifted P q 0 ∈ interior {P | meets P (missing q k)} by rwa [hz])) ?_)
    intro z hz'
    have hm : (z,tags) ∈ columnSpace P q k :=
      displacement (interior_subset (show shifted P q z ∈ interior {P | meets P (missing q k)}
        from hz'))
    have h₀ : ((0:Delta),tags) ∈ columnSpace P q k := displacement (by rwa [hz])
    change (z,(0:C → ℝ)) ∈ columnSpace P q k
    simpa using (columnSpace P q k).sub_mem hm h₀
  have ht := column_top hp (fun z => show z ∈ W from he.symm ▸ Submodule.mem_top)
  have hb : Module.finrank ℝ (columnSpace P q k) ≤ 6 := by
    unfold columnSpace
    exact (finrank_range_le_card (R := ℝ) (fun i : ↥(univ.erase k) => marker (q i.val) (P i.val))).trans
      (by simp [card_erase_of_mem,X])
  rw [ht,finrank_top] at hb
  norm_num [Ambient,Delta,Plane,Pt,C,Module.finrank_prod] at hb

def general (P : Config) := ∀ q, full (form P q)

lemma dense_general : Dense {P | general P} := by
  let A (s : Painting × X) := {P : Config | meets P (missing s.1 s.2)}ᶜ
  have hd : Dense (⋂ s, A s) := dense_iInter_of_isOpen
    (fun s => (closed_meet (missing s.1 s.2)).isOpen_compl)
    (fun s => dense_miss s.1 s.2)
  apply hd.mono
  intro P hP q w hw hn he k
  apply (show 0 ≤ w k from hw k).lt_of_ne
  intro hk
  obtain ⟨s,p,hs,h⟩ := common_amount hw hn he
  apply Set.mem_iInter.mp hP (q,k)
  refine ⟨s⁻¹ • p,?_⟩
  intro B hb
  obtain ⟨c,_,rfl⟩ := mem_image.mp hb
  apply weighted_hull _ _ w hw hs
  · refine Eq.trans (sum_subset (erase_subset _ _) ?_) (h c).1
    intro i hi hn'
    have e : i = k := by by_contra h'; exact hn' (mem_erase.mpr ⟨h',hi⟩)
    simp [e,← hk]
  · refine Eq.trans (sum_subset (erase_subset _ _) ?_) (h c).2
    intro i hi hn'
    have e : i = k := by by_contra h'; exact hn' (mem_erase.mpr ⟨h',hi⟩)
    rw [e,← hk]

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


abbrev Bloc := Finset X
abbrev Decomp := Family X

def company (P : Config) := univ.filter (good 3 P)

@[simp] lemma mem_company {P : Config} {F : Decomp} : F ∈ company P ↔ good 3 P F := by
  simp [company]

variable {P : Config} {F G : Decomp} {A B D : Bloc} {i : X}

lemma third {α : Type} [DecidableEq α] {s : Finset α} {a b : α} (hs : s.card = 3)
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    ∃ c, c ∈ s ∧ c ≠ a ∧ c ≠ b ∧ s = {a,b,c} := by
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have he : ((s.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,hs]
  obtain ⟨c,hc⟩ := card_eq_one.mp he
  have h : c ∈ (s.erase a).erase b := hc.symm ▸ mem_singleton_self _
  obtain ⟨hcb,hca,hcs⟩ := (show c ≠ b ∧ c ≠ a ∧ c ∈ s by simpa using h)
  refine ⟨c,hcs,hca,hcb,?_⟩
  rw [← hc,insert_erase hb',insert_erase ha]

lemma split3 {α : Type} [DecidableEq α] {s : Finset α} {a : α} (hs : s.card = 3)
    (ha : a ∈ s) : ∃ b c, b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a,b,c} := by
  have hh : (s.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha,hs]; decide)
  obtain ⟨b,hb⟩ := hh
  obtain ⟨hn,hbs⟩ := mem_erase.mp hb
  obtain ⟨c,hcs,hca,hcb,he⟩ := third hs ha hbs hn.symm
  exact ⟨b,c,hbs,hcs,hn.symm,hca.symm,hcb.symm,he⟩

lemma three_sum (h : good 3 P F) (ha : A ∈ F) (hb : B ∈ F) (hd : D ∈ F)
    (hab : A ≠ B) (had : A ≠ D) (hbd : B ≠ D) : A.card + B.card + D.card = 7 := by
  obtain ⟨Y,_,hya,hyb,he⟩ := third h.1 ha hb hab
  have e : D = Y := by simpa [he,had.symm,hbd.symm] using hd
  have := good_card h
  rw [he,sum_insert (by simp [hab,hya.symm]),sum_insert (by simp [hyb.symm]),
    sum_singleton,Fintype.card_fin] at this
  rw [e,add_assoc]
  exact this

lemma block_eq (h : good 3 P F) (ha : A ∈ F) (hb : B ∈ F) (hi : i ∈ A) (hj : i ∈ B) :
    A = B := (h.2.2.1 i).unique ⟨ha,hi⟩ ⟨hb,hj⟩

lemma last_mem (h : good 3 P F) (he : F = {A,B,D}) (ha : i ∉ A) (hb : i ∉ B) : i ∈ D := by
  obtain ⟨J,⟨hj,hi⟩,_⟩ := h.2.2.1 i
  simp only [he,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact (ha hi).elim
  · exact (hb hi).elim
  exact hi

lemma force_last (h : good 3 P F) (he : F = {A,B,D}) (ha : A ≠ D) (hb : B ≠ D) :
    ∀ i, i ∈ D ↔ i ∉ A ∧ i ∉ B := by
  have hd : D ∈ F := by simp [he]
  intro i
  exact ⟨fun hi => ⟨fun hj => ha (block_eq h (by simp [he]) hd hj hi),
    fun hj => hb (block_eq h (by simp [he]) hd hj hi)⟩,
    fun ⟨h₁,h₂⟩ => last_mem h he h₁ h₂⟩

lemma two_force (h : good 3 P F) (g : good 3 P G) (ha : A ∈ F) (hb : B ∈ F)
    (ha' : A ∈ G) (hb' : B ∈ G) (hne : A ≠ B) : F = G := by
  obtain ⟨D,_,hda,hdb,he⟩ := third h.1 ha hb hne
  obtain ⟨D',_,hda',hdb',he'⟩ := third g.1 ha' hb' hne
  have hd : D = D' := Finset.ext fun i =>
    (force_last h he hda.symm hdb.symm i).trans (force_last g he' hda'.symm hdb'.symm i).symm
  rw [he,he',hd]

def painted (q : Painting) : Decomp := univ.image (part q)

lemma part_mem (q : Painting) (c : C) : part q c ∈ painted q := mem_image_of_mem _ (mem_univ _)

lemma painted_iff (P : Config) (q : Painting) :
    ordered P (part q) ↔ Function.Injective (part q) ∧ good 3 P (painted q) := by
  exact ordered_iff P (part q)

lemma paint_pair (h : good 3 P F) (ha : A ∈ F) (hb : B ∈ F) (hab : A ≠ B) :
    ∃ q : Painting, success (form P q) ∧ painted q = F ∧ part q 0 = A ∧ part q 1 = B := by
  obtain ⟨D,hd,hda,hdb,he⟩ := third h.1 ha hb hab
  let q : Painting := fun i => if i ∈ A then 0 else if i ∈ B then 1 else 2
  have ea : part q 0 = A := by
    ext i; rw [mem_part]; by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [q,hi,hj]
  have eb : part q 1 = B := by
    ext i; rw [mem_part]; unfold q
    by_cases hi : i ∈ A
    · have hn : i ∉ B := fun hj => hab (block_eq h ha hb hi hj)
      simp [hi,hn]
    simp [hi]
  have ed : part q 2 = D := by
    ext i
    rw [mem_part,force_last h he hda.symm hdb.symm]
    by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [q,hi,hj]
  have ef : painted q = F := by
    have hall : (univ : Finset C) = {0,1,2} := by decide
    simp only [painted,hall,image_insert,image_singleton,ea,eb,ed]
    exact he.symm
  have hec : (painted q).card = (univ : Finset C).card := by
    rw [ef,h.1,card_univ,Fintype.card_fin]
  have hin : Function.Injective (part q) := fun i j h => card_image_iff.mp hec
    (mem_univ i) (mem_univ j) h
  have hg : good 3 P (painted q) := by rw [ef]; exact h
  exact ⟨q,paint_good ((painted_iff P q).mpr ⟨hin,hg⟩),ef,ea,eb⟩

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {P : Config} {q : Painting} {F : Decomp} {A B D : Bloc}

lemma short_part (hp : general P) (hs : success (form P q)) (c : C) :
    (part q c).card ≤ 3 := by
  by_contra! hl
  let v (i : ↥(part q c)) := homogeneous (P i.val)
  have hdim : Module.finrank ℝ Homog < Module.finrank ℝ (↥(part q c) → ℝ) := by
    rw [Module.finrank_pi,Fintype.card_coe]
    simpa [Homog,Plane,Pt,Module.finrank_prod] using hl
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := lin v) hdim)
  let w : Coeff := fun i => if h : i ∈ part q c then a ⟨i,h⟩ else 0
  have hw (j : C) : amount P q w j = 0 := by
    by_cases hj : j = c
    · subst j
      unfold amount
      rw [← sum_attach,attach_eq_univ]
      have he : (∑ i : ↥(part q c), w i.val • homogeneous (P i.val)) = lin v a := by
        rw [lin_apply]
        refine sum_congr rfl fun i _ => ?_
        simp only [w,dif_pos i.property,v]
      exact he.trans (LinearMap.mem_ker.mp ha)
    apply sum_eq_zero
    intro i hi
    have hni : i ∉ part q c := fun hc => hj (((mem_part _ _ _).mp hi).symm.trans
      ((mem_part _ _ _).mp hc))
    simp only [w,dif_neg hni,zero_smul]
  have hg : form P q w = 0 := (form_zero _ _ _).mpr fun j => (hw j).trans (hw 2).symm
  obtain ⟨j,hj⟩ := exists_ne c
  obtain ⟨i,hi⟩ := (good_paint hs).1 j
  have hni : i ∉ part q c := fun hc => hj (((mem_part _ _ _).mp hi).symm.trans
    ((mem_part _ _ _).mp hc))
  have hz : w = 0 := full_injective (hp q) hs hg i (by simp only [w,dif_neg hni])
  apply hne
  funext u
  have h := congrFun hz u.val
  simpa only [w,dif_pos u.property,Pi.zero_apply] using h

lemma small (hp : general P) (h : good 3 P F) (ha : A ∈ F) : A.card ≤ 3 := by
  obtain ⟨B,_,hb,_,hne,_⟩ := split3 h.1 ha
  obtain ⟨q,hs,_,ea,_⟩ := paint_pair h ha hb hne
  rw [← ea]
  exact short_part hp hs 0

lemma pair_mass (hp : general P) (h : good 3 P F) (ha : A ∈ F)
    (hb : B ∈ F) (hne : A ≠ B) : 4 ≤ A.card + B.card := by
  obtain ⟨D,hd,hda,hdb,_⟩ := third h.1 ha hb hne
  have := three_sum h ha hb hd hne hda.symm hdb.symm
  have := small hp h hd
  omega

lemma one_subset (hp : general P) (h : good 3 P F) {R : Bloc} (hr : R.card ≤ 3)
    (ha : A ∈ F) (hb : B ∈ F) (har : A ⊆ R) (hbr : B ⊆ R) : A = B := by
  by_contra hn
  have hc := (card_le_card (union_subset har hbr)).trans hr
  rw [card_union_of_disjoint (good_disjoint h ha hb hn)] at hc
  have := pair_mass hp h ha hb hn
  omega

def single (F : Decomp) (i : X) : Prop := {i} ∈ F
def plain (F : Decomp) : Prop := ∀ i, ¬ single F i

lemma single_unique (hp : general P) (h : good 3 P F) {i j : X} (hi : single F i)
    (hj : single F j) : i = j := by
  by_contra hn
  have hh := pair_mass hp h hi hj (by simpa using hn)
  simp at hh

lemma with_single (hp : general P) (h : good 3 P F) {i : X} (hi : single F i)
    (hb : B ∈ F) (hn : B ≠ {i}) : B.card = 3 := by
  have hh := pair_mass hp h hb hi hn
  rw [card_singleton] at hh
  have := small hp h hb
  omega

lemma plain_size (h : good 3 P F) (hf : plain F) (ha : A ∈ F) : 2 ≤ A.card := by
  have hn := card_pos.mpr (h.2.1 _ ha)
  by_contra! ht
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  exact hf i ha

lemma pair_in (_ : general P) (h : good 3 P F) (hf : plain F) (ha : A ∈ F) :
    ∃ B, B ∈ F ∧ B ≠ A ∧ B.card = 2 := by
  obtain ⟨B,D,hb,hd,hab,had,hbd,_⟩ := split3 h.1 ha
  have := three_sum h ha hb hd hab had hbd
  have := plain_size h hf ha
  have := plain_size h hf hb
  have := plain_size h hf hd
  by_cases ht : B.card = 2
  · exact ⟨B,hb,hab.symm,ht⟩
  exact ⟨D,hd,had.symm,by omega⟩

lemma get_pairs (hp : general P) (h : good 3 P F) (hf : plain F) :
    ∃ A B, A ∈ F ∧ B ∈ F ∧ A ≠ B ∧ A.card = 2 ∧ B.card = 2 := by
  obtain ⟨D,hd⟩ := card_pos.mp (show 0 < F.card by rw [h.1]; decide)
  obtain ⟨A,ha,_,hc⟩ := pair_in hp h hf hd
  obtain ⟨B,hb,hn,hc'⟩ := pair_in hp h hf ha
  exact ⟨A,B,ha,hb,hn.symm,hc,hc'⟩

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


def test (R : Bloc) : Painting := fun i => if i ∈ R then 1 else 0

def red (F : Decomp) (R : Bloc) := F.filter (fun B => B ⊆ R)
def blue (F : Decomp) (R : Bloc) := F.filter (fun B => Disjoint B R)

def accepted (P : Config) (R : Bloc) :=
  (univ.filter (allowed (test R))).filter (fun q => success (form P q))

variable {P : Config} {F : Decomp} {R : Bloc} {q : Painting}

lemma permitted : allowed (test R) q ↔ part q 0 ⊆ R ∧ Disjoint (part q 1) R := by
  constructor
  · intro h
    constructor
    · intro i hi
      by_contra hn
      exact h i (by simp [test,hn,(mem_part _ _ _).mp hi])
    · exact disjoint_left.mpr fun i hi hj =>
        h i (by simp [test,hj,(mem_part _ _ _).mp hi])
  · rintro ⟨ha,hb⟩ i hi
    by_cases h : i ∈ R
    · exact disjoint_left.mp hb ((mem_part _ _ _).mpr (by simpa [test,h] using hi)) h
    exact h (ha ((mem_part _ _ _).mpr (by simpa [test,h] using hi)))

lemma accepted_iff : q ∈ accepted P R ↔
    (part q 0 ⊆ R ∧ Disjoint (part q 1) R) ∧ success (form P q) := by
  simp only [accepted,mem_filter,mem_univ,true_and,permitted]

lemma pair_injective : Function.Injective (fun q : Painting => (part q 0,part q 1)) := by
  intro q r he
  have h₀ : part q 0 = part r 0 := congrArg Prod.fst he
  have h₁ : part q 1 = part r 1 := congrArg Prod.snd he
  funext i
  have g₀ : q i = 0 ↔ r i = 0 := by rw [← mem_part,← mem_part,h₀]
  have g₁ : q i = 1 ↔ r i = 1 := by rw [← mem_part,← mem_part,h₁]
  exact (show ∀ a b : C, (a = 0 ↔ b = 0) → (a = 1 ↔ b = 1) → a = b by decide) _ _ g₀ g₁

lemma fiber_count (h : good 3 P F) (R : Bloc) :
    ((accepted P R).filter (fun q => painted q = F)).card =
      (red F R).card * (blue F R).card := by
  rw [← card_product]
  apply card_bij (fun q _ => (part q 0,part q 1))
  · intro q hq
    obtain ⟨ha,rfl⟩ := mem_filter.mp hq
    obtain ⟨⟨hr,hb⟩,_⟩ := accepted_iff.mp ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨part_mem _ _,hr⟩,mem_filter.mpr ⟨part_mem _ _,hb⟩⟩
  · exact fun _ _ _ _ he => pair_injective he
  · rintro ⟨A,B⟩ hb
    obtain ⟨ha,hb⟩ := mem_product.mp hb
    obtain ⟨ha,har⟩ := mem_filter.mp ha
    obtain ⟨hb,hbr⟩ := mem_filter.mp hb
    have hn : A ≠ B := by
      obtain ⟨i,hi⟩ := h.2.1 A ha
      intro e
      exact disjoint_left.mp hbr (show i ∈ B from e ▸ hi) (har hi)
    obtain ⟨q,hs,he,ea,eb⟩ := paint_pair h ha hb hn
    exact ⟨q,mem_filter.mpr ⟨accepted_iff.mpr ⟨by rw [ea,eb]; exact ⟨har,hbr⟩,hs⟩,he⟩,
      Prod.ext ea eb⟩

lemma palette (hp : general P) (R : Bloc) :
    ∑ F ∈ company P, (((red F R).card * (blue F R).card : ℕ) : Bit) = 0 := by
  have h : ((accepted P R).card : Bit) = 0 := by
    have ht := parity double_rank (token P) hp (test R)
    rw [bit_sum] at ht
    exact ht
  have hm : (accepted P R : Set Painting).MapsTo painted (company P) := by
    intro q hq
    exact mem_company.mpr ((painted_iff _ _).mp (good_paint (accepted_iff.mp hq).2)).2
  have he : (accepted P R).card = ∑ F ∈ company P, (red F R).card * (blue F R).card :=
    (card_eq_sum_card_fiberwise hm).trans (sum_congr rfl fun _ hf =>
      fiber_count (mem_company.mp hf) R)
  rw [he,Nat.cast_sum] at h
  exact h

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


def detects (F : Decomp) (R : Bloc) := ∃ A ∈ F, A ⊂ R ∧ ∃ B ∈ F, Disjoint B R

variable {P : Config} {F G : Decomp} {A B R : Bloc} {x y z : X}

lemma blue_two (h : good 3 P F) (hr : R ∈ F) : (blue F R).card = 2 := by
  have e : blue F R = F.erase R := by
    ext D
    simp only [blue,mem_filter,mem_erase]
    constructor
    · rintro ⟨hd,hdis⟩
      refine ⟨?_,hd⟩
      rintro rfl
      obtain ⟨i,hi⟩ := h.2.1 _ hd
      exact disjoint_left.mp hdis hi hi
    exact fun ⟨hn,hd⟩ => ⟨hd,good_disjoint h hd hr hn⟩
  rw [e,card_erase_of_mem hr,h.1]

lemma blue_one (h : good 3 P F) (ha : A ∈ F) (har : A ⊂ R)
    (hb : B ∈ F) (hbr : Disjoint B R) : (blue F R).card = 1 := by
  obtain ⟨i,hi⟩ := h.2.1 A ha
  obtain ⟨j,hj,hn⟩ := exists_of_ssubset har
  obtain ⟨Y,⟨hy,hjy⟩,_⟩ := h.2.2.1 j
  have hab : A ≠ B := fun e => disjoint_left.mp hbr (e ▸ hi) (har.1 hi)
  have hay : A ≠ Y := fun e => hn (e.symm ▸ hjy)
  have hby : B ≠ Y := fun e => disjoint_left.mp hbr (e.symm ▸ hjy) hj
  obtain ⟨D,_,hda,hdb,he⟩ := third h.1 ha hb hab
  have ey : Y = D := by simpa [he,hay.symm,hby.symm] using hy
  apply card_eq_one_iff_existsUnique.mpr
  refine ⟨B,mem_filter.mpr ⟨hb,hbr⟩,?_⟩
  intro T ht
  obtain ⟨ht,hd⟩ := mem_filter.mp ht
  simp only [he,mem_insert,mem_singleton,← ey] at ht
  rcases ht with rfl|rfl|rfl
  · exact (disjoint_left.mp hd hi (har.1 hi)).elim
  · rfl
  exact (disjoint_left.mp hd hjy hj).elim

lemma detect_weight (hp : general P) (h : good 3 P F) (hr : R.card ≤ 3) :
    bit (detects F R) = (((red F R).card * (blue F R).card : ℕ) : Bit) := by
  by_cases hd : detects F R
  · rw [bit_true hd]
    obtain ⟨A,ha,har,B,hb,hbr⟩ := hd
    have hc : (red F R).card = 1 := by
      refine card_eq_one_iff_existsUnique.mpr ⟨A,mem_filter.mpr ⟨ha,har.1⟩,?_⟩
      intro T ht
      exact one_subset hp h hr (mem_filter.mp ht).1 ha (mem_filter.mp ht).2 har.1
    rw [hc,blue_one h ha har hb hbr,one_mul,Nat.cast_one]
  rw [bit_false hd]
  rcases (red F R).eq_empty_or_nonempty with e|⟨A,ha⟩
  · simp [e]
  rcases (blue F R).eq_empty_or_nonempty with e|⟨B,hb⟩
  · simp [e]
  obtain ⟨ha,har⟩ := mem_filter.mp ha
  obtain ⟨hb,hbr⟩ := mem_filter.mp hb
  have e : A = R := by
    by_contra hn
    exact hd ⟨A,ha,Finset.ssubset_iff_subset_ne.mpr ⟨har,hn⟩,B,hb,hbr⟩
  rw [blue_two h (e ▸ ha),Nat.cast_mul,Nat.cast_ofNat,show (2 : Bit) = 0 by decide,mul_zero]

lemma detect_sum (hp : general P) (R : Bloc) (hr : R.card ≤ 3) :
    ∑ F ∈ company P, bit (detects F R) = 0 :=
  (sum_congr rfl (fun _ hf => detect_weight hp (mem_company.mp hf) hr)).trans (palette hp R)

lemma even_pair {α : Type} [DecidableEq α] (T : Finset α) (p : α → Prop)
    (ht : T.card ≤ 3) (he : ∑ t ∈ T, bit (p t) = 0) {a : α} (ha : a ∈ T) (hp : p a) :
    ∃ b ∈ T, b ≠ a ∧ p b ∧ (∀ c ∈ T, p c → c = a ∨ c = b) := by
  rw [bit_sum] at he
  have hpos := card_pos.mpr (show (T.filter p).Nonempty from ⟨a,mem_filter.mpr ⟨ha,hp⟩⟩)
  have hle := (card_filter_le T p).trans ht
  have hc : (T.filter p).card = 2 := by
    generalize (T.filter p).card = n at *
    interval_cases n <;> first | rfl | exact (by revert he; decide)
  have hmem : a ∈ T.filter p := mem_filter.mpr ⟨ha,hp⟩
  have hec : ((T.filter p).erase a).card = 1 := by rw [card_erase_of_mem hmem,hc]
  obtain ⟨b,hb⟩ := card_eq_one.mp hec
  have hbb : b ∈ (T.filter p).erase a := by rw [hb]; exact mem_singleton_self _
  obtain ⟨hn,hb'⟩ := mem_erase.mp hbb
  refine ⟨b,(mem_filter.mp hb').1,hn,(mem_filter.mp hb').2,?_⟩
  intro c hc hp'
  by_cases h : c = a
  · exact Or.inl h
  have : c ∈ (T.filter p).erase a := mem_erase.mpr ⟨h,mem_filter.mpr ⟨hc,hp'⟩⟩
  rw [hb] at this
  exact Or.inr (mem_singleton.mp this)

lemma detected_twice (hp : general P) (ht : (company P).card ≤ 3)
    (hf : F ∈ company P) (hr : R.card ≤ 3) (hd : detects F R) :
    ∃ G ∈ company P, G ≠ F ∧ detects G R :=
  let ⟨G,hg,hn,hg',_⟩ := even_pair _ _ ht (detect_sum hp R hr) hf hd
  ⟨G,hg,hn,hg'⟩

lemma extra (h : good 3 P F) (ha : A ∈ F) (hx : x ∉ A) : detects F (insert x A) := by
  obtain ⟨B,⟨hb,hxb⟩,_⟩ := h.2.2.1 x
  have hn : A ≠ B := fun e => hx (e.symm ▸ hxb)
  obtain ⟨D,hd,hda,hdb,_⟩ := third h.1 ha hb hn
  refine ⟨A,ha,(ssubset_iff_of_subset (subset_insert _ _)).mpr ?_,D,hd,?_⟩
  · exact ⟨x,mem_insert_self _ _,hx⟩
  · apply disjoint_left.mpr
    intro i hi hj
    rcases mem_insert.mp hj with rfl|h'
    · exact hdb (block_eq h hd hb hi hxb)
    exact hda (block_eq h hd ha hi h')

lemma small_detect (h : good 3 P F) (hne : x ≠ y) :
    detects F {x,y} ↔ single F x ∨ single F y := by
  constructor
  · rintro ⟨A,ha,har,_⟩
    have hc := card_lt_card har
    rw [card_pair hne] at hc
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show A.card = 1 from le_antisymm (by omega)
      (card_pos.mpr (h.2.1 A ha)))
    have hi := har.1 (mem_singleton_self i)
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Or.inl ha
    exact Or.inr ha
  · rintro (hx|hy)
    · rw [pair_comm]
      exact extra h hx (by simpa using hne.symm)
    exact extra h hy (by simpa using hne)

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {P : Config} {F G H : Decomp} {A B R : Bloc} {x y z : X}

lemma spare (R : Bloc) (hr : R.card < 7) : ∃ i, i ∉ R := by
  by_contra! h
  rw [eq_univ_of_forall h,card_univ,Fintype.card_fin] at hr
  exact lt_irrefl _ hr

lemma free_label (hp : general P) (ht : (company P).card ≤ 3) :
    ∃ x, ∀ F ∈ company P, ¬ single F x := by
  let s (F) := univ.filter (single F)
  have h (F) (hf : F ∈ company P) : (s F).card ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => single_unique hp (mem_company.mp hf)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hb : ((company P).biUnion s).card ≤ 3 := calc
    _ ≤ ∑ F ∈ company P, (s F).card := card_biUnion_le
    _ ≤ ∑ _F ∈ company P, 1 := sum_le_sum h
    _ ≤ 3 := by simpa using ht
  obtain ⟨x,hx⟩ := spare _ (hb.trans_lt (by decide))
  rw [mem_biUnion] at hx
  exact ⟨x,fun F hf h => hx ⟨F,hf,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩

lemma twice_single (hp : general P) (ht : (company P).card ≤ 3)
    (hf : F ∈ company P) (hx : single F x) :
    ∃ G ∈ company P, G ≠ F ∧ single G x ∧
      (∀ H ∈ company P, single H x → H = F ∨ H = G) := by
  obtain ⟨y,hy⟩ := free_label hp ht
  have hne : x ≠ y := by rintro rfl; exact hy F hf hx
  have he : ∑ H ∈ company P, bit (single H x) = 0 := by
    refine Eq.trans ?_ (detect_sum hp {x,y} (by rw [card_pair hne]; decide))
    refine sum_congr rfl fun H hh => ?_
    rw [small_detect (mem_company.mp hh) hne,or_iff_left (hy H hh)]
  exact even_pair _ _ ht he hf hx

lemma avoids_single (hp : general P) (hf : good 3 P F) (hx : single F x)
    (hr : R.card ≤ 3) (hn : x ∉ R) : ¬ detects F R := by
  rintro ⟨A,ha,har,_⟩
  have he : A ≠ {x} := by
    rintro rfl
    exact hn (har.1 (mem_singleton_self _))
  have := with_single hp hf hx ha he
  have := card_lt_card har
  omega

lemma solo_excluded (hp : general P) (ht : (company P).card ≤ 3)
    (hf : F ∈ company P) (hg : G ∈ company P) (hne : G ≠ F)
    (hx : single F x) (hx' : single G x) (hh : H ∈ company P) (hhf : H ≠ F) (hhg : H ≠ G)
    (hu : ∀ D ∈ company P, single D x → D = F ∨ D = G) : False := by
  have hc : company P = {F,G,H} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hf,insert_subset_iff.mpr ⟨hg,singleton_subset_iff.mpr hh⟩⟩
    · simpa [hne.symm,hhf.symm,hhg.symm] using ht
  have hplain : plain H := by
    intro y hy
    obtain ⟨D,hd,hdh,hd',_⟩ := twice_single hp ht hh hy
    have hyx : y = x := by
      simp only [hc,mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact single_unique hp (mem_company.mp hf) hd' hx
      · exact single_unique hp (mem_company.mp hg) hd' hx'
      exact (hdh rfl).elim
    subst y
    exact (hu H hh hy).elim hhf hhg
  obtain ⟨A,B,ha,hb,hab,ha',hb'⟩ := get_pairs hp (mem_company.mp hh) hplain
  have hex : ∃ A ∈ H, A.card = 2 ∧ x ∉ A := by
    by_cases h : x ∈ A
    · exact ⟨B,hb,hb',fun h' => hab (block_eq (mem_company.mp hh) ha hb h h')⟩
    exact ⟨A,ha,ha',h⟩
  obtain ⟨D,hd,hd',hxd⟩ := hex
  obtain ⟨z,hz⟩ := spare (insert x D) (by rw [card_insert_of_notMem hxd,hd']; decide)
  have hz' : z ∉ D := fun h => hz (mem_insert_of_mem h)
  have hr : (insert z D).card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have hn : x ∉ insert z D := fun h => (mem_insert.mp h).elim
    (fun e => hz (e ▸ mem_insert_self _ _)) hxd
  obtain ⟨Y,hy,hyh,hy'⟩ := detected_twice hp ht hh hr (extra (mem_company.mp hh) hd hz')
  simp only [hc,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact avoids_single hp (mem_company.mp hf) hx hr hn hy'
  · exact avoids_single hp (mem_company.mp hg) hx' hr hn hy'
  exact hyh rfl

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {P : Config} {F G : Decomp} {A : Bloc} {x y z : X}

lemma same_triangle (hf : good 3 P F) (hx : single F x) (hy : y ≠ x) (hz : z ≠ x) :
    detects F {x,y,z} ↔ ∃ A ∈ F, y ∈ A ∧ z ∈ A := by
  constructor
  · rintro ⟨_,_,_,B,hb,hbr⟩
    have hn : {x} ≠ B := by
      rintro rfl
      exact disjoint_left.mp hbr (mem_singleton_self x) (by simp)
    obtain ⟨A,ha,_,_,he⟩ := third hf.1 hx hb hn
    exact ⟨A,ha,last_mem hf he (by simpa using hy)
      (fun h => disjoint_left.mp hbr h (by simp)),last_mem hf he (by simpa using hz)
      (fun h => disjoint_left.mp hbr h (by simp))⟩
  · rintro ⟨A,ha,hya,hza⟩
    have hn : {x} ≠ A := fun e => hy (mem_singleton.mp (e.symm ▸ hya))
    obtain ⟨B,hb,hbx,hba,_⟩ := third hf.1 hx ha hn
    refine ⟨{x},hx,(ssubset_iff_of_subset (by simp)).mpr ⟨y,by simp,by simpa using hy⟩,B,hb,?_⟩
    apply disjoint_left.mpr
    intro i hi hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact hbx (block_eq hf hb hx hi (mem_singleton_self _))
    · exact hba (block_eq hf hb ha hi hya)
    exact hba (block_eq hf hb ha hi hza)

lemma plain_all (hp : general P) (ht : (company P).card ≤ 3) (hf : F ∈ company P) : plain F := by
  intro x hx
  obtain ⟨G,hg,hn,hx',hu⟩ := twice_single hp ht hf hx
  have ex (H) (hh : H ∈ company P) (hne : H ≠ F) : H = G := by
    by_contra he
    exact solo_excluded hp ht hf hg hn hx hx' hh hne he hu
  have hF := mem_company.mp hf
  have hG := mem_company.mp hg
  obtain ⟨A,_,ha,_,hna,_⟩ := split3 hF.1 hx
  have hm (i) (hi : i ∈ A) : i ≠ x := by
    rintro rfl
    exact hna (block_eq hF hx ha (mem_singleton_self _) hi)
  obtain ⟨y,hy⟩ := hF.2.1 A ha
  obtain ⟨B,⟨hb,hyb⟩,_⟩ := hG.2.2.1 y
  have hnb : B ≠ {x} := fun e => hm y hy (mem_singleton.mp (e ▸ hyb))
  have hab : A ⊆ B := by
    intro z hz
    have h₁ := hm y hy
    have h₂ := hm z hz
    have hd := (same_triangle hF hx h₁ h₂).mpr ⟨A,ha,hy,hz⟩
    have hr : ({x,y,z} : Bloc).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    obtain ⟨H,hh,hne,hd'⟩ := detected_twice hp ht hf hr hd
    rw [ex H hh hne] at hd'
    obtain ⟨D,hd,hdy,hdz⟩ := (same_triangle hG hx' h₁ h₂).mp hd'
    rwa [← block_eq hG hd hb hdy hyb]
  have he : A = B := eq_of_subset_of_card_le hab (by rw [with_single hp hG hx' hb hnb,
    with_single hp hF hx ha hna.symm])
  subst B
  exact hn (two_force hG hF hx' hb hx ha hna)

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {P : Config} {F G : Decomp} {A R : Bloc} {x y z : X}

def neighbors (F : Decomp) (x : X) : Bloc :=
  univ.filter fun z => z ≠ x ∧ ({x,z} : Bloc) ∈ F

lemma neighbor_size (h : good 3 P F) (x : X) : (neighbors F x).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := (mem_filter.mp hy).2
  obtain ⟨hz,hz'⟩ := (mem_filter.mp hz).2
  have he := block_eq h hy' hz' (mem_insert_self _ _) (mem_insert_self _ _)
  have hm : y ∈ ({x,z} : Bloc) := by rw [← he]; simp
  simpa [hy] using hm

lemma outside_neighbors (ht : (company P).card ≤ 3) (hf : F ∈ company P)
    (hxy : ({x,y} : Bloc) ∈ F) (hne : x ≠ y) :
    ∃ z, z ∉ ({x,y} : Bloc) ∧ ∀ G ∈ company P,
      ({x,z} : Bloc) ∉ G ∧ ({y,z} : Bloc) ∉ G := by
  let U := (company P).erase F
  let N (G : Decomp) := neighbors G x ∪ neighbors G y
  have hn (G) (hg : G ∈ U) : (N G).card ≤ 2 := by
    have h := mem_company.mp (mem_of_mem_erase hg)
    exact (card_union_le _ _).trans (Nat.add_le_add (neighbor_size h x) (neighbor_size h y))
  have hu : U.card ≤ 2 := by
    unfold U; rw [card_erase_of_mem hf]; omega
  have hh : (U.biUnion N).card ≤ 4 := calc
    _ ≤ ∑ G ∈ U, (N G).card := card_biUnion_le
    _ ≤ ∑ _G ∈ U, 2 := sum_le_sum hn
    _ ≤ 4 := by rw [sum_const,smul_eq_mul]; omega
  obtain ⟨z,hz⟩ := spare ({x,y} ∪ U.biUnion N)
    ((card_union_le _ _).trans_lt (by rw [card_pair hne]; omega))
  rw [mem_union,mem_biUnion] at hz
  have hz' : z ∉ ({x,y} : Bloc) := fun h => hz (Or.inl h)
  have hzx : z ≠ x := fun e => hz' (by simp [e])
  have hzy : z ≠ y := fun e => hz' (by simp [e])
  refine ⟨z,hz',?_⟩
  intro G hg
  by_cases hgf : G = F
  · subst G
    constructor
    · intro hx
      have he := block_eq (mem_company.mp hf) hxy hx (mem_insert_self _ _) (mem_insert_self _ _)
      exact hz' (by rw [he]; simp)
    intro hy
    have he := block_eq (mem_company.mp hf) hxy hy (show y ∈ ({x,y} : Bloc) by simp)
      (mem_insert_self _ _)
    exact hz' (by rw [he]; simp)
  have hnz : z ∉ N G := fun h => hz (Or.inr ⟨G,mem_erase.mpr ⟨hgf,hg⟩,h⟩)
  exact ⟨fun h => hnz (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hzx,h⟩)),
    fun h => hnz (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hzy,h⟩))⟩

lemma unique_pair (hg : good 3 P G) (hpl : plain G) (hn : x ≠ y) (hz : z ∉ ({x,y} : Bloc))
    (hm : ({x,z} : Bloc) ∉ G ∧ ({y,z} : Bloc) ∉ G)
    (ht : detects G {z,x,y}) : ({x,y} : Bloc) ∈ G := by
  obtain ⟨A,ha,hr,_⟩ := ht
  have ha₂ : A.card = 2 := by
    have hh := card_lt_card hr
    rw [card_insert_of_notMem hz,card_pair hn] at hh
    have := plain_size hg hpl ha
    omega
  have sub : A ⊆ ({x,y} : Bloc) := by
    intro i hi
    rcases mem_insert.mp (hr.1 hi) with rfl|h
    · exfalso
      have hc : (A.erase i).card = 1 := by rw [card_erase_of_mem hi,ha₂]
      obtain ⟨b,hb⟩ := card_eq_one.mp hc
      have hbi : b ∈ A.erase i := by rw [hb]; simp
      have he : A = {b,i} := by rw [pair_comm,← hb,insert_erase hi]
      obtain ⟨hni,hba⟩ := mem_erase.mp hbi
      have hb' := hr.1 hba
      simp only [mem_insert,mem_singleton] at hb'
      rcases hb' with h|rfl|rfl
      · exact hni h
      · exact hm.1 (he ▸ ha)
      exact hm.2 (he ▸ ha)
    exact h
  rwa [← eq_of_subset_of_card_le sub (by rw [card_pair hn,ha₂])]

lemma pair_twice (hp : general P) (ht : (company P).card ≤ 3)
    (hf : F ∈ company P) (ha : A ∈ F) (hc : A.card = 2) :
    ∃ G ∈ company P, G ≠ F ∧ A ∈ G := by
  obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp hc
  obtain ⟨z,hz,hm⟩ := outside_neighbors ht hf ha hn
  have hr : ({z,x,y} : Bloc).card ≤ 3 := by rw [card_insert_of_notMem hz,hc]
  obtain ⟨G,hg,hgf,hd⟩ := detected_twice hp ht hf hr (extra (mem_company.mp hf) ha hz)
  exact ⟨G,hg,hgf,unique_pair (mem_company.mp hg) (plain_all hp ht hg) hn hz (hm G hg) hd⟩

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {P : Config} {F : Decomp} {q : Painting} {x : X} {a b : C}

lemma two_colors (h : good 3 P F) (hn : a ≠ b) (ha : part q a ∈ F)
    (hb : part q b ∈ F) : success (form P q) := by
  have hne : part q a ≠ part q b := by
    obtain ⟨i,hi⟩ := h.2.1 _ ha
    intro e
    have hi' : i ∈ part q b := e ▸ hi
    exact hn (((mem_part _ _ _).mp hi).symm.trans ((mem_part _ _ _).mp hi'))
  obtain ⟨D,hd,hda,hdb,he⟩ := third h.1 ha hb hne
  have hc : (univ : Finset C).card = 3 := by simp [C]
  obtain ⟨c,_,hca,hcb,hc'⟩ := third hc (mem_univ a) (mem_univ b) hn
  have hd' : D = part q c := by
    ext i
    rw [force_last h he hda.symm hdb.symm]
    simp only [mem_part]
    have hq := mem_univ (q i)
    rw [hc'] at hq
    simp only [mem_insert,mem_singleton] at hq
    exact ⟨fun hh => hq.resolve_left hh.1 |>.resolve_left hh.2,fun e => by simpa [e,hca,hcb]⟩
  have eq : painted q = F := by
    unfold painted; rw [hc',image_insert,image_insert,image_singleton,he,hd']
  have hcard : (painted q).card = (univ : Finset C).card := by rw [eq,h.1,hc]
  have hin : Function.Injective (part q) :=
    fun i j h => card_image_iff.mp hcard (mem_univ i) (mem_univ j) h
  exact paint_good ((painted_iff P q).mpr ⟨hin,by rw [eq]; exact h⟩)

lemma reduced_weights (hp : general P) (q : Painting) (x : X) (c : C)
    (h : success (form P (Function.update q x c))) :
    ∃ w : Coeff, 0 ≤ w ∧ w x = 0 ∧ (∀ i, i ≠ x → 0 < w i) ∧ form P q w = -token P x c := by
  obtain ⟨w,hw,hn,he⟩ := h
  have hpw := hp _ w hw hn he
  let u := (w x)⁻¹ • w
  have hx : u x = 1 := by simp [u,(hpw x).ne']
  have hu (i) : 0 < u i := mul_pos (inv_pos.mpr (hpw x)) (hpw i)
  have hz : form P (Function.update q x c) u = 0 := by simp [u,he]
  let v := Function.update u x 0
  have hv : 0 ≤ v := by
    intro i
    by_cases h : i = x
    · simp [v,h]
    exact (show 0 < v i by simpa [v,h] using hu i).le
  refine ⟨v,hv,by simp [v],fun i hi => by simpa [v,hi] using hu i,?_⟩
  have hd : form P (Function.update q x c) u - form P q v = token P x c := by
    rw [form,form,lin_apply,lin_apply,← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
    · simp [hx,v]
    · intro i _ hi; simp [v,hi]
  rw [hz,zero_sub] at hd
  exact neg_eq_iff_eq_neg.mp hd

lemma no_cycle (hp : general P) (q : Painting) (x : X)
    (h : ∀ c, success (form P (Function.update q x c))) : False := by
  choose w hw hx hpos he using (fun c => reduced_weights hp q x c (h c))
  let v := w 0 + w 1 + w 2
  have hv : 0 ≤ v := add_nonneg (add_nonneg (hw 0) (hw 1)) (hw 2)
  have hn : v ≠ 0 := by
    obtain ⟨i,hi⟩ := exists_ne x
    have hh : 0 < v i := add_pos (add_pos (hpos 0 i hi) (hpos 1 i hi)) (hpos 2 i hi)
    intro e
    simp [e] at hh
  have hz : form P q v = 0 := by
    rw [show v = w 0 + w 1 + w 2 from rfl,map_add,map_add,he,he,he,← neg_add,← neg_add,
      token_sum,neg_zero]
  have ht := hp _ v hv hn hz x
  simp [v,hx] at ht

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


variable {P : Config} {F G H : Decomp} {A B D : Bloc}

lemma exclude_trio (hp : general P) (hf : good 3 P F) (hg : good 3 P G) (hh : good 3 P H)
    (haf : A ∈ F) (hbf : B ∈ F) (hag : A ∈ G) (hdg : D ∈ G) (hbh : B ∈ H) (hdh : D ∈ H)
    (hab : A ≠ B) (had : A ≠ D) (hbd : B ≠ D)
    (ha : A.card = 2) (hb : B.card = 2) (hd : D.card = 2) : False := by
  have dab := good_disjoint hf haf hbf hab
  have dad := good_disjoint hg hag hdg had
  have dbd := good_disjoint hh hbh hdh hbd
  have hs : (A ∪ B ∪ D).card = 6 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dad,dbd⟩),
      card_union_of_disjoint dab,ha,hb,hd]
  have hleft : ((univ : Bloc) \ (A ∪ B ∪ D)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs]
  obtain ⟨x,hx⟩ := card_eq_one.mp hleft
  have sub (i : X) : i = x ↔ (i ∉ A ∧ i ∉ B) ∧ i ∉ D := by
    rw [← mem_singleton,← hx]
    simp [and_assoc]
  obtain ⟨⟨hxa,hxb⟩,hxd⟩ := (sub x).mp rfl
  let q : Painting := fun i => if i ∈ A then 0 else if i ∈ B then 1 else 2
  let r (c : C) := Function.update q x c
  have h₀ (c : C) (hc : c ≠ 0) : part (r c) 0 = A := by
    ext i
    by_cases hi : i = x
    · simp [r,hi,hc,hxa]
    by_cases h : i ∈ A <;> by_cases h' : i ∈ B <;> simp [r,hi,q,h,h']
  have h₁ (c : C) (hc : c ≠ 1) : part (r c) 1 = B := by
    ext i
    by_cases hi : i = x
    · simp [r,hi,hc,hxb]
    by_cases h : i ∈ A
    · have hn := show i ∉ B from fun h' => disjoint_left.mp dab h h'
      simp [r,hi,q,h,hn]
    simp [r,hi,q,h]
  have h₂ (c : C) (hc : c ≠ 2) : part (r c) 2 = D := by
    ext i
    by_cases hi : i = x
    · simp [r,hi,hc,hxd]
    by_cases h : i ∈ A
    · have hn := show i ∉ D from fun h' => disjoint_left.mp dad h h'
      simp [r,hi,q,h,hn]
    by_cases h' : i ∈ B
    · have hn := show i ∉ D from fun hd => disjoint_left.mp dbd h' hd
      simp [r,hi,q,h,h',hn]
    have hdi : i ∈ D := by by_contra hn; exact hi ((sub i).mpr ⟨⟨h,h'⟩,hn⟩)
    simp [r,hi,q,h,h',hdi]
  apply no_cycle hp q x
  intro c
  change success (form P (r c))
  fin_cases c
  · exact two_colors (q := r 0) (a := 1) (b := 2) hh (by decide)
      (by rw [h₁ 0 (by decide)]; exact hbh) (by rw [h₂ 0 (by decide)]; exact hdh)
  · exact two_colors (q := r 1) (a := 0) (b := 2) hg (by decide)
      (by rw [h₀ 1 (by decide)]; exact hag) (by rw [h₂ 1 (by decide)]; exact hdg)
  · exact two_colors (q := r 2) (a := 0) (b := 1) hf (by decide)
      (by rw [h₀ 2 (by decide)]; exact haf) (by rw [h₁ 2 (by decide)]; exact hbf)

end Tver
end

open Finset
open scoped Classical
noncomputable section
namespace Tver


lemma general_bound (P : Config) (hp : general P) : 4 ≤ countT 3 P := by
  rw [count_fin]
  change 4 ≤ (company P).card
  by_contra! h
  have ht : (company P).card ≤ 3 := by omega
  obtain ⟨q,hs⟩ := colorful double_rank (token P) (token_sum P)
  let F := painted q
  have hf : good 3 P F := ((painted_iff _ _).mp (good_paint hs)).2
  have hf' : F ∈ company P := mem_company.mpr hf
  obtain ⟨A,B,haf,hbf,hab,ha,hb⟩ := get_pairs hp hf (plain_all hp ht hf')
  obtain ⟨G,hg',hgf,hag⟩ := pair_twice hp ht hf' haf ha
  obtain ⟨H,hh',hhf,hbh⟩ := pair_twice hp ht hf' hbf hb
  have hg := mem_company.mp hg'
  have hh := mem_company.mp hh'
  have hgh : G ≠ H := by
    rintro rfl
    exact hgf (two_force hg hf hag hbh haf hbf hab)
  obtain ⟨D,hdg,hda,hd⟩ := pair_in hp hg (plain_all hp ht hg') hag
  have hbd : B ≠ D := by
    rintro rfl
    exact hgf (two_force hg hf hag hdg haf hbf hab)
  have hdf : D ∉ F := fun h' => hgf (two_force hg hf hdg hag h' haf hda)
  obtain ⟨J,hj,hjg,hdj⟩ := pair_twice hp ht hg' hdg hd
  have he : company P = {F,G,H} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hf',insert_subset_iff.mpr ⟨hg',singleton_subset_iff.mpr hh'⟩⟩
    · simpa [hgf.symm,hhf.symm,hgh] using ht
  have hjh : J = H := by
    rw [he,mem_insert,mem_insert,mem_singleton] at hj
    exact (hj.resolve_left (fun e => hdf (e ▸ hdj))).resolve_left hjg
  subst J
  exact exclude_trio hp hf hg hh haf hbf hag hdg hbh hdj hab hda.symm hbd ha hb hd

lemma seven (P : Config) : 4 ≤ countT 3 P := by
  have h : closure {P | general P} ⊆ {P : Config | 4 ≤ countT 3 P} :=
    closure_minimal (fun P hp => general_bound P hp) (closed_count 2 3 4)
  exact h (dense_general P)

end Tver
end

theorem Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  exact
    (∀ (d r : ℕ) (x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d)),
      1 ≤ r →
      Set.ncard {Q : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)) |
        (∀ i, (Q i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
        (∀ k, ∃ i, k ∈ Q i) ∧
        ∃ z : EuclideanSpace ℝ (Fin d), ∀ i,
          z ∈ convexHull ℝ (x '' (Q i : Set (Fin ((r - 1) * (d + 1) + 1))))} =
      r.factorial * TverbergCount d r (fun k => (WithLp.equiv 2 (Fin d → ℝ)) (x k))) ∧
    (∀ (d r : ℕ) (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
        (P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)),
      TverbergCount d r (e ∘ P) = TverbergCount d r P) ∧
    (∀ (d r m : ℕ),
      IsClosed {P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ) | m ≤ TverbergCount d r P}) ∧
    (∀ (r : ℕ), 1 ≤ r →
      (∀ P : Fin ((r - 1) * (0 + 1) + 1) → (Fin 0 → ℝ), TverbergCount 0 r P = 1) ∧
      TverbergMin 0 r = 1) ∧
    (∀ (d : ℕ),
      (∀ P : Fin ((1 - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d 1 P = 1) ∧
      TverbergMin d 1 = 1) ∧
    (∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      (∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        TverbergCount d r P = (r - 1).factorial ^ d) ∧
      TverbergMin d r ≤ (r - 1).factorial ^ d) ∧
    (∀ (d : ℕ) (P : Fin ((2 - 1) * (d + 1) + 1) → (Fin d → ℝ)),
      1 ≤ d → 1 ≤ TverbergCount d 2 P) ∧
    (∀ (r : ℕ) (P : Fin ((r - 1) * (1 + 1) + 1) → (Fin 1 → ℝ)),
      2 ≤ r → (r - 1).factorial ≤ TverbergCount 1 r P) ∧
    (∀ P : Fin 7 → (Fin 2 → ℝ), 4 ≤ TverbergCount 2 3 P)) := by
  exact ⟨Tver.count_euclid,
    fun _ r e P => Tver.affine_count e P r,
    fun d r m => Tver.closed_count d r m,
    Tver.no_dimension,Tver.single_block,Tver.extremal,Tver.two_blocks,Tver.on_line,Tver.seven⟩
