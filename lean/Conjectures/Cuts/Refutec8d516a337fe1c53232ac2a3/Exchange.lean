import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Relative

/- SPDX-License-Identifier: Apache-2.0

Trading the tail of a convergent sequence of clopen copies for packets
above a single point of the preceding level.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

section Tools

variable {X Y I J' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {S : Set X} {U : Set Y}

def IsoOn.trim (f : IsoOn S U) (A : Set X) (B : Set Y)
    (h : ∀ z ∈ S, f z ∈ B ↔ z ∈ A) : IsoOn (S ∩ A) (U ∩ B) where
  val := f.val
  cont := f.cont.mono inter_subset_left
  bij := by
    refine ⟨fun z hz => ⟨f.bij.mapsTo hz.1,(h _ hz.1).mpr hz.2⟩,
      f.bij.injOn.mono inter_subset_left,fun w hw => ?_⟩
    obtain ⟨z,hz,rfl⟩ := f.bij.surjOn hw.1
    exact ⟨z,⟨hz,(h _ hz).mp hw.2⟩,rfl⟩

theorem Islands.sum {a : I → Set X} {b : J' → Set X}
    (h : Islands x a) (g : Islands x b) (hd : ∀ i j, Disjoint (a i) (b j)) :
    Islands x (Sum.elim a b) := by
  constructor
  · rintro (i|j)
    · exact h.clopen i
    exact g.clopen j
  · rintro (i|j) (k|l) z hi hj
    · exact congrArg Sum.inl (h.sep hi hj)
    · exact (disjoint_left.mp (hd i l) hi hj).elim
    · exact (disjoint_left.mp (hd k j) hj hi).elim
    exact congrArg Sum.inr (g.sep hi hj)
  · rintro (i|j)
    · exact h.out i
    exact g.out j
  · intro U hu
    apply eventually_cofinite.mpr
    refine (((eventually_cofinite.mp (h.lim U hu)).image (Sum.inl (β := J'))).union
      ((eventually_cofinite.mp (g.lim U hu)).image Sum.inr)).subset ?_
    rintro (i|j) hh
    · exact Or.inl ⟨i,hh,rfl⟩
    exact Or.inr ⟨j,hh,rfl⟩

def leftAfter (A : ℕ → Set X) (n : ℕ) := {z | ∀ i < n, z ∉ A i}

omit [TopologicalSpace X] in
theorem left_zero (A : ℕ → Set X) : leftAfter A 0 = Set.univ :=
  eq_univ_of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim

omit [TopologicalSpace X] in
theorem left_one (A : ℕ → Set X) : leftAfter A 1 = (A 0)ᶜ := by
  ext z
  exact ⟨fun h => h _ Nat.zero_lt_one,fun h i hi => by rw [Nat.lt_one_iff.mp hi];exact h⟩

omit [TopologicalSpace X] in
theorem left_tail (A : ℕ → Set X) (n : ℕ) :
    leftAfter A n ∩ outside (fun i => A (n+i)) = outside A := by
  ext z
  constructor
  · rintro ⟨h,g⟩ i
    rcases lt_or_ge i n with e|e
    · exact h _ e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    exact g _
  exact fun h => ⟨fun _ _ => h _,fun _ => h _⟩

theorem Islands.tail {A : ℕ → Set X} (h : Islands x A) (n : ℕ) :
    Islands x (fun i => A (n+i)) :=
  h.reindex (add_right_injective n)

theorem Islands.tail_subset {A : ℕ → Set X} (h : Islands x A) (i n : ℕ) :
    A (n+i) ⊆ leftAfter A n := by
  intro z hz j hj hg
  have e := h.sep hz hg
  omega

theorem Islands.constant_cont [T2Space X] {a : I → Set X}
    (h : Islands x a) {f : X → Y} (hc : ContinuousOn f (outside a))
    (he : ∀ i, ∀ z ∈ a i, f z = f x) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ outside a
  · by_cases e : z = x
    · subst z
      intro U hu
      have ho := mem_nhdsWithin_iff_eventually.mp (hc x h.out hu)
      change f ⁻¹' U ∈ 𝓝 x
      filter_upwards [ho] with w hw
      by_cases hw' : w ∈ outside a
      · exact hw hw'
      have hn : ¬∀ i, w ∉ a i := hw'
      push Not at hn
      obtain ⟨i,hi⟩ := hn
      rw [mem_preimage,he _ _ hi]
      exact mem_of_mem_nhds hu
    exact hc.continuousAt (h.remote hz e)
  have hn : ¬∀ i, z ∉ a i := hz
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact (continuousAt_const (y := f x)).congr
    (eventually_of_mem ((h.clopen i).2.mem_nhds hi) fun z hz => (he i z hz).symm)

end Tools

namespace Form

def turn (H : K ≃ₜ K) : Form ℕ where
  e := (Equiv.prodCongr H.symm.toEquiv (Equiv.refl (Tail ℕ))).trans std.e
  baseCont := std.base_cont.comp H.symm.continuous
  partCont := fun u i => std.part_cont (H.symm u) i
  partCl := fun u i => std.clopen (H.symm u) i
  downCont := H.continuous.comp std.cont

theorem turn_down (H : K ≃ₜ K) (z : K) : (turn H).down z = H (std.down z) := rfl

variable {x y : K} {S U : Set K} {A : ℕ → Set K} (P : Form ℕ)

theorem pre_islands (h : Islands x A) :
    Islands (P.tip x) (fun j => P.down ⁻¹' A j) := by
  refine ⟨fun j => (h.clopen j).preimage P.cont,
    fun _ _ _ hi hj => h.sep hi hj,fun j hj => ?_,?_⟩
  · rw [mem_preimage,P.down_tip] at hj
    exact h.out _ hj
  · intro V hv
    by_contra g
    rw [eventually_cofinite] at g
    let B := {j | ¬ P.down ⁻¹' A j ⊆ V}
    have hB : B.Infinite := g
    have hh (i : B) : ∃ z ∈ P.down ⁻¹' A i.val, z ∉ V := not_subset.mp i.property
    choose f hf hg using hh
    have := hB.to_subtype
    have ht : Tendsto (P.down ∘ f) cofinite (𝓝 x) := by
      intro U hU
      have e := (Subtype.val_injective (p := (· ∈ B))).tendsto_cofinite.eventually (h.lim _ hU)
      exact e.mono fun i hi => hi (hf i)
    let F := Ultrafilter.of cofinite (α := B)
    have hl : (F : Filter B) ≤ cofinite := Ultrafilter.of_le _
    have hw := tendsto_map_lim f F
    have no (i : ℕ) (m : ∀ᶠ j in (F : Filter B), f j ∈ P.region x i) : False := by
      obtain ⟨j,hj⟩ := m.exists
      exact h.out j.val ((P.down_mem hj) ▸ (show P.down (f j) ∈ A j.val from hf j))
    have he := P.closure_limit hw (ht.mono_left hl) no
    rw [he] at hw
    obtain ⟨j,hj⟩ := (hw.eventually_mem hv).exists
    exact hg j hj


theorem outside_up (f : IsoOn S U) (hx : x ∈ S) (e : f x = y)
    (z : K) (hz : z ∈ P.down ⁻¹' S) :
    P.up f z ∈ outside (P.region y) ↔ z ∈ outside (P.region x) := by
  subst y
  rcases P.view z with ⟨u,rfl⟩|⟨u,i,w,rfl⟩
  · rw [P.up_tip]
    exact iff_of_true (P.tip_out _ _) (P.tip_out _ _)
  rw [P.up_part]
  have hu : u ∈ S := by rwa [mem_preimage,P.down_part] at hz
  by_cases ex : u = x
  · subst u
    exact iff_of_false (fun g => g i (P.part_mem _ _ _)) (fun g => g i (P.part_mem _ _ _))
  exact iff_of_true
    (fun j h => ex (f.bij.injOn hu hx (P.disjoint (P.part_mem _ _ _) h).1))
    (fun j h => ex (P.disjoint (P.part_mem _ _ _) h).1)

def trimmed (f : IsoOn S U) (hx : x ∈ S) (e : f x = y) :
    IsoOn ((P.down ⁻¹' S) ∩ outside (P.region x)) ((P.down ⁻¹' U) ∩ outside (P.region y)) :=
  (P.liftIso f).trim _ _ (P.outside_up f hx e)

theorem slice_nonempty (h : S.Nonempty) : (P.down ⁻¹' S).Nonempty := by
  obtain ⟨z,hz⟩ := h
  exact ⟨P.tip z,show P.down (P.tip z) ∈ S by rw [P.down_tip];exact hz⟩

end Form

namespace K.Removal

variable {x y : K} (r : Removal x y)

def squeeze (z : K) := if z ∈ outside r.part then r.iso z else y

theorem squeeze_out {z : K} (h : z ∈ outside r.part) : r.squeeze z = r.iso z :=
  ite_eq_left h

theorem squeeze_in {i : ℕ} {z : K} (h : z ∈ r.part i) : r.squeeze z = y :=
  ite_eq_right (fun g => g i h)

theorem squeeze_x : r.squeeze x = y := (r.squeeze_out r.small.out).trans r.send

theorem squeeze_cont : Continuous r.squeeze :=
  r.small.constant_cont (r.iso.cont.congr (fun _ => r.squeeze_out)) fun _ _ h =>
    (r.squeeze_in h).trans r.squeeze_x.symm


variable (P : Form ℕ) (m k : ℕ)

def old : ℕ ⊕ ℕ → Set K :=
  Sum.elim (P.region x) (fun i => P.down ⁻¹' r.part (m+i))

theorem old_islands : Islands (P.tip x) (r.old P m) := by
  apply (P.packet_islands x).sum (P.pre_islands (r.small.tail m))
  intro i j
  refine disjoint_left.mpr fun z hz h => r.small.out (m+j) ?_
  rwa [mem_preimage,P.down_mem hz] at h

theorem old_chart (i : ℕ ⊕ ℕ) : Nonempty (Chart K (r.old P m i)) := by
  rcases i with j|j
  · exact ⟨P.chart x j⟩
  exact chart_of_clopen ((r.old_islands P m).clopen (.inr j))
    (P.slice_nonempty ⟨_,(r.chart _).mem base⟩)

theorem old_sub (i : ℕ ⊕ ℕ) : r.old P m i ⊆ P.down ⁻¹' leftAfter r.part m := by
  rcases i with j|j
  · intro z hz
    rw [mem_preimage,P.down_mem (show z ∈ P.region x j from hz)]
    exact fun i _ => r.small.out i
  exact fun _ hz => r.small.tail_subset j m hz

theorem old_rest :
    (P.down ⁻¹' leftAfter r.part m) ∩ outside (r.old P m) =
      (P.down ⁻¹' outside r.part) ∩ outside (P.region x) := by
  ext z
  constructor
  · rintro ⟨hz,g⟩
    exact ⟨show P.down z ∈ outside r.part by
      rw [← left_tail r.part m]; exact ⟨hz,fun i => g (.inr i)⟩,fun i => g (.inl i)⟩
  rintro ⟨hz,g⟩
  change P.down z ∈ outside r.part at hz
  refine ⟨fun i _ => hz i,?_⟩
  rintro (i|i)
  · exact g i
  exact hz _

theorem down_old {i : ℕ ⊕ ℕ} {z : K} (h : z ∈ r.old P m i) :
    r.squeeze (P.down z) = y := by
  rcases i with i|i
  · rw [P.down_mem (show z ∈ P.region x i from h),squeeze_x]
  exact r.squeeze_in (i := m+i) h

def enumTwo : ℕ ⊕ ℕ ≃ ℕ := nonempty_equiv_of_countable.some

def remaining (y : K) (P : Form ℕ) (k : ℕ) (i : ℕ ⊕ ℕ) := P.region y (k + enumTwo i)

theorem remaining_islands (y : K) : Islands (P.tip y) (remaining y P k) :=
  ((P.packet_islands y).tail k).reindex enumTwo.injective

theorem remaining_sub (y : K) (i : ℕ ⊕ ℕ) :
    remaining y P k i ⊆ leftAfter (P.region y) k :=
  (P.packet_islands y).tail_subset _ k

theorem remaining_rest (y : K) :
    leftAfter (P.region y) k ∩ outside (remaining y P k) =
      (P.down ⁻¹' Set.univ) ∩ outside (P.region y) := by
  have h : outside (remaining y P k) = outside (fun i => P.region y (k+i)) :=
    Islands.rest_of_sup (fun i => P.region y (k+i)) enumTwo.surjective
  rw [h,left_tail,preimage_univ,univ_inter]

def unchanged : IsoOn ((P.down ⁻¹' leftAfter r.part m) ∩ outside (r.old P m))
    (leftAfter (P.region y) k ∩ outside (remaining y P k)) :=
  (P.trimmed r.iso r.small.out r.send).change (r.old_rest P m).symm (remaining_rest P k y).symm

theorem down_unchanged {z : K}
    (h : z ∈ (P.down ⁻¹' leftAfter r.part m) ∩ outside (r.old P m)) :
    P.down (r.unchanged P m k z) = r.squeeze (P.down z) := by
  rw [r.old_rest] at h
  rw [r.squeeze_out h.1]
  exact P.up_down _ _

def swap (i : ℕ ⊕ ℕ) : IsoOn (r.old P m i) (remaining y P k i) :=
  IsoOn.via (r.old_chart P m i).some (P.chart y (k + enumTwo i))

theorem exchange : ∃ g : IsoOn (P.down ⁻¹' leftAfter r.part m) (leftAfter (P.region y) k),
    ∀ z ∈ P.down ⁻¹' leftAfter r.part m, P.down (g z) = r.squeeze (P.down z) := by
  have hx : P.tip x ∈ P.down ⁻¹' leftAfter r.part m := by
    rw [mem_preimage,P.down_tip]
    exact fun i _ => r.small.out _
  have e : r.unchanged P m k (P.tip x) = P.tip y := by
    change P.up r.iso (P.tip x) = _
    rw [P.up_tip,r.send]
  obtain ⟨g,hg,hw⟩ := (r.old_islands P m).glue (remaining_islands P k y) hx
    (r.old_sub P m) (remaining_sub P k y) (r.unchanged P m k) e (r.swap P m k)
  refine ⟨g,fun z hz => ?_⟩
  by_cases ho : z ∈ outside (r.old P m)
  · rw [hg ⟨hz,ho⟩]
    exact r.down_unchanged P m k ⟨hz,ho⟩
  have hn : ¬∀ i, z ∉ r.old P m i := ho
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  rw [hw i hi,r.down_old _ _ hi]
  exact P.down_mem ((r.swap P m k i).bij.mapsTo hi)

end K.Removal
end BranchSpace

