import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Rat.Defs

namespace Conjectures.BrownianBuriedPoints.ExposedTopoReduce

noncomputable section

open Set Topology

/-- Preimage of a preconnected subset of `A` under `Subtype.val : A → ℂ` is preconnected. -/
private lemma isPreconnected_preimage_subtypeVal {A K : Set ℂ} (hK_sub : K ⊆ A)
    (hK : IsPreconnected K) : IsPreconnected (Subtype.val ⁻¹' K : Set A) := by
  intro U V hU hV hcov hneU hneV
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  have hcov' : K ⊆ U' ∪ V' := fun z hz => hcov (show (⟨z, hK_sub hz⟩ : A) ∈ Subtype.val ⁻¹' K from hz)
  obtain ⟨⟨u, huA⟩, huK, huU⟩ := hneU
  obtain ⟨⟨v, hvA⟩, hvK, hvV⟩ := hneV
  obtain ⟨z, hzK, hzU, hzV⟩ := hK U' V' hU' hV' hcov' ⟨u, huK, huU⟩ ⟨v, hvK, hvV⟩
  exact ⟨⟨z, hK_sub hzK⟩, hzK, hzU, hzV⟩

/-- Compactness of a connected component in a compact subset of `ℂ`. -/
lemma isCompact_connectedComponentIn {A : Set ℂ} (hA : IsCompact A) {x : ℂ} (hx : x ∈ A) :
    IsCompact (connectedComponentIn A x) := by
  have hcl_sub : IsClosed (Subtype.val ⁻¹' connectedComponentIn A x : Set A) := by
    have heq : (Subtype.val ⁻¹' connectedComponentIn A x : Set A) =
        connectedComponent (⟨x, hx⟩ : A) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage]
      constructor
      · intro hmem
        have hconn : IsConnected (connectedComponentIn A x) :=
          isConnected_connectedComponentIn_iff.mpr hx
        have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn A x : Set A) :=
          isPreconnected_preimage_subtypeVal (connectedComponentIn_subset A x) hconn.isPreconnected
        exact hpre.subset_connectedComponent (mem_connectedComponentIn hx) hmem
      · intro hmem
        have hconn : IsConnected (Subtype.val '' connectedComponent (⟨x, hx⟩ : A)) :=
          isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
        have hsub : Subtype.val '' connectedComponent (⟨x, hx⟩ : A) ⊆ A := by
          rintro _ ⟨⟨z, hz⟩, _, rfl⟩; exact hz
        exact hconn.isPreconnected.subset_connectedComponentIn
          ⟨⟨x, hx⟩, mem_connectedComponent, rfl⟩ hsub ⟨⟨y, hy⟩, hmem, rfl⟩
    rw [heq]
    exact isClosed_connectedComponent
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hcomp_sub : IsCompact (Subtype.val ⁻¹' connectedComponentIn A x : Set A) :=
    hcl_sub.isCompact
  have himg : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn A x : Set A) =
      connectedComponentIn A x := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨connectedComponentIn_subset A x hz, hz⟩⟩
  rw [← himg]
  exact hcomp_sub.image continuous_subtype_val

/-- Boundary Bumping Theorem in a closed ball for compact connected subsets of `ℂ`. -/
lemma boundary_bumping_closedBall {C : Set ℂ} (hC_comp : IsCompact C) (hC_conn : IsConnected C)
    {x₀ y₀ : ℂ} (hx₀ : x₀ ∈ C) (hy₀ : y₀ ∈ C) {r : ℝ} (hr : 0 < r) (hry : r < dist x₀ y₀) :
    let K' := connectedComponentIn (C ∩ Metric.closedBall x₀ r) x₀
    K' ⊆ C ∩ Metric.closedBall x₀ r ∧ IsCompact K' ∧ IsConnected K' ∧
      x₀ ∈ K' ∧ ∃ z ∈ K', dist z x₀ = r := by
  set A : Set ℂ := C ∩ Metric.closedBall x₀ r
  set K' : Set ℂ := connectedComponentIn A x₀
  have hx₀A : x₀ ∈ A := ⟨hx₀, Metric.mem_closedBall_self hr.le⟩
  have hA_comp : IsCompact A := hC_comp.inter_right Metric.isClosed_closedBall
  have hK'_sub : K' ⊆ A := connectedComponentIn_subset A x₀
  have hK'_comp : IsCompact K' := isCompact_connectedComponentIn hA_comp hx₀A
  have hK'_conn : IsConnected K' := isConnected_connectedComponentIn_iff.mpr hx₀A
  have hx₀K' : x₀ ∈ K' := mem_connectedComponentIn hx₀A
  refine ⟨hK'_sub, hK'_comp, hK'_conn, hx₀K', ?_⟩
  by_contra hno
  push Not at hno
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  set x₀A : A := ⟨x₀, hx₀A⟩
  have hcc_eq : (Subtype.val ⁻¹' K' : Set A) = connectedComponent x₀A := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage]
    constructor
    · intro hmem
      have hpre : IsPreconnected (Subtype.val ⁻¹' K' : Set A) :=
        isPreconnected_preimage_subtypeVal hK'_sub hK'_conn.isPreconnected
      exact hpre.subset_connectedComponent hx₀K' hmem
    · intro hmem
      have hconn : IsConnected (Subtype.val '' connectedComponent x₀A) :=
        isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
      have hsub : Subtype.val '' connectedComponent x₀A ⊆ A := by
        rintro _ ⟨⟨z, hz⟩, _, rfl⟩; exact hz
      exact hconn.isPreconnected.subset_connectedComponentIn
        ⟨x₀A, mem_connectedComponent, rfl⟩ hsub ⟨⟨y, hy⟩, hmem, rfl⟩
  set F : Set A := {p : A | dist p.1 x₀ = r}
  have hF_closed : IsClosed F :=
    isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const
  have hF_comp : IsCompact F := hF_closed.isCompact
  have hdisj : Disjoint F (⋂ s : {s : Set A // IsClopen s ∧ x₀A ∈ s}, s.1) := by
    rw [← connectedComponent_eq_iInter_isClopen x₀A, ← hcc_eq, Set.disjoint_left]
    intro p hpF hpK
    exact hno p.1 hpK hpF
  have H1 := hF_comp.inter_iInter_nonempty
    (fun s : {s : Set A // IsClopen s ∧ x₀A ∈ s} => s.1) (fun s => s.2.1.1)
  rw [← not_disjoint_iff_nonempty_inter, imp_not_comm, not_forall] at H1
  obtain ⟨si, H2⟩ := H1 hdisj
  set WA : Set A := ⋂ U ∈ si, U.1
  have hWA_clopen : IsClopen WA := isClopen_biInter_finset fun s _ => s.2.1
  have hx₀_WA : x₀A ∈ WA := mem_iInter₂.mpr fun s _ => s.2.2
  have hF_disj_WA : Disjoint F WA := by
    rwa [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  set W : Set ℂ := Subtype.val '' WA
  have hW_sub_ball : W ⊆ Metric.ball x₀ r := by
    rintro _ ⟨p, hpWA, rfl⟩
    have hle : dist p.1 x₀ ≤ r := Metric.mem_closedBall.mp p.2.2
    have hne : dist p.1 x₀ ≠ r := fun heq => Set.disjoint_left.mp hF_disj_WA heq hpWA
    exact lt_of_le_of_ne hle hne
  have hW_closed : IsClosed W := (hWA_clopen.1.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U_open, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hWA_clopen.2
  set G₁ : Set ℂ := Metric.ball x₀ r ∩ U_open
  set G₂ : Set ℂ := Wᶜ
  have hG₁_open : IsOpen G₁ := Metric.isOpen_ball.inter hU_open
  have hG₂_open : IsOpen G₂ := hW_closed.isOpen_compl
  have hCG₁_eq_W : C ∩ G₁ = W := by
    ext z
    constructor
    · rintro ⟨hzC, hzB, hzU⟩
      have hzA : z ∈ A := ⟨hzC, Metric.ball_subset_closedBall hzB⟩
      have hzWA : (⟨z, hzA⟩ : A) ∈ WA := by
        rw [← hU_eq]; exact hzU
      exact ⟨⟨z, hzA⟩, hzWA, rfl⟩
    · rintro ⟨p, hpWA, rfl⟩
      have hpU : p.1 ∈ U_open := by
        have hp' : p ∈ Subtype.val ⁻¹' U_open := by rwa [hU_eq]
        exact hp'
      exact ⟨p.2.1, hW_sub_ball ⟨p, hpWA, rfl⟩, hpU⟩
  have hcov : C ⊆ G₁ ∪ G₂ := fun z hz => by
    by_cases hzW : z ∈ W
    · left
      have hzCG : z ∈ C ∩ G₁ := by rwa [hCG₁_eq_W]
      exact hzCG.2
    · exact Or.inr hzW
  have hne₁ : (C ∩ G₁).Nonempty := by
    rw [hCG₁_eq_W]
    exact ⟨x₀, x₀A, hx₀_WA, rfl⟩
  have hne₂ : (C ∩ G₂).Nonempty := by
    refine ⟨y₀, hy₀, fun hyW => ?_⟩
    have hyB : dist y₀ x₀ < r := hW_sub_ball hyW
    rw [dist_comm] at hyB
    linarith
  obtain ⟨z, hzC, hzG₁, hzG₂⟩ := hC_conn.isPreconnected G₁ G₂ hG₁_open hG₂_open hcov hne₁ hne₂
  have hzW : z ∈ W := by rw [← hCG₁_eq_W]; exact ⟨hzC, hzG₁⟩
  exact hzG₂ hzW

/-- A finite subset of a connected non-singleton subset of `ℂ` has empty interior in the subtype. -/
lemma empty_interior_finite_in_connected {C E : Set ℂ} (hC_conn : IsConnected C)
    (hC_not_sub : ¬ C.Subsingleton) (hE_fin : E.Finite) :
    interior (Subtype.val ⁻¹' E : Set C) = ∅ := by
  by_contra hne
  obtain ⟨p, hp_int⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hp_mem : p ∈ (Subtype.val ⁻¹' E : Set C) := interior_subset hp_int
  have hopen_int : IsOpen (interior (Subtype.val ⁻¹' E : Set C)) := isOpen_interior
  have hfin_int : (interior (Subtype.val ⁻¹' E : Set C)).Finite :=
    (hE_fin.preimage Subtype.val_injective.injOn).subset interior_subset
  have hopen_sing : IsOpen ({p} : Set C) := by
    have hdiff_fin : (interior (Subtype.val ⁻¹' E : Set C) \ {p}).Finite := hfin_int.sdiff
    have heq : ({p} : Set C) =
        interior (Subtype.val ⁻¹' E : Set C) ∩ (interior (Subtype.val ⁻¹' E : Set C) \ {p})ᶜ := by
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff,
        not_and, not_not]
      constructor
      · rintro rfl; exact ⟨hp_int, fun _ => rfl⟩
      · rintro ⟨hq, hqp⟩; exact hqp hq
    rw [heq]
    exact hopen_int.inter hdiff_fin.isClosed.isOpen_compl
  have hclopen_sing : IsClopen ({p} : Set C) := ⟨isClosed_singleton, hopen_sing⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC_conn
  have huniv : ({p} : Set C) = Set.univ :=
    hclopen_sing.eq_univ (Set.singleton_nonempty p)
  apply hC_not_sub
  intro x hx y hy
  have hx' : (⟨x, hx⟩ : C) ∈ ({p} : Set C) := by rw [huniv]; trivial
  have hy' : (⟨y, hy⟩ : C) ∈ ({p} : Set C) := by rw [huniv]; trivial
  rw [Set.mem_singleton_iff] at hx' hy'
  have hxy : (⟨x, hx⟩ : C) = ⟨y, hy⟩ := hx'.trans hy'.symm
  exact congrArg Subtype.val hxy

/-- Baire + Boundary Bumping: if a nondegenerate continuum `C ⊆ ℂ` is covered by a finite set `E`
and a countable family of closed sets `F i`, then some `F i` contains a nondegenerate sub-continuum
of `C`. -/
lemma exists_subcontinuum_of_countable_closed_cover {ι : Type*} [Countable ι]
    {C E : Set ℂ} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_not_sub : ¬ C.Subsingleton)
    (hE_fin : E.Finite) {F : ι → Set ℂ} (hF_closed : ∀ i, IsClosed (F i))
    (hcov : C ⊆ E ∪ ⋃ i, F i) :
    ∃ i : ι, ∃ C' : Set ℂ, C' ⊆ C ∩ F i ∧ IsCompact C' ∧ IsConnected C' ∧ ¬ C'.Subsingleton := by
  have : Nonempty C := hC_conn.nonempty.to_subtype
  have : CompleteSpace C := hC_comp.isComplete.completeSpace_coe
  let g : Option ι → Set C := fun o =>
    match o with
    | none => Subtype.val ⁻¹' E
    | some i => Subtype.val ⁻¹' F i
  have hg_closed : ∀ o, IsClosed (g o) := fun o => by
    cases o with
    | none => exact hE_fin.isClosed.preimage continuous_subtype_val
    | some i => exact (hF_closed i).preimage continuous_subtype_val
  have hg_cov : ⋃ o, g o = Set.univ := by
    ext ⟨z, hzC⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hcov hzC with hzE | hzU
    · exact ⟨none, hzE⟩
    · rcases Set.mem_iUnion.mp hzU with ⟨i, hzi⟩
      exact ⟨some i, hzi⟩
  obtain ⟨o, ho_int⟩ := nonempty_interior_of_iUnion_of_closed hg_closed hg_cov
  cases o with
  | none =>
    rw [empty_interior_finite_in_connected hC_conn hC_not_sub hE_fin] at ho_int
    exact (Set.not_nonempty_empty ho_int).elim
  | some i =>
    obtain ⟨⟨x₀, hx₀C⟩, hx₀_int⟩ := ho_int
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := g (some i)))
    have hx₀U : x₀ ∈ U := by
      have : (⟨x₀, hx₀C⟩ : C) ∈ Subtype.val ⁻¹' U := by rwa [hU_eq]
      exact this
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
    have hex_ne : ∃ y₀ ∈ C, y₀ ≠ x₀ := by
      by_contra hall; push Not at hall
      exact hC_not_sub fun a ha b hb => (hall a ha).trans (hall b hb).symm
    obtain ⟨y₀, hy₀C, hy₀_ne⟩ := hex_ne
    have hdist_pos : 0 < dist x₀ y₀ := dist_pos.mpr hy₀_ne.symm
    set r : ℝ := min (r₁ / 2) (dist x₀ y₀ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁) (half_pos hdist_pos)
    have hry : r < dist x₀ y₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hdist_pos)
    have hr_lt_r₁ : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)
    obtain ⟨hK'_sub, hK'_comp, hK'_conn, hx₀K', z, hzK', hzx₀⟩ :=
      boundary_bumping_closedBall hC_comp hC_conn hx₀C hy₀C hr_pos hry
    refine ⟨i, connectedComponentIn (C ∩ Metric.closedBall x₀ r) x₀, ?_, hK'_comp, hK'_conn, ?_⟩
    · intro w hw
      have hwA := hK'_sub hw
      have hwU : w ∈ U := hball₁ (lt_of_le_of_lt (Metric.mem_closedBall.mp hwA.2) hr_lt_r₁)
      have hw_int : (⟨w, hwA.1⟩ : C) ∈ interior (g (some i)) := by
        rw [← hU_eq]; exact hwU
      have hwF : (⟨w, hwA.1⟩ : C) ∈ g (some i) := interior_subset hw_int
      exact ⟨hwA.1, hwF⟩
    · intro hsub
      have heq : z = x₀ := hsub hzK' hx₀K'
      rw [heq, dist_self] at hzx₀
      linarith

/-- Complementary boundary operator `K`. -/
def Kset (S : Set ℂ) : Set ℂ :=
  S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}

/-- Every exposed point of `S` remains exposed in any compact subset `S₀ ⊆ S` containing it. -/
lemma mem_sdiff_Kset_of_subset {S₀ S : Set ℂ} (hsub : S₀ ⊆ S) {x : ℂ}
    (hx₀ : x ∈ S₀) (hx : x ∈ S \ Kset S) :
    x ∈ S₀ \ Kset S₀ := by
  have hx_exp : ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y) := by
    by_contra h
    exact hx.2 ⟨hx.1, h⟩
  rcases hx_exp with ⟨y, hyS, hx_fr⟩
  have hyS₀ : y ∉ S₀ := fun h => hyS (hsub h)
  have hcomp_sub : connectedComponentIn Sᶜ y ⊆ connectedComponentIn S₀ᶜ y := by
    have hconn : IsConnected (connectedComponentIn Sᶜ y) :=
      isConnected_connectedComponentIn_iff.mpr hyS
    exact hconn.isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hyS) ((connectedComponentIn_subset Sᶜ y).trans (Set.compl_subset_compl.mpr hsub))
  have hx_cl : x ∈ closure (connectedComponentIn S₀ᶜ y) :=
    closure_mono hcomp_sub hx_fr.1
  have hx_not_int : x ∉ interior (connectedComponentIn S₀ᶜ y) := fun h =>
    (connectedComponentIn_subset S₀ᶜ y (interior_subset h)) hx₀
  exact ⟨hx₀, fun hK => hK.2 ⟨y, hyS₀, hx_cl, hx_not_int⟩⟩

/-- Baire reduction from an arbitrary real interval `[a, b]` to a rational subinterval `[p, q]`. -/
lemma exposed_reduce_to_rat_interval {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a < b) {C : Set ℂ}
    (hC_sub : C ⊆ (γ '' Set.Icc a b) \ Kset (γ '' Set.Icc a b))
    (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_not_sub : ¬ C.Subsingleton) :
    ∃ (p q : ℚ), (0 : ℚ) ≤ p ∧ p < q ∧
      ∃ C₁ : Set ℂ, C₁ ⊆ C ∧
        C₁ ⊆ (γ '' Set.Icc (p : ℝ) (q : ℝ)) \ Kset (γ '' Set.Icc (p : ℝ) (q : ℝ)) ∧
        IsCompact C₁ ∧ IsConnected C₁ ∧ ¬ C₁.Subsingleton := by
  let ι := {pq : ℚ × ℚ // a < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (pq.2 : ℝ) ∧ (pq.2 : ℝ) < b}
  let F : ι → Set ℂ := fun pq => γ '' Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)
  have hF_closed : ∀ pq : ι, IsClosed (F pq) := fun pq =>
    (isCompact_Icc.image hγ).isClosed
  have hcov : C ⊆ ({γ a, γ b} : Set ℂ) ∪ ⋃ pq : ι, F pq := by
    intro z hzC
    rcases (hC_sub hzC).1 with ⟨t, ⟨hta, htb⟩, rfl⟩
    by_cases h1 : t = a
    · exact Or.inl (Or.inl (h1 ▸ rfl))
    by_cases h2 : t = b
    · exact Or.inl (Or.inr (h2 ▸ rfl))
    have hlt1 : a < t := lt_of_le_of_ne hta (Ne.symm h1)
    have hlt2 : t < b := lt_of_le_of_ne htb h2
    obtain ⟨p, hap, hpt⟩ := exists_rat_btwn hlt1
    obtain ⟨q, htq, hqb⟩ := exists_rat_btwn hlt2
    right
    refine Set.mem_iUnion.mpr ⟨⟨(p, q), hap, hpt.trans htq, hqb⟩, t, ⟨hpt.le, htq.le⟩, rfl⟩
  have hE_fin : ({γ a, γ b} : Set ℂ).Finite :=
    (Set.finite_singleton (γ b)).insert (γ a)
  obtain ⟨⟨⟨p, q⟩, hap, hpq, hqb⟩, C₁, hC₁_sub, hC₁_comp, hC₁_conn, hC₁_not_sub⟩ :=
    exists_subcontinuum_of_countable_closed_cover hC_comp hC_conn hC_not_sub hE_fin hF_closed hcov
  have hp0 : (0 : ℚ) ≤ p := by
    have : (0 : ℝ) ≤ (p : ℝ) := ha.trans hap.le
    exact_mod_cast this
  have hpq' : p < q := by exact_mod_cast hpq
  have hSsub : γ '' Set.Icc (p : ℝ) (q : ℝ) ⊆ γ '' Set.Icc a b :=
    Set.image_mono (Set.Icc_subset_Icc hap.le hqb.le)
  refine ⟨p, q, hp0, hpq', C₁, hC₁_sub.trans Set.inter_subset_left, ?_,
    hC₁_comp, hC₁_conn, hC₁_not_sub⟩
  intro x hxC₁
  exact mem_sdiff_Kset_of_subset hSsub (hC₁_sub hxC₁).2 (hC_sub (hC₁_sub hxC₁).1)

/-- Every connected component of an open subset of `ℂ` is open. -/
lemma isOpen_connectedComponentIn_open {O : Set ℂ} (hO : IsOpen O) (y : ℂ) :
    IsOpen (connectedComponentIn O y) := by
  rw [Metric.isOpen_iff]
  intro w hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO w (connectedComponentIn_subset O y hw)
  refine ⟨r, hr, ?_⟩
  rw [connectedComponentIn_eq hw]
  exact ((convex_ball w r).isConnected ⟨w, Metric.mem_ball_self hr⟩).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hr) hball

/-- Every open nonempty set in `ℂ` contains a rational-coordinate point. -/
lemma exists_rat_complex_mem_open {O : Set ℂ} (hO : IsOpen O) (hO_ne : O.Nonempty) :
    ∃ q : ℚ × ℚ, ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I ∈ O := by
  obtain ⟨z, hz⟩ := hO_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO z hz
  obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show z.re - r / 3 < z.re + r / 3 by linarith)
  obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show z.im - r / 3 < z.im + r / 3 by linarith)
  refine ⟨(q₁, q₂), hball ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq]
  have hre : |(((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).re| < r / 3 := by
    simp [abs_lt]; constructor <;> linarith
  have him : |(((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).im| < r / 3 := by
    simp [abs_lt]; constructor <;> linarith
  have hnorm : ‖((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z‖ ≤
      |(((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).re| +
      |(((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).im| := by
    have hsq : ‖((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z‖ ^ 2 ≤
        (|(((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).re| +
        |(((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_abs (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).re,
        sq_abs (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).im,
        abs_nonneg (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).re,
        abs_nonneg (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).im]
    nlinarith [norm_nonneg (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z),
      abs_nonneg (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).re,
      abs_nonneg (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z).im]
  linarith

/-- Baire reduction to a single complementary component of compact `S`. -/
lemma exposed_reduce_to_single_component {S C : Set ℂ} (hS_comp : IsCompact S)
    (hC_sub : C ⊆ S \ Kset S) (hC_comp : IsCompact C) (hC_conn : IsConnected C)
    (hC_not_sub : ¬ C.Subsingleton) :
    ∃ y : ℂ, y ∉ S ∧ ∃ C' : Set ℂ,
      C' ⊆ C ∧ C' ⊆ S ∩ frontier (connectedComponentIn Sᶜ y) ∧
      IsCompact C' ∧ IsConnected C' ∧ ¬ C'.Subsingleton := by
  let qPt : ℚ × ℚ → ℂ := fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I
  let ι := {q : ℚ × ℚ // qPt q ∉ S}
  let F : ι → Set ℂ := fun q => frontier (connectedComponentIn Sᶜ (qPt q.1))
  have hF_closed : ∀ q : ι, IsClosed (F q) := fun _ => isClosed_frontier
  have hcov : C ⊆ (∅ : Set ℂ) ∪ ⋃ q : ι, F q := by
    intro x hxC
    right
    have hx_exp : ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y) := by
      by_contra h
      exact (hC_sub hxC).2 ⟨(hC_sub hxC).1, h⟩
    rcases hx_exp with ⟨y, hyS, hx_fr⟩
    have hU_open : IsOpen (connectedComponentIn Sᶜ y) :=
      isOpen_connectedComponentIn_open hS_comp.isClosed.isOpen_compl y
    obtain ⟨q, hqU⟩ := exists_rat_complex_mem_open hU_open ⟨y, mem_connectedComponentIn hyS⟩
    have hq_notS : qPt q ∉ S := connectedComponentIn_subset Sᶜ y hqU
    have hcomp_eq : connectedComponentIn Sᶜ (qPt q) = connectedComponentIn Sᶜ y :=
      (connectedComponentIn_eq hqU).symm
    refine Set.mem_iUnion.mpr ⟨⟨q, hq_notS⟩, ?_⟩
    dsimp only [F]
    rwa [hcomp_eq]
  obtain ⟨⟨q, hq_notS⟩, C', hC'_sub, hC'_comp, hC'_conn, hC'_not_sub⟩ :=
    exists_subcontinuum_of_countable_closed_cover hC_comp hC_conn hC_not_sub
      Set.finite_empty hF_closed hcov
  refine ⟨qPt q, hq_notS, C', hC'_sub.trans Set.inter_subset_left, ?_,
    hC'_comp, hC'_conn, hC'_not_sub⟩
  intro x hx
  exact ⟨(hC_sub (hC'_sub hx).1).1, (hC'_sub hx).2⟩

/-- From a nondegenerate sub-continuum `C' ⊆ frontier U`, every point `z ∈ C'` has a point of `U`
at distance at least `Metric.diam C' / 3` (works even when `U` is unbounded!). -/
lemma exists_far_point_in_component {U C' : Set ℂ} (hC'_comp : IsCompact C')
    (hC'_not_sub : ¬ C'.Subsingleton) (hC'_sub : C' ⊆ frontier U) :
    0 < Metric.diam C' ∧ ∀ z ∈ C', ∃ y ∈ U, Metric.diam C' / 3 ≤ dist y z := by
  have hdiam_pos : 0 < Metric.diam C' := by
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ C', ∃ b ∈ C', a ≠ b := by
      by_contra h; push Not at h; exact hC'_not_sub h
    exact lt_of_lt_of_le (dist_pos.mpr hab) (Metric.dist_le_diam_of_mem hC'_comp.isBounded ha hb)
  refine ⟨hdiam_pos, fun z hz => ?_⟩
  have hC'_ne : C'.Nonempty := ⟨z, hz⟩
  have hprod : IsCompact (C' ×ˢ C') := hC'_comp.prod hC'_comp
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmax⟩ := hprod.exists_isMaxOn ⟨(z, z), hz, hz⟩
    (continuous_fst.dist continuous_snd).continuousOn
  have hduv : dist u v = Metric.diam C' := by
    apply le_antisymm (Metric.dist_le_diam_of_mem hC'_comp.isBounded hu hv)
    refine Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => ?_
    exact hmax (show (a, b) ∈ C' ×ˢ C' from ⟨ha, hb⟩)
  have hor : Metric.diam C' / 2 ≤ dist u z ∨ Metric.diam C' / 2 ≤ dist v z := by
    have htri := dist_triangle u z v
    rw [dist_comm z v, hduv] at htri
    by_contra h; push Not at h; linarith
  have hpick : ∃ w ∈ C', Metric.diam C' / 2 ≤ dist w z := by
    rcases hor with h | h
    · exact ⟨u, hu, h⟩
    · exact ⟨v, hv, h⟩
  obtain ⟨w, hwC', hwdist⟩ := hpick
  have hw_cl : w ∈ closure U := (hC'_sub hwC').1
  obtain ⟨y, hyU, hyw⟩ := Metric.mem_closure_iff.mp hw_cl (Metric.diam C' / 6) (by positivity)
  refine ⟨y, hyU, ?_⟩
  have htri := dist_triangle w y z
  linarith

end

end Conjectures.BrownianBuriedPoints.ExposedTopoReduce
