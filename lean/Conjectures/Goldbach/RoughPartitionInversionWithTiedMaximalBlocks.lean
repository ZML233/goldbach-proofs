import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace RoughPartitionInversion

open Finset

private def P (V : Finset ℕ) : Finset (Finset (Finset ℕ)) :=
  V.powerset.powerset.filter (fun π =>
    ∅ ∉ π ∧ ∀ i ∈ V, (π.filter (fun B => i ∈ B)).card = 1)

private def pweight (σ : Finset (Finset ℕ)) : ℝ :=
  (-1 : ℝ) ^ (σ.card - 1) * (Nat.factorial (σ.card - 1) : ℝ)

private lemma mem_P_iff {V : Finset ℕ} {π : Finset (Finset ℕ)} :
    π ∈ P V ↔ (∀ B ∈ π, B ⊆ V) ∧ ∅ ∉ π ∧ ∀ i ∈ V, (π.filter (fun B => i ∈ B)).card = 1 := by
  simp only [P, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hne, hcard⟩
    refine ⟨fun B hB => Finset.mem_powerset.mp (hsub hB), hne, hcard⟩
  · rintro ⟨hsub, hne, hcard⟩
    refine ⟨fun B hB => Finset.mem_powerset.mpr (hsub B hB), hne, hcard⟩

private lemma P_block_subset {V : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P V) {B : Finset ℕ} (hB : B ∈ π) : B ⊆ V :=
  (mem_P_iff.mp hπ).1 B hB

private lemma P_block_nonempty {V : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P V) {B : Finset ℕ} (hB : B ∈ π) : B.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  rw [h0] at hB
  exact (mem_P_iff.mp hπ).2.1 hB

private lemma P_exists_block {V : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P V) {i : ℕ} (hi : i ∈ V) : ∃ B ∈ π, i ∈ B := by
  have hc := (mem_P_iff.mp hπ).2.2 i hi
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hc
  have hmem : B ∈ π.filter (fun B => i ∈ B) := by rw [hB]; exact Finset.mem_singleton_self B
  exact ⟨B, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩

private lemma P_unique_block {V : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P V) {i : ℕ} {B₁ B₂ : Finset ℕ}
    (hB₁ : B₁ ∈ π) (hi₁ : i ∈ B₁) (hB₂ : B₂ ∈ π) (hi₂ : i ∈ B₂) : B₁ = B₂ := by
  have hiV : i ∈ V := P_block_subset hπ hB₁ hi₁
  have hc := (mem_P_iff.mp hπ).2.2 i hiV
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hc
  have h1 : B₁ ∈ ({B} : Finset (Finset ℕ)) := by
    rw [← hB]; exact Finset.mem_filter.mpr ⟨hB₁, hi₁⟩
  have h2 : B₂ ∈ ({B} : Finset (Finset ℕ)) := by
    rw [← hB]; exact Finset.mem_filter.mpr ⟨hB₂, hi₂⟩
  rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]

private lemma P_disjoint {V : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P V) {B₁ B₂ : Finset ℕ} (hB₁ : B₁ ∈ π) (hB₂ : B₂ ∈ π) (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hne (P_unique_block hπ hB₁ hi₁ hB₂ hi₂)

private lemma P_biUnion {V : Finset ℕ} {π : Finset (Finset ℕ)} (hπ : π ∈ P V) :
    π.biUnion id = V := by
  ext i
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨B, hB, hiB⟩
    exact P_block_subset hπ hB hiB
  · intro hiV
    exact P_exists_block hπ hiV

private lemma P_card_le {V : Finset ℕ} {π : Finset (Finset ℕ)} (hπ : π ∈ P V) :
    π.card ≤ V.card := by
  have hbi := P_biUnion hπ
  have hdisj : Set.PairwiseDisjoint (π : Set (Finset ℕ)) id := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact P_disjoint hπ hB₁ hB₂ hne
  have hc : V.card = ∑ B ∈ π, B.card := by
    rw [← hbi, Finset.card_biUnion hdisj]
    rfl
  rw [hc]
  calc
    π.card = ∑ _B ∈ π, 1 := by simp
    _ ≤ ∑ B ∈ π, B.card := Finset.sum_le_sum fun B hB =>
          Nat.succ_le_of_lt (P_block_nonempty hπ hB).card_pos

private lemma P_nonempty {V : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P V) (hV : V.Nonempty) : π.Nonempty := by
  obtain ⟨i, hi⟩ := hV
  obtain ⟨B, hB, _⟩ := P_exists_block hπ hi
  exact ⟨B, hB⟩

private lemma P_empty : P ∅ = {∅} := by
  ext π
  simp only [mem_P_iff, Finset.mem_singleton, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, and_true]
  constructor
  · rintro ⟨hsub, hne⟩
    refine Finset.eq_empty_of_forall_notMem fun B hB => ?_
    have hB0 : B = ∅ := Finset.subset_empty.mp (hsub B hB)
    rw [hB0] at hB
    exact hne hB
  · rintro rfl
    exact ⟨fun _ h => (Finset.notMem_empty _ h).elim, Finset.notMem_empty _⟩

private lemma P_singleton (a : ℕ) : P {a} = {{{a}}} := by
  ext π
  simp only [mem_P_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hne, hcard⟩
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      have hBsub : B ⊆ {a} := hsub B hB
      rcases Finset.subset_singleton_iff.mp hBsub with rfl | rfl
      · exact (hne hB).elim
      · rfl
    · rintro rfl
      obtain ⟨B₀, hB₀, haB₀⟩ := P_exists_block
        (mem_P_iff.mpr ⟨hsub, hne, fun i hi => hcard i (Finset.mem_singleton.mp hi)⟩)
        (Finset.mem_singleton_self a)
      have hB₀eq : B₀ = {a} := by
        rcases Finset.subset_singleton_iff.mp (hsub B₀ hB₀) with rfl | rfl
        · exact (Finset.notMem_empty _ haB₀).elim
        · rfl
      rwa [← hB₀eq]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro B hB; rw [Finset.mem_singleton.mp hB]
    · simp
    · intro i hi
      subst hi
      rw [Finset.filter_true_of_mem (fun B hB => by
        rw [Finset.mem_singleton.mp hB]; exact Finset.mem_singleton_self i), Finset.card_singleton]

private lemma insert_block_mem_P {A E : Finset ℕ} {ρ : Finset (Finset ℕ)}
    (hEA : E ⊆ A) (hEne : E.Nonempty) (hρ : ρ ∈ P (A \ E)) :
    insert E ρ ∈ P A := by
  rw [mem_P_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hBρ
    · exact hEA
    · exact (P_block_subset hρ hBρ).trans Finset.sdiff_subset
  · intro h0
    rcases Finset.mem_insert.mp h0 with hE0 | h0ρ
    · exact hEne.ne_empty hE0.symm
    · exact (mem_P_iff.mp hρ).2.1 h0ρ
  · intro i hiA
    by_cases hiE : i ∈ E
    · have hfilt : (insert E ρ).filter (fun B => i ∈ B) = {E} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hBρ, hiB⟩
          · rfl
          · exact ((Finset.mem_sdiff.mp (P_block_subset hρ hBρ hiB)).2 hiE).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hiE⟩
      rw [hfilt, Finset.card_singleton]
    · have hiR : i ∈ A \ E := Finset.mem_sdiff.mpr ⟨hiA, hiE⟩
      have hfilt : (insert E ρ).filter (fun B => i ∈ B) = ρ.filter (fun B => i ∈ B) := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hBρ, hiB⟩
          · exact (hiE hiB).elim
          · exact ⟨hBρ, hiB⟩
        · rintro ⟨hBρ, hiB⟩
          exact ⟨Or.inr hBρ, hiB⟩
      rw [hfilt]
      exact (mem_P_iff.mp hρ).2.2 i hiR

private lemma erase_block_mem_P {A E : Finset ℕ} {π : Finset (Finset ℕ)}
    (hπ : π ∈ P A) (hEπ : E ∈ π) :
    π.erase E ∈ P (A \ E) := by
  rw [mem_P_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hBne : B ≠ E := (Finset.mem_erase.mp hB).1
    have hBπ : B ∈ π := (Finset.mem_erase.mp hB).2
    intro i hiB
    refine Finset.mem_sdiff.mpr ⟨P_block_subset hπ hBπ hiB, fun hiE => ?_⟩
    exact hBne (P_unique_block hπ hBπ hiB hEπ hiE)
  · intro h0
    exact (mem_P_iff.mp hπ).2.1 (Finset.mem_erase.mp h0).2
  · intro i hiR
    have hiA : i ∈ A := (Finset.mem_sdiff.mp hiR).1
    have hiE : i ∉ E := (Finset.mem_sdiff.mp hiR).2
    have hfilt : (π.erase E).filter (fun B => i ∈ B) = π.filter (fun B => i ∈ B) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hBπ⟩, hiB⟩; exact ⟨hBπ, hiB⟩
      · rintro ⟨hBπ, hiB⟩
        refine ⟨⟨fun hBE => hiE (hBE ▸ hiB), hBπ⟩, hiB⟩
    rw [hfilt]
    exact (mem_P_iff.mp hπ).2.2 i hiA

private lemma notMem_P_sdiff {A E : Finset ℕ} {ρ : Finset (Finset ℕ)}
    (hEne : E.Nonempty) (hρ : ρ ∈ P (A \ E)) : E ∉ ρ := by
  intro hEρ
  obtain ⟨i, hiE⟩ := hEne
  exact (Finset.mem_sdiff.mp (P_block_subset hρ hEρ hiE)).2 hiE

-- Step 1: Reindex ∑_{R ⊂ A} ∑_{ρ ∈ P R} g (insert (A \ R) ρ) (A \ R) = ∑_{π ∈ P A} ∑_{E ∈ π} g π E
private lemma sum_proper_partitions_eq (A : Finset ℕ) (g : Finset (Finset ℕ) → Finset ℕ → ℝ) :
    ∑ R ∈ A.powerset.erase A, ∑ ρ ∈ P R, g (insert (A \ R) ρ) (A \ R) =
      ∑ π ∈ P A, ∑ E ∈ π, g π E := by
  have h1 :
      ∑ R ∈ A.powerset.erase A, ∑ ρ ∈ P R, g (insert (A \ R) ρ) (A \ R) =
        ∑ E ∈ A.powerset.erase ∅, ∑ ρ ∈ P (A \ E), g (insert E ρ) E := by
    refine Finset.sum_nbij (fun R => A \ R) ?_ ?_ ?_ ?_
    · intro R hR
      have hRne : R ≠ A := (Finset.mem_erase.mp hR).1
      have hRA : R ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hR).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
      intro h0
      exact hRne (Finset.Subset.antisymm hRA (Finset.sdiff_eq_empty_iff_subset.mp h0))
    · intro R₁ hR₁ R₂ hR₂ heq
      have h1A : R₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hR₁).2
      have h2A : R₂ ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hR₂).2
      dsimp only at heq
      rw [← Finset.sdiff_sdiff_eq_self h1A, ← Finset.sdiff_sdiff_eq_self h2A, heq]
    · intro E hE
      have hEne : E ≠ ∅ := (Finset.mem_erase.mp hE).1
      have hEA : E ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hE).2
      refine ⟨A \ E, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩,
        Finset.sdiff_sdiff_eq_self hEA⟩
      intro hEq
      have hsub : A ⊆ A \ E := hEq.symm.subset
      obtain ⟨i, hiE⟩ := Finset.nonempty_iff_ne_empty.mpr hEne
      exact (Finset.mem_sdiff.mp (hsub (hEA hiE))).2 hiE
    · intro R hR
      have hRA : R ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hR).2
      rw [Finset.sdiff_sdiff_eq_self hRA]
  have h2 :
      ∑ E ∈ A.powerset.erase ∅, ∑ ρ ∈ P (A \ E), g (insert E ρ) E =
        ∑ E ∈ A.powerset.erase ∅, ∑ π ∈ P A, if E ∈ π then g π E else 0 := by
    refine Finset.sum_congr rfl fun E hE => ?_
    have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hE).1
    have hEA : E ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hE).2
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun ρ => insert E ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact Finset.mem_filter.mpr ⟨insert_block_mem_P hEA hEne hρ, Finset.mem_insert_self E ρ⟩
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      dsimp only at heq
      have hnot1 : E ∉ ρ₁ := notMem_P_sdiff hEne hρ₁
      have hnot2 : E ∉ ρ₂ := notMem_P_sdiff hEne hρ₂
      have := congrArg (fun s => s.erase E) heq
      simpa only [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    · intro π hπ
      have hπA : π ∈ P A := (Finset.mem_filter.mp hπ).1
      have hEπ : E ∈ π := (Finset.mem_filter.mp hπ).2
      exact ⟨π.erase E, erase_block_mem_P hπA hEπ, Finset.insert_erase hEπ⟩
    · intro _ _; rfl
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [← Finset.sum_filter]
  have hfilt : (A.powerset.erase ∅).filter (fun E => E ∈ π) = π := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨_, hEπ⟩; exact hEπ
    · intro hEπ
      exact ⟨⟨(P_block_nonempty hπ hEπ).ne_empty, P_block_subset hπ hEπ⟩, hEπ⟩
  rw [hfilt]

-- Step 2: Pointwise cancellation of ∑_{σ ∈ P T} (-1)^(σ.card - 1) * (σ.card - 1)! = [T.card = 1]
private lemma sum_P_weight_zero_of_insert {a : ℕ} {T' : Finset ℕ}
    (ha : a ∉ T') (hT' : T'.Nonempty) :
    ∑ σ ∈ P (insert a T'), pweight σ = 0 := by
  classical
  let T := insert a T'
  let Ssing := (P T).filter (fun σ => ({a} : Finset ℕ) ∈ σ)
  let Snonsing := (P T).filter (fun σ => ({a} : Finset ℕ) ∉ σ)
  have hsplit : ∑ σ ∈ P T, pweight σ = (∑ σ ∈ Ssing, pweight σ) + ∑ σ ∈ Snonsing, pweight σ :=
    (Finset.sum_filter_add_sum_filter_not (P T) (fun σ => ({a} : Finset ℕ) ∈ σ) pweight).symm
  have hsing : ∑ σ ∈ Ssing, pweight σ =
      ∑ σ' ∈ P T', (-1 : ℝ) ^ σ'.card * (Nat.factorial σ'.card : ℝ) := by
    symm
    refine Finset.sum_nbij (fun σ' => insert {a} σ') ?_ ?_ ?_ ?_
    · intro σ' hσ'
      have hTeq : T \ {a} = T' := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hx, hne⟩
          · exact (hne rfl).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun h => ha (h ▸ hx)⟩
      have hσ'sdiff : σ' ∈ P (T \ {a}) := hTeq.symm ▸ hσ'
      have haT : ({a} : Finset ℕ) ⊆ T := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a T')
      refine Finset.mem_filter.mpr
        ⟨insert_block_mem_P haT (Finset.singleton_nonempty a) hσ'sdiff, Finset.mem_insert_self _ _⟩
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      dsimp only at heq
      have hnot1 : ({a} : Finset ℕ) ∉ σ₁ := fun h =>
        ha (P_block_subset hσ₁ h (Finset.mem_singleton_self a))
      have hnot2 : ({a} : Finset ℕ) ∉ σ₂ := fun h =>
        ha (P_block_subset hσ₂ h (Finset.mem_singleton_self a))
      have := congrArg (fun s => s.erase {a}) heq
      simpa only [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    · intro σ hσ
      have hσT : σ ∈ P T := (Finset.mem_filter.mp hσ).1
      have haσ : ({a} : Finset ℕ) ∈ σ := (Finset.mem_filter.mp hσ).2
      have hTeq : T \ {a} = T' := by
        ext x; simp [T]; constructor
        · rintro ⟨rfl | hx, hne⟩; exact (hne rfl).elim; exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => ha (h ▸ hx)⟩
      have herase : σ.erase {a} ∈ P T' := hTeq ▸ erase_block_mem_P hσT haσ
      exact ⟨σ.erase {a}, herase, Finset.insert_erase haσ⟩
    · intro σ' hσ'
      have hnot : ({a} : Finset ℕ) ∉ σ' := fun h =>
        ha (P_block_subset hσ' h (Finset.mem_singleton_self a))
      dsimp only [pweight]
      rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
  let φ : Finset (Finset ℕ) → Finset (Finset ℕ) := fun σ => σ.image (fun B => B.erase a)
  have hφ_maps : ∀ σ ∈ Snonsing, φ σ ∈ P T' := by
    intro σ hσ
    have hσT : σ ∈ P T := (Finset.mem_filter.mp hσ).1
    have hnot_sing : ({a} : Finset ℕ) ∉ σ := (Finset.mem_filter.mp hσ).2
    rw [mem_P_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨B, hBσ, rfl⟩ := Finset.mem_image.mp hC
      intro x hx
      have hxne : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxT : x ∈ T := P_block_subset hσT hBσ (Finset.mem_erase.mp hx).2
      rcases Finset.mem_insert.mp hxT with rfl | hxT'
      · exact (hxne rfl).elim
      · exact hxT'
    · intro h0
      obtain ⟨B, hBσ, hBeq⟩ := Finset.mem_image.mp h0
      have hBne : B.Nonempty := P_block_nonempty hσT hBσ
      have hBsub : B ⊆ {a} := by
        intro x hx
        by_contra hxa
        have hne : x ≠ a := fun h => hxa (Finset.mem_singleton.mpr h)
        have : x ∈ B.erase a := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [hBeq] at this
        exact Finset.notMem_empty _ this
      rcases Finset.subset_singleton_iff.mp hBsub with rfl | rfl
      · exact hBne.ne_empty rfl
      · exact hnot_sing hBσ
    · intro i hiT'
      have hiT : i ∈ T := Finset.mem_insert_of_mem hiT'
      have hia : i ≠ a := fun h => ha (h ▸ hiT')
      obtain ⟨B₀, hB₀σ, hiB₀⟩ := P_exists_block hσT hiT
      have hfilt : (φ σ).filter (fun C => i ∈ C) = {B₀.erase a} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_singleton, φ, Finset.mem_image]
        constructor
        · rintro ⟨⟨B, hBσ, rfl⟩, hiBer⟩
          have hiB : i ∈ B := (Finset.mem_erase.mp hiBer).2
          rw [P_unique_block hσT hBσ hiB hB₀σ hiB₀]
        · rintro rfl
          exact ⟨⟨B₀, hB₀σ, rfl⟩, Finset.mem_erase.mpr ⟨hia, hiB₀⟩⟩
      rw [hfilt, Finset.card_singleton]
  have hnonsing : ∑ σ ∈ Snonsing, pweight σ =
      ∑ σ' ∈ P T', (σ'.card : ℝ) * pweight σ' := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ_maps]
    refine Finset.sum_congr rfl fun σ' hσ' => ?_
    have hfiber : ∑ σ ∈ Snonsing.filter (fun σ => φ σ = σ'), pweight σ =
        ∑ _B ∈ σ', pweight σ' := by
      symm
      refine Finset.sum_nbij (fun B => insert (insert a B) (σ'.erase B)) ?_ ?_ ?_ ?_
      · intro B hBσ'
        have hBsubT' : B ⊆ T' := P_block_subset hσ' hBσ'
        have haB : a ∉ B := fun h => ha (hBsubT' h)
        have hBne : B.Nonempty := P_block_nonempty hσ' hBσ'
        let σ := insert (insert a B) (σ'.erase B)
        have hσP : σ ∈ P T := by
          rw [mem_P_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hCer
            · exact Finset.insert_subset_insert a hBsubT'
            · exact (P_block_subset hσ' (Finset.mem_erase.mp hCer).2).trans
                (Finset.subset_insert a T')
          · intro h0
            rcases Finset.mem_insert.mp h0 with h1 | h2
            · exact (Finset.insert_nonempty a B).ne_empty h1.symm
            · exact (mem_P_iff.mp hσ').2.1 (Finset.mem_erase.mp h2).2
          · intro i hiT
            rcases Finset.mem_insert.mp hiT with hia | hiT'
            · rw [hia]
              have hfilt : σ.filter (fun C => a ∈ C) = {insert a B} := by
                ext C
                simp only [σ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hCer, haC⟩
                  · rfl
                  · exact (ha (P_block_subset hσ' (Finset.mem_erase.mp hCer).2 haC)).elim
                · rintro rfl
                  exact ⟨Or.inl rfl, Finset.mem_insert_self a B⟩
              rw [hfilt, Finset.card_singleton]
            · by_cases hiB : i ∈ B
              · have hfilt : σ.filter (fun C => i ∈ C) = {insert a B} := by
                  ext C
                  simp only [σ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | hCer, hiC⟩
                    · rfl
                    · have hCne : C ≠ B := (Finset.mem_erase.mp hCer).1
                      have hCσ' : C ∈ σ' := (Finset.mem_erase.mp hCer).2
                      exact (hCne (P_unique_block hσ' hCσ' hiC hBσ' hiB)).elim
                  · rintro rfl
                    exact ⟨Or.inl rfl, Finset.mem_insert_of_mem hiB⟩
                rw [hfilt, Finset.card_singleton]
              · have hfilt : σ.filter (fun C => i ∈ C) = σ'.filter (fun C => i ∈ C) := by
                  ext C
                  simp only [σ, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨rfl | ⟨_, hCσ'⟩, hiC⟩
                    · rcases Finset.mem_insert.mp hiC with hia | hiB'
                      · exact (ha (hia ▸ hiT')).elim
                      · exact (hiB hiB').elim
                    · exact ⟨hCσ', hiC⟩
                  · rintro ⟨hCσ', hiC⟩
                    exact ⟨Or.inr ⟨fun hCB => hiB (hCB ▸ hiC), hCσ'⟩, hiC⟩
                rw [hfilt]
                exact (mem_P_iff.mp hσ').2.2 i hiT'
        have hnot_sing : ({a} : Finset ℕ) ∉ σ := by
          intro hsing
          rcases Finset.mem_insert.mp hsing with h1 | h2
          · obtain ⟨b, hbB⟩ := hBne
            have hba : b ∈ ({a} : Finset ℕ) := by
              rw [h1]; exact Finset.mem_insert_of_mem hbB
            exact haB (Finset.mem_singleton.mp hba ▸ hbB)
          · exact ha (P_block_subset hσ' (Finset.mem_erase.mp h2).2 (Finset.mem_singleton_self a))
        have hφeq : φ σ = σ' := by
          ext C
          simp only [φ, σ, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨D, rfl | ⟨_, hDσ'⟩, rfl⟩
            · rwa [Finset.erase_insert haB]
            · have haD : a ∉ D := fun h => ha (P_block_subset hσ' hDσ' h)
              rwa [Finset.erase_eq_of_notMem haD]
          · intro hCσ'
            by_cases hCB : C = B
            · subst hCB
              exact ⟨insert a C, Or.inl rfl, Finset.erase_insert haB⟩
            · have haC : a ∉ C := fun h => ha (P_block_subset hσ' hCσ' h)
              exact ⟨C, Or.inr ⟨hCB, hCσ'⟩, Finset.erase_eq_of_notMem haC⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hσP, hnot_sing⟩, hφeq⟩
      · intro B₁ hB₁ B₂ hB₂ heq
        dsimp only at heq
        have hmem1 : insert a B₁ ∈ insert (insert a B₂) (σ'.erase B₂) := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem1 with h12 | h1er
        · have ha1 : a ∉ B₁ := fun h => ha (P_block_subset hσ' hB₁ h)
          have ha2 : a ∉ B₂ := fun h => ha (P_block_subset hσ' hB₂ h)
          have := congrArg (fun s => s.erase a) h12
          simpa only [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        · exact (ha (P_block_subset hσ' (Finset.mem_erase.mp h1er).2
            (Finset.mem_insert_self a B₁))).elim
      · intro σ hσ
        have hσns : σ ∈ Snonsing := (Finset.mem_filter.mp hσ).1
        have hφeq : φ σ = σ' := (Finset.mem_filter.mp hσ).2
        have hσT : σ ∈ P T := (Finset.mem_filter.mp hσns).1
        obtain ⟨B₀, hB₀σ, haB₀⟩ := P_exists_block hσT (Finset.mem_insert_self a T')
        let B := B₀.erase a
        have hBσ' : B ∈ σ' := by
          rw [← hφeq]; exact Finset.mem_image.mpr ⟨B₀, hB₀σ, rfl⟩
        refine ⟨B, hBσ', ?_⟩
        ext C
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hCB, hCσ'⟩)
          · rwa [Finset.insert_erase haB₀]
          · rw [← hφeq] at hCσ'
            obtain ⟨D, hDσ, hDeq⟩ := Finset.mem_image.mp hCσ'
            have hDne : D ≠ B₀ := fun h => hCB (by rw [← hDeq, h])
            have haD : a ∉ D := fun haD => hDne (P_unique_block hσT hDσ haD hB₀σ haB₀)
            rw [Finset.erase_eq_of_notMem haD] at hDeq
            rwa [← hDeq]
        · intro hCσ
          by_cases hCB₀ : C = B₀
          · left; rw [hCB₀]; exact (Finset.insert_erase haB₀).symm
          · right
            have haC : a ∉ C := fun haC => hCB₀ (P_unique_block hσT hCσ haC hB₀σ haB₀)
            have hCeq : C.erase a = C := Finset.erase_eq_of_notMem haC
            have hCσ' : C ∈ σ' := by
              rw [← hφeq, ← hCeq]; exact Finset.mem_image.mpr ⟨C, hCσ, rfl⟩
            have hCB : C ≠ B := by
              intro hEq
              have hBne : B.Nonempty := P_block_nonempty hσ' hBσ'
              obtain ⟨x, hxB⟩ := hBne
              have hxB₀ : x ∈ B₀ := (Finset.mem_erase.mp hxB).2
              have hxC : x ∈ C := hEq.symm ▸ hxB
              exact hCB₀ (P_unique_block hσT hCσ hxC hB₀σ hxB₀)
            exact ⟨hCB, hCσ'⟩
      · intro B hBσ'
        have hnot : insert a B ∉ σ'.erase B := fun h =>
          ha (P_block_subset hσ' (Finset.mem_erase.mp h).2 (Finset.mem_insert_self a B))
        have hcard : (insert (insert a B) (σ'.erase B)).card = σ'.card := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hBσ']
          have hpos : 1 ≤ σ'.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨B, hBσ'⟩)
          omega
        dsimp only [pweight]
        rw [hcard]
    rw [hfiber, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, hsing, hnonsing, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ' hσ' => ?_
  have hpos : σ'.card ≠ 0 := (P_nonempty hσ' hT').card_pos.ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  dsimp only [pweight]
  rw [hm, Nat.succ_sub_one, Nat.factorial_succ, pow_succ]
  push_cast
  ring

private lemma sum_P_weight (T : Finset ℕ) (hT : T.Nonempty) :
    ∑ σ ∈ P T, pweight σ = if T.card = 1 then 1 else 0 := by
  by_cases h1 : T.card = 1
  · rw [ite_eq_left h1]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [P_singleton, Finset.sum_singleton]
    simp [pweight]
  · rw [ite_eq_right h1]
    obtain ⟨a, haT⟩ := hT
    set T' := T.erase a
    have haT' : a ∉ T' := Finset.notMem_erase a T
    have hT'ne : T'.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem haT]
      have hpos : 1 ≤ T.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, haT⟩)
      omega
    have hTeq : insert a T' = T := Finset.insert_erase haT
    rw [← hTeq]
    exact sum_P_weight_zero_of_insert haT' hT'ne

-- Step 3: Refinement factorization by Finset.induction_on τ
private lemma sum_refinements_eq_prod (τ : Finset (Finset ℕ))
    (hne : ∀ T ∈ τ, T.Nonempty)
    (hdisj : ∀ T₁ ∈ τ, ∀ T₂ ∈ τ, T₁ ≠ T₂ → Disjoint T₁ T₂) :
    ∑ π ∈ (P (τ.biUnion id)).filter (fun π => ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T),
        ∏ T ∈ τ, pweight (π.filter (fun B => B ⊆ T)) =
      ∏ T ∈ τ, ∑ σ ∈ P T, pweight σ := by
  classical
  induction τ using Finset.induction_on with
  | empty =>
      simp only [Finset.biUnion_empty, P_empty, Finset.prod_empty]
      have hfilt : ({∅} : Finset (Finset (Finset ℕ))).filter
          (fun π => ∀ B ∈ π, ∃ T ∈ (∅ : Finset (Finset ℕ)), B ⊆ T) = {∅} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, false_and,
          exists_false, and_iff_left_iff_imp]
        rintro rfl B hB
        exact (Finset.notMem_empty _ hB).elim
      rw [hfilt, Finset.sum_singleton]
  | @insert T₀ τ' hT₀ ih =>
      have hne' : ∀ T ∈ τ', T.Nonempty := fun T hT => hne T (Finset.mem_insert_of_mem hT)
      have hdisj' : ∀ T₁ ∈ τ', ∀ T₂ ∈ τ', T₁ ≠ T₂ → Disjoint T₁ T₂ :=
        fun T₁ h₁ T₂ h₂ => hdisj T₁ (Finset.mem_insert_of_mem h₁) T₂ (Finset.mem_insert_of_mem h₂)
      have hT₀ne : T₀.Nonempty := hne T₀ (Finset.mem_insert_self T₀ τ')
      let V' := τ'.biUnion id
      let V := (insert T₀ τ').biUnion id
      have hVeq : V = T₀ ∪ V' := by
        dsimp only [V, V']
        rw [Finset.biUnion_insert, id_eq]
      have hdisj0 : Disjoint T₀ V' := by
        rw [Finset.disjoint_left]
        intro i hi0 hiV'
        obtain ⟨T, hTτ', hiT⟩ := Finset.mem_biUnion.mp hiV'
        have hTne : T₀ ≠ T := fun h => hT₀ (h ▸ hTτ')
        exact Finset.disjoint_left.mp (hdisj T₀ (Finset.mem_insert_self _ _) T
          (Finset.mem_insert_of_mem hTτ') hTne) hi0 hiT
      let S₁ := P T₀
      let S₂ := (P V').filter (fun π' => ∀ B ∈ π', ∃ T ∈ τ', B ⊆ T)
      let S := (P V).filter (fun π => ∀ B ∈ π, ∃ T ∈ insert T₀ τ', B ⊆ T)
      have hbij :
          ∑ π ∈ S, ∏ T ∈ insert T₀ τ', pweight (π.filter (fun B => B ⊆ T)) =
            ∑ p ∈ S₁ ×ˢ S₂, pweight p.1 * ∏ T ∈ τ', pweight (p.2.filter (fun B => B ⊆ T)) := by
        symm
        refine Finset.sum_nbij (fun p : Finset (Finset ℕ) × Finset (Finset ℕ) => p.1 ∪ p.2)
          ?_ ?_ ?_ ?_
        · intro p hp
          have h1 : p.1 ∈ P T₀ := (Finset.mem_product.mp hp).1
          have h2f := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
          have h2 : p.2 ∈ P V' := h2f.1
          have h2ref := h2f.2
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [mem_P_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro B hB
              rw [hVeq]
              rcases Finset.mem_union.mp hB with hB1 | hB2
              · exact (P_block_subset h1 hB1).trans Finset.subset_union_left
              · exact (P_block_subset h2 hB2).trans Finset.subset_union_right
            · intro h0
              rcases Finset.mem_union.mp h0 with h01 | h02
              · exact (mem_P_iff.mp h1).2.1 h01
              · exact (mem_P_iff.mp h2).2.1 h02
            · intro i hiV
              rw [hVeq] at hiV
              rcases Finset.mem_union.mp hiV with hi0 | hiV'
              · have hfilt : (p.1 ∪ p.2).filter (fun B => i ∈ B) = p.1.filter (fun B => i ∈ B) := by
                  ext B
                  simp only [Finset.mem_filter, Finset.mem_union]
                  constructor
                  · rintro ⟨hB1 | hB2, hiB⟩
                    · exact ⟨hB1, hiB⟩
                    · exact (Finset.disjoint_left.mp hdisj0 hi0 (P_block_subset h2 hB2 hiB)).elim
                  · rintro ⟨hB1, hiB⟩; exact ⟨Or.inl hB1, hiB⟩
                rw [hfilt]; exact (mem_P_iff.mp h1).2.2 i hi0
              · have hfilt : (p.1 ∪ p.2).filter (fun B => i ∈ B) = p.2.filter (fun B => i ∈ B) := by
                  ext B
                  simp only [Finset.mem_filter, Finset.mem_union]
                  constructor
                  · rintro ⟨hB1 | hB2, hiB⟩
                    · exact (Finset.disjoint_left.mp hdisj0 (P_block_subset h1 hB1 hiB) hiV').elim
                    · exact ⟨hB2, hiB⟩
                  · rintro ⟨hB2, hiB⟩; exact ⟨Or.inr hB2, hiB⟩
                rw [hfilt]; exact (mem_P_iff.mp h2).2.2 i hiV'
          · intro B hB
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · exact ⟨T₀, Finset.mem_insert_self T₀ τ', P_block_subset h1 hB1⟩
            · obtain ⟨T, hTτ', hBT⟩ := h2ref B hB2
              exact ⟨T, Finset.mem_insert_of_mem hTτ', hBT⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have h11 : p₁.1 ∈ P T₀ := (Finset.mem_product.mp hp₁).1
          have h12 : p₁.2 ∈ P V' := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).1
          have h21 : p₂.1 ∈ P T₀ := (Finset.mem_product.mp hp₂).1
          have h22 : p₂.2 ∈ P V' := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).1
          have hf1 : ∀ (q₁ q₂ : Finset (Finset ℕ)), q₁ ∈ P T₀ → q₂ ∈ P V' →
              (q₁ ∪ q₂).filter (fun B => B ⊆ T₀) = q₁ := by
            intro q₁ q₂ hq₁ hq₂
            ext B
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hB1 | hB2, hBT0⟩
              · exact hB1
              · obtain ⟨i, hiB⟩ := P_block_nonempty hq₂ hB2
                exact (Finset.disjoint_left.mp hdisj0 (hBT0 hiB) (P_block_subset hq₂ hB2 hiB)).elim
            · intro hB1; exact ⟨Or.inl hB1, P_block_subset hq₁ hB1⟩
          have hf2 : ∀ (q₁ q₂ : Finset (Finset ℕ)), q₁ ∈ P T₀ → q₂ ∈ P V' →
              (q₁ ∪ q₂).filter (fun B => B ⊆ V') = q₂ := by
            intro q₁ q₂ hq₁ hq₂
            ext B
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hB1 | hB2, hBV'⟩
              · obtain ⟨i, hiB⟩ := P_block_nonempty hq₁ hB1
                exact (Finset.disjoint_left.mp hdisj0 (P_block_subset hq₁ hB1 hiB) (hBV' hiB)).elim
              · exact hB2
            · intro hB2; exact ⟨Or.inr hB2, P_block_subset hq₂ hB2⟩
          have heq1 : p₁.1 = p₂.1 := by
            rw [← hf1 p₁.1 p₁.2 h11 h12, ← hf1 p₂.1 p₂.2 h21 h22, heq]
          have heq2 : p₁.2 = p₂.2 := by
            rw [← hf2 p₁.1 p₁.2 h11 h12, ← hf2 p₂.1 p₂.2 h21 h22, heq]
          exact Prod.ext heq1 heq2
        · intro π hπ
          have hπV : π ∈ P V := (Finset.mem_filter.mp hπ).1
          have hπref := (Finset.mem_filter.mp hπ).2
          let σ := π.filter (fun B => B ⊆ T₀)
          let π' := π.filter (fun B => B ⊆ V')
          have hσ : σ ∈ P T₀ := by
            rw [mem_P_iff]
            refine ⟨fun B hB => (Finset.mem_filter.mp hB).2,
              fun h0 => (mem_P_iff.mp hπV).2.1 (Finset.mem_filter.mp h0).1, ?_⟩
            intro i hi0
            have hiV : i ∈ V := hVeq ▸ Finset.mem_union_left V' hi0
            have hfilt : σ.filter (fun B => i ∈ B) = π.filter (fun B => i ∈ B) := by
              ext B
              simp only [σ, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hBπ, _⟩, hiB⟩; exact ⟨hBπ, hiB⟩
              · rintro ⟨hBπ, hiB⟩
                refine ⟨⟨hBπ, ?_⟩, hiB⟩
                obtain ⟨T, hTmem, hBT⟩ := hπref B hBπ
                rcases Finset.mem_insert.mp hTmem with rfl | hTτ'
                · exact hBT
                · have hiV' : i ∈ V' := Finset.mem_biUnion.mpr ⟨T, hTτ', hBT hiB⟩
                  exact (Finset.disjoint_left.mp hdisj0 hi0 hiV').elim
            rw [hfilt]; exact (mem_P_iff.mp hπV).2.2 i hiV
          have hπ' : π' ∈ S₂ := by
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rw [mem_P_iff]
              refine ⟨fun B hB => (Finset.mem_filter.mp hB).2,
                fun h0 => (mem_P_iff.mp hπV).2.1 (Finset.mem_filter.mp h0).1, ?_⟩
              intro i hiV'
              have hiV : i ∈ V := hVeq ▸ Finset.mem_union_right T₀ hiV'
              have hfilt : π'.filter (fun B => i ∈ B) = π.filter (fun B => i ∈ B) := by
                ext B
                simp only [π', Finset.mem_filter]
                constructor
                · rintro ⟨⟨hBπ, _⟩, hiB⟩; exact ⟨hBπ, hiB⟩
                · rintro ⟨hBπ, hiB⟩
                  refine ⟨⟨hBπ, ?_⟩, hiB⟩
                  obtain ⟨T, hTmem, hBT⟩ := hπref B hBπ
                  rcases Finset.mem_insert.mp hTmem with rfl | hTτ'
                  · exact (Finset.disjoint_left.mp hdisj0 (hBT hiB) hiV').elim
                  · intro x hxB
                    exact Finset.mem_biUnion.mpr ⟨T, hTτ', hBT hxB⟩
              rw [hfilt]; exact (mem_P_iff.mp hπV).2.2 i hiV
            · intro B hB
              have hBπ : B ∈ π := (Finset.mem_filter.mp hB).1
              have hBV' : B ⊆ V' := (Finset.mem_filter.mp hB).2
              obtain ⟨T, hTmem, hBT⟩ := hπref B hBπ
              rcases Finset.mem_insert.mp hTmem with rfl | hTτ'
              · obtain ⟨i, hiB⟩ := P_block_nonempty hπV hBπ
                exact (Finset.disjoint_left.mp hdisj0 (hBT hiB) (hBV' hiB)).elim
              · exact ⟨T, hTτ', hBT⟩
          refine ⟨(σ, π'), Finset.mem_product.mpr ⟨hσ, hπ'⟩, ?_⟩
          ext B
          simp only [σ, π', Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hBπ, _⟩ | ⟨hBπ, _⟩) <;> exact hBπ
          · intro hBπ
            obtain ⟨T, hTmem, hBT⟩ := hπref B hBπ
            rcases Finset.mem_insert.mp hTmem with rfl | hTτ'
            · exact Or.inl ⟨hBπ, hBT⟩
            · exact Or.inr ⟨hBπ, fun x hxB => Finset.mem_biUnion.mpr ⟨T, hTτ', hBT hxB⟩⟩
        · intro p hp
          have h1 : p.1 ∈ P T₀ := (Finset.mem_product.mp hp).1
          have h2 : p.2 ∈ P V' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
          rw [Finset.prod_insert hT₀]
          congr 1
          · congr 1
            ext B
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · intro hB1; exact ⟨Or.inl hB1, P_block_subset h1 hB1⟩
            · rintro ⟨hB1 | hB2, hBT0⟩
              · exact hB1
              · obtain ⟨i, hiB⟩ := P_block_nonempty h2 hB2
                exact (Finset.disjoint_left.mp hdisj0 (hBT0 hiB) (P_block_subset h2 hB2 hiB)).elim
          · refine Finset.prod_congr rfl fun T hTτ' => ?_
            congr 1
            ext B
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hB2, hBT⟩; exact ⟨Or.inr hB2, hBT⟩
            · rintro ⟨hB1 | hB2, hBT⟩
              · obtain ⟨i, hiB⟩ := P_block_nonempty h1 hB1
                have hiV' : i ∈ V' := Finset.mem_biUnion.mpr ⟨T, hTτ', hBT hiB⟩
                exact (Finset.disjoint_left.mp hdisj0 (P_block_subset h1 hB1 hiB) hiV').elim
              · exact ⟨hB2, hBT⟩
      rw [hbij, Finset.sum_product, Finset.prod_insert hT₀, ← ih hne' hdisj']
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]

private lemma sign_refinement {A : Finset ℕ} {π τ : Finset (Finset ℕ)}
    (hA : A.Nonempty) (hπ : π ∈ P A) (hτ : τ ∈ P A)
    (href : ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T) :
    (-1 : ℝ) ^ (π.card - 1) * (-1 : ℝ) ^ (τ.card - 1) =
      ∏ T ∈ τ, (-1 : ℝ) ^ ((π.filter (fun B => B ⊆ T)).card - 1) := by
  have hdisj : Set.PairwiseDisjoint (τ : Set (Finset ℕ)) (fun T => π.filter (fun B => B ⊆ T)) := by
    intro T₁ hT₁ T₂ hT₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    obtain ⟨i, hiB⟩ := P_block_nonempty hπ (Finset.mem_filter.mp hB₁).1
    exact hne (P_unique_block hτ hT₁ ((Finset.mem_filter.mp hB₁).2 hiB)
      hT₂ ((Finset.mem_filter.mp hB₂).2 hiB))
  have hbiU : τ.biUnion (fun T => π.filter (fun B => B ⊆ T)) = π := by
    ext B
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hBπ, _⟩; exact hBπ
    · intro hBπ
      obtain ⟨T, hTτ, hBT⟩ := href B hBπ
      exact ⟨T, hTτ, hBπ, hBT⟩
  have hcard_sum : π.card = ∑ T ∈ τ, (π.filter (fun B => B ⊆ T)).card := by
    conv_lhs => rw [← hbiU]
    exact Finset.card_biUnion hdisj
  have hge1 : ∀ T ∈ τ, 1 ≤ (π.filter (fun B => B ⊆ T)).card := by
    intro T hTτ
    obtain ⟨i, hiT⟩ := P_block_nonempty hτ hTτ
    obtain ⟨B, hBπ, hiB⟩ := P_exists_block hπ (P_block_subset hτ hTτ hiT)
    obtain ⟨T', hT'τ, hBT'⟩ := href B hBπ
    have hTT' : T' = T := P_unique_block hτ hT'τ (hBT' hiB) hTτ hiT
    rw [hTT'] at hBT'
    exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBπ, hBT'⟩⟩
  have hτge1 : 1 ≤ τ.card := (P_nonempty hτ hA).card_pos
  have hsub_sum : ∑ T ∈ τ, ((π.filter (fun B => B ⊆ T)).card - 1) + τ.card = π.card := by
    have hsum : ∑ T ∈ τ, ((π.filter (fun B => B ⊆ T)).card - 1 + 1) =
        ∑ T ∈ τ, (π.filter (fun B => B ⊆ T)).card :=
      Finset.sum_congr rfl fun T hT => Nat.sub_add_cancel (hge1 T hT)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [hcard_sum, hsum]
  rw [← pow_add, Finset.prod_pow_eq_pow_sum]
  have hexp : (π.card - 1) + (τ.card - 1) =
      (∑ T ∈ τ, ((π.filter (fun B => B ⊆ T)).card - 1)) + 2 * (τ.card - 1) := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private lemma singleton_partition_mem_P (A : Finset ℕ) :
    A.image (fun i => ({i} : Finset ℕ)) ∈ P A := by
  rw [mem_P_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.singleton_subset_iff.mpr hiA
  · intro h0
    obtain ⟨i, _, hi0⟩ := Finset.mem_image.mp h0
    exact (Finset.singleton_nonempty i).ne_empty hi0
  · intro i hiA
    have hfilt : (A.image (fun j => ({j} : Finset ℕ))).filter (fun B => i ∈ B) = {{i}} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hij⟩
        rw [Finset.mem_singleton.mp hij]
      · rintro rfl
        exact ⟨⟨i, hiA, rfl⟩, Finset.mem_singleton_self i⟩
    rw [hfilt, Finset.card_singleton]

private lemma eq_singleton_partition_iff {A : Finset ℕ} {τ : Finset (Finset ℕ)} (hτ : τ ∈ P A) :
    (∀ T ∈ τ, T.card = 1) ↔ τ = A.image (fun i => ({i} : Finset ℕ)) := by
  constructor
  · intro hall
    ext T
    simp only [Finset.mem_image]
    constructor
    · intro hTτ
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hall T hTτ)
      exact ⟨i, P_block_subset hτ hTτ (Finset.mem_singleton_self i), rfl⟩
    · rintro ⟨i, hiA, rfl⟩
      obtain ⟨B, hBτ, hiB⟩ := P_exists_block hτ hiA
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hall B hBτ)
      have hij : i = j := Finset.mem_singleton.mp hiB
      rwa [hij]
  · rintro rfl T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.card_singleton i

end RoughPartitionInversion

theorem Conjectures.Goldbach.RoughPartitionInversionWithTiedMaximalBlocks : (by
  classical
  exact
    ∀ (A : Finset ℕ) (w : ℕ → ℝ) (F : Finset (Finset ℕ) → ℝ),
    A.Nonempty → (∀ i ∈ A, 0 < w i) →
    let P := fun V : Finset ℕ =>
      V.powerset.powerset.filter (fun π =>
        ∅ ∉ π ∧ ∀ i ∈ V, (π.filter (fun B => i ∈ B)).card = 1)
    let s := fun B : Finset ℕ => ∑ i ∈ B, w i
    let M := fun π : Finset (Finset ℕ) =>
      π.filter (fun B => ∀ T ∈ π, s T ≤ s B)
    let C := fun π : Finset (Finset ℕ) =>
      ∑ τ ∈ (P A).filter (fun τ => ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T),
        (-1 : ℝ)^(τ.card - 1) * F τ *
          ∏ T ∈ τ, (Nat.factorial ((π.filter (fun B => B ⊆ T)).card - 1) : ℝ)
    let U := fun R : Finset ℕ =>
      let E := A \ R
      ∑ ρ ∈ P R,
        let π := insert E ρ
        if E ∈ M π then
          (-1 : ℝ)^(R.card - ρ.card) * C π / ((M π).card : ℝ)
        else 0
    (∑ R ∈ A.powerset.erase A, (-1 : ℝ)^R.card * U R) =
        F (A.image (fun i => ({i} : Finset ℕ))) ∧
    (∀ R ∈ A.powerset.erase A, U R ≠ 0 → ∀ i ∈ R, w i ≤ s (A \ R))) := by
  classical
  intro A w F hA hw P s M C U
  have hPeq : P = RoughPartitionInversion.P := rfl
  constructor
  · -- Goal 1: Partition inversion identity
    have hstep1 :
        (∑ R ∈ A.powerset.erase A, (-1 : ℝ) ^ R.card * U R) =
          ∑ π ∈ P A, (-1 : ℝ) ^ (π.card - 1) * C π := by
      let g : Finset (Finset ℕ) → Finset ℕ → ℝ := fun π E =>
        if E ∈ M π then (-1 : ℝ) ^ (π.card - 1) * C π / ((M π).card : ℝ) else 0
      have hlhs :
          (∑ R ∈ A.powerset.erase A, (-1 : ℝ) ^ R.card * U R) =
            ∑ R ∈ A.powerset.erase A, ∑ ρ ∈ P R, g (insert (A \ R) ρ) (A \ R) := by
        refine Finset.sum_congr rfl fun R hR => ?_
        dsimp only [U]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hRA : R ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hR).2
        have hRne : R ≠ A := (Finset.mem_erase.mp hR).1
        have hEne : (A \ R).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          exact hRne (Finset.Subset.antisymm hRA (Finset.sdiff_eq_empty_iff_subset.mp h0))
        have hρ_le : ρ.card ≤ R.card := RoughPartitionInversion.P_card_le hρ
        have hnot : A \ R ∉ ρ := by
          have hρ' : ρ ∈ RoughPartitionInversion.P (A \ (A \ R)) := by
            rwa [Finset.sdiff_sdiff_eq_self hRA]
          exact RoughPartitionInversion.notMem_P_sdiff hEne hρ'
        have hcard : (insert (A \ R) ρ).card - 1 = ρ.card := by
          rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
        have hsign : (-1 : ℝ) ^ R.card * (-1 : ℝ) ^ (R.card - ρ.card) =
            (-1 : ℝ) ^ ((insert (A \ R) ρ).card - 1) := by
          rw [hcard, ← pow_add]
          have hexp : R.card + (R.card - ρ.card) = ρ.card + 2 * (R.card - ρ.card) := by omega
          rw [hexp, pow_add, pow_mul]
          norm_num
        dsimp only [g]
        by_cases hmem : A \ R ∈ M (insert (A \ R) ρ)
        · rw [ite_eq_left hmem, ite_eq_left hmem]
          rw [mul_div_assoc', ← mul_assoc, hsign]
        · rw [ite_eq_right hmem, ite_eq_right hmem, mul_zero]
      rw [hlhs, hPeq, RoughPartitionInversion.sum_proper_partitions_eq A g]
      refine Finset.sum_congr rfl fun π hπ => ?_
      dsimp only [g]
      rw [← Finset.sum_filter]
      have hMsub : π.filter (fun E => E ∈ M π) = M π := by
        ext E
        simp only [M, Finset.mem_filter]
        constructor
        · rintro ⟨_, hE⟩; exact hE
        · intro hE; exact ⟨hE.1, hE⟩
      rw [hMsub, Finset.sum_const, nsmul_eq_mul]
      have hπne : π.Nonempty := RoughPartitionInversion.P_nonempty hπ hA
      obtain ⟨Bmax, hBmaxπ, hBmax⟩ := Finset.exists_max_image π s hπne
      have hMne : (M π).Nonempty := ⟨Bmax, Finset.mem_filter.mpr ⟨hBmaxπ, hBmax⟩⟩
      have hMcard_ne : ((M π).card : ℝ) ≠ 0 := by
        exact_mod_cast hMne.card_pos.ne'
      field_simp [hMcard_ne]
    rw [hstep1]
    have hstep2 :
        (∑ π ∈ P A, (-1 : ℝ) ^ (π.card - 1) * C π) =
          ∑ τ ∈ P A, F τ *
            ∑ π ∈ (P A).filter (fun π => ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T),
              ∏ T ∈ τ, RoughPartitionInversion.pweight (π.filter (fun B => B ⊆ T)) := by
      have h1 :
          (∑ π ∈ P A, (-1 : ℝ) ^ (π.card - 1) * C π) =
            ∑ π ∈ P A, ∑ τ ∈ P A,
              if (∀ B ∈ π, ∃ T ∈ τ, B ⊆ T) then
                (-1 : ℝ) ^ (π.card - 1) * ((-1 : ℝ) ^ (τ.card - 1) * F τ *
                  ∏ T ∈ τ, (Nat.factorial ((π.filter (fun B => B ⊆ T)).card - 1) : ℝ))
              else 0 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only [C]
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases h : ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπf => ?_
      have hπ : π ∈ P A := (Finset.mem_filter.mp hπf).1
      have href : ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T := (Finset.mem_filter.mp hπf).2
      have hsign := RoughPartitionInversion.sign_refinement hA hπ hτ href
      dsimp only [RoughPartitionInversion.pweight]
      rw [Finset.prod_mul_distrib, ← hsign]
      ring
    rw [hstep2]
    have hstep3 :
        (∑ τ ∈ P A, F τ *
          ∑ π ∈ (P A).filter (fun π => ∀ B ∈ π, ∃ T ∈ τ, B ⊆ T),
            ∏ T ∈ τ, RoughPartitionInversion.pweight (π.filter (fun B => B ⊆ T))) =
          ∑ τ ∈ P A, if τ = A.image (fun i => ({i} : Finset ℕ)) then F τ else 0 := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hbi : τ.biUnion id = A := RoughPartitionInversion.P_biUnion hτ
      have hne : ∀ T ∈ τ, T.Nonempty := fun T hT => RoughPartitionInversion.P_block_nonempty hτ hT
      have hdisj : ∀ T₁ ∈ τ, ∀ T₂ ∈ τ, T₁ ≠ T₂ → Disjoint T₁ T₂ :=
        fun T₁ h₁ T₂ h₂ => RoughPartitionInversion.P_disjoint hτ h₁ h₂
      have hprod := RoughPartitionInversion.sum_refinements_eq_prod τ hne hdisj
      rw [hbi] at hprod
      rw [hPeq, hprod]
      have hprod_eval :
          (∏ T ∈ τ, ∑ σ ∈ RoughPartitionInversion.P T, RoughPartitionInversion.pweight σ) =
            if τ = A.image (fun i => ({i} : Finset ℕ)) then (1 : ℝ) else 0 := by
        have h1 :
            (∏ T ∈ τ, ∑ σ ∈ RoughPartitionInversion.P T, RoughPartitionInversion.pweight σ) =
              ∏ T ∈ τ, (if T.card = 1 then (1 : ℝ) else 0) :=
          Finset.prod_congr rfl fun T hT =>
            RoughPartitionInversion.sum_P_weight T (hne T hT)
        rw [h1]
        by_cases hall : ∀ T ∈ τ, T.card = 1
        · have heq := (RoughPartitionInversion.eq_singleton_partition_iff hτ).mp hall
          rw [ite_eq_left heq]
          exact Finset.prod_eq_one fun T hT => ite_eq_left (hall T hT)
        · have hne_eq : τ ≠ A.image (fun i => ({i} : Finset ℕ)) :=
            fun h => hall ((RoughPartitionInversion.eq_singleton_partition_iff hτ).mpr h)
          rw [ite_eq_right hne_eq]
          push Not at hall
          obtain ⟨T, hTτ, hTne1⟩ := hall
          exact Finset.prod_eq_zero hTτ (ite_eq_right hTne1)
      rw [hprod_eval]
      by_cases hτeq : τ = A.image (fun i => ({i} : Finset ℕ))
      · rw [ite_eq_left hτeq, ite_eq_left hτeq, mul_one]
      · rw [ite_eq_right hτeq, ite_eq_right hτeq, mul_zero]
    rw [hstep3, Finset.sum_ite_eq']
    exact ite_eq_left (RoughPartitionInversion.singleton_partition_mem_P A)
  · -- Goal 2: Weight upper bound when U R ≠ 0
    intro R hR hUne i hiR
    have hRA : R ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hR).2
    have hex : ∃ ρ ∈ P R, A \ R ∈ M (insert (A \ R) ρ) := by
      by_contra hall
      push Not at hall
      apply hUne
      dsimp only [U]
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      exact ite_eq_right (hall ρ hρ)
    obtain ⟨ρ, hρ, hEmax⟩ := hex
    obtain ⟨B, hBρ, hiB⟩ := RoughPartitionInversion.P_exists_block hρ hiR
    have hBsubA : B ⊆ A := (RoughPartitionInversion.P_block_subset hρ hBρ).trans hRA
    have hwi_le_sB : w i ≤ s B := by
      dsimp only [s]
      exact Finset.single_le_sum (fun j hj => (hw j (hBsubA hj)).le) hiB
    have hsB_le_sE : s B ≤ s (A \ R) :=
      (Finset.mem_filter.mp hEmax).2 B (Finset.mem_insert_of_mem hBρ)
    exact hwi_le_sB.trans hsB_le_sE
