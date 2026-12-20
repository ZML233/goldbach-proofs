import Mathlib

open scoped BigOperators

namespace ProtectedBinsAux

lemma exists_kernel_vec (S : Finset ℕ) (R : Finset (Finset ℕ))
    (h : R.card < S.card ∨
      (R.card = S.card ∧ ∃ w : Finset ℕ → ℚ,
        (∃ A ∈ R, w A ≠ 0) ∧
        ∀ i ∈ S, ∑ A ∈ R, w A * (if i ∈ A then (1 : ℚ) else 0) = 0)) :
    ∃ z : ℕ → ℚ, (∀ i ∉ S, z i = 0) ∧ (∃ i ∈ S, z i ≠ 0) ∧
      ∀ A ∈ R, ∑ i ∈ A, z i = 0 := by
  classical
  let T : (S → ℚ) →ₗ[ℚ] (R → ℚ) :=
    { toFun := fun z A => ∑ i : S, z i * (if (i : ℕ) ∈ (A : Finset ℕ) then (1 : ℚ) else 0)
      map_add' := by
        intro x y
        funext A
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        split_ifs <;> ring
      map_smul' := by
        intro c x
        funext A
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring }
  have hfrS : Module.finrank ℚ (S → ℚ) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hfrR : Module.finrank ℚ (R → ℚ) = R.card := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hker : LinearMap.ker T ≠ ⊥ := by
    rcases h with hlt | ⟨heq, w, hwne, hwrel⟩
    · apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [hfrR, hfrS]
      exact hlt
    · let phi : (R → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun y => ∑ A : R, w A * y A
          map_add' := by
            intro x y
            change (∑ A : R, w A * (x A + y A)) = (∑ A : R, w A * x A) + ∑ A : R, w A * y A
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro A hA
            ring
          map_smul' := by
            intro c x
            change (∑ A : R, w A * (c * x A)) = c * ∑ A : R, w A * x A
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro A hA
            ring }
      have hphi : phi ≠ 0 := by
        intro h0
        obtain ⟨A0, hA0, hw0⟩ := hwne
        have h1 : phi (fun B : R => if (B : Finset ℕ) = A0 then (1 : ℚ) else 0) = 0 := by
          rw [h0]
          rfl
        change (∑ B : R, w B * (if (B : Finset ℕ) = A0 then (1 : ℚ) else 0)) = 0 at h1
        have h2 : (∑ B : R, w B * (if (B : Finset ℕ) = A0 then (1 : ℚ) else 0)) = w A0 := by
          rw [Finset.sum_eq_single (⟨A0, hA0⟩ : R)]
          · simp
          · intro B hB hne
            have : (B : Finset ℕ) ≠ A0 := fun hh => hne (Subtype.ext hh)
            simp [this]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        rw [h2] at h1
        exact hw0 h1
      have hrange : LinearMap.range T ≤ LinearMap.ker phi := by
        rintro y ⟨z, rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ A : R, w A * (∑ i : S, z i * (if (i : ℕ) ∈ (A : Finset ℕ) then (1 : ℚ) else 0))) = 0
        have hswap : (∑ A : R, w A * (∑ i : S, z i * (if (i : ℕ) ∈ (A : Finset ℕ) then (1 : ℚ) else 0)))
            = ∑ i : S, z i * (∑ A : R, w A * (if (i : ℕ) ∈ (A : Finset ℕ) then (1 : ℚ) else 0)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro A hA
          ring
        rw [hswap]
        apply Finset.sum_eq_zero
        intro i hi
        have hconv : (∑ A : R, w (A : Finset ℕ) * (if (i : ℕ) ∈ (A : Finset ℕ) then (1 : ℚ) else 0))
            = ∑ A ∈ R, w A * (if (i : ℕ) ∈ A then (1 : ℚ) else 0) :=
          Finset.sum_coe_sort R (fun A => w A * (if (i : ℕ) ∈ A then (1 : ℚ) else 0))
        rw [hconv, hwrel (i : ℕ) i.2]
        ring
      have hfin_ker_phi : Module.finrank ℚ (LinearMap.ker phi) + 1 = Module.finrank ℚ (R → ℚ) :=
        Module.Dual.finrank_ker_add_one_of_ne_zero hphi
      have hle : Module.finrank ℚ (LinearMap.range T) ≤ Module.finrank ℚ (LinearMap.ker phi) :=
        Submodule.finrank_mono hrange
      have hlt2 : Module.finrank ℚ (LinearMap.range T) < Module.finrank ℚ (S → ℚ) := by
        rw [hfrS, ← heq, ← hfrR]
        omega
      have hrn := T.finrank_range_add_finrank_ker
      have hpos : 0 < Module.finrank ℚ (LinearMap.ker T) := by omega
      exact Submodule.one_le_finrank_iff.mp hpos
  obtain ⟨z, hzmem, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let zext : ℕ → ℚ := fun i => if h : i ∈ S then z ⟨i, h⟩ else 0
  have hz0 : ∀ i ∉ S, zext i = 0 := by
    intro i hi
    simp [zext, hi]
  have hznz : ∃ i ∈ S, zext i ≠ 0 := by
    have h1 : ∃ i : S, z i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hzne (funext fun i => hcon i)
    obtain ⟨i, hi⟩ := h1
    refine ⟨i.1, i.2, ?_⟩
    simpa [zext, i.2] using hi
  have hrow : ∀ A ∈ R, ∑ i ∈ A, zext i = 0 := by
    intro A hA
    have hTz : T z ⟨A, hA⟩ = 0 := by
      have hmem := LinearMap.mem_ker.mp hzmem
      have := congr_fun hmem ⟨A, hA⟩
      simpa using this
    rw [← hTz]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    have hzsub : ∀ i : S, z i = zext (i : ℕ) := by
      intro i
      simp [zext, i.2]
    have step1 : (∑ i : S, z i * (if (i : ℕ) ∈ A then (1 : ℚ) else 0))
        = ∑ i ∈ S, (if i ∈ A then zext i else 0) := by
      rw [← Finset.sum_coe_sort S (fun i => if i ∈ A then zext i else 0)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hzsub i]
      split_ifs <;> ring
    have step2 : (∑ i ∈ S, (if i ∈ A then zext i else 0))
        = ∑ i ∈ S.filter (fun i => i ∈ A), zext i := by
      rw [Finset.sum_filter]
    have hset : S.filter (fun i => i ∈ A) = A.filter (fun i => i ∈ S) := by
      ext i
      simp [and_comm]
    have step3 : (∑ i ∈ A.filter (fun i => i ∈ S), zext i) = ∑ i ∈ A, zext i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i ∈ S
      · simp [h]
      · simp [h, hz0 i h]
    rw [step1, step2, hset, step3]
  exact ⟨zext, hz0, hznz, hrow⟩

lemma blocks_disjoint {E : Finset ℕ} {P : Finset (Finset ℕ)} (hsub : ∀ A ∈ P, A ⊆ E)
    (hpart : ∀ i ∈ E, (P.filter (fun A => i ∈ A)).card = 1) :
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
  intro A hA B hB hAB
  rw [Finset.disjoint_left]
  intro i hiA hiB
  have hiE : i ∈ E := hsub A hA hiA
  have hc := hpart i hiE
  have hsub2 : ({A, B} : Finset (Finset ℕ)) ⊆ P.filter (fun A => i ∈ A) := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hA, hiA⟩
    · exact Finset.mem_filter.mpr ⟨hB, hiB⟩
  have hcard2 : ({A, B} : Finset (Finset ℕ)).card = 2 := by
    rw [Finset.card_pair hAB]
  have hle := Finset.card_le_card hsub2
  omega

lemma blocks_cover {E : Finset ℕ} {P : Finset (Finset ℕ)} (hpart : ∀ i ∈ E, (P.filter (fun A => i ∈ A)).card = 1) :
    ∀ i ∈ E, ∃ A ∈ P, i ∈ A := by
  intro i hi
  have hc := hpart i hi
  have hne : (P.filter (fun A => i ∈ A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hc
    simp at hc
  obtain ⟨A, hA⟩ := hne
  exact ⟨A, (Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2⟩

lemma blocks_sum_card (E S : Finset ℕ) (P : Finset (Finset ℕ)) (hsub : ∀ A ∈ P, A ⊆ E)
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcov : ∀ i ∈ E, ∃ A ∈ P, i ∈ A)
    (hSE : S ⊆ E) :
    ∑ A ∈ P, (A ∩ S).card = S.card := by
  have hdisj' : (P : Set (Finset ℕ)).PairwiseDisjoint (fun A => A ∩ S) := by
    intro A hA B hB hAB
    exact (hdisj A hA B hB hAB).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj']
  congr 1
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨A, hA, hiA, hiS⟩
    exact hiS
  · intro hiS
    obtain ⟨A, hA, hiA⟩ := hcov i (hSE hiS)
    exact ⟨A, hA, hiA, hiS⟩

lemma F_sum_card (F : Finset (Finset ℕ)) (S : Finset ℕ) :
    ∑ A ∈ F, (A ∩ S).card = ∑ i ∈ S, (F.filter (fun A => i ∈ A)).card := by
  have h1 : ∀ A ∈ F, (A ∩ S).card = ∑ i ∈ S, (if i ∈ A then (1 : ℕ) else 0) := by
    intro A hA
    have : A ∩ S = S.filter (fun i => i ∈ A) := by
      ext i; simp [and_comm]
    rw [this, Finset.card_filter]
  calc ∑ A ∈ F, (A ∩ S).card
      = ∑ A ∈ F, ∑ i ∈ S, (if i ∈ A then (1 : ℕ) else 0) := Finset.sum_congr rfl h1
    _ = ∑ i ∈ S, ∑ A ∈ F, (if i ∈ A then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ i ∈ S, (F.filter (fun A => i ∈ A)).card := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.card_filter]

structure State (E : Finset ℕ) (P F : Finset (Finset ℕ)) (d : ℕ) (x : ℕ → ℚ) (S : Finset ℕ) (v : ℕ → ℚ) : Prop where
  sub : S ⊆ E
  range : ∀ i ∈ E, 0 ≤ v i ∧ v i ≤ 1
  active : ∀ i ∈ S, 0 < v i ∧ v i < 1
  inactive : ∀ i ∈ E, i ∉ S → v i = 0 ∨ v i = 1
  pexact : ∀ A ∈ P, ∑ i ∈ A, v i = ∑ i ∈ A, x i
  fbound : ∀ A ∈ F,
    (2 * (d : ℚ) ≤ ((A ∩ S).card : ℚ) ∧ ∑ i ∈ A, v i = ∑ i ∈ A, x i) ∨
    (∃ R : Finset ℕ, A ∩ S ⊆ R ∧ R ⊆ A ∧ (R.card : ℚ) ≤ 2 * (d : ℚ) - 1 ∧
      ∃ r : ℕ → ℚ, (∀ i ∈ R, 0 < r i ∧ r i < 1) ∧
        ∑ i ∈ A, v i - ∑ i ∈ A, x i = ∑ i ∈ R, (v i - r i))

structure Result (E : Finset ℕ) (P F : Finset (Finset ℕ)) (d : ℕ) (x : ℕ → ℚ) (S : Finset ℕ) (v : ℕ → ℚ)
    (y : ℕ → ℤ) : Prop where
  binary : ∀ i ∈ E, y i = 0 ∨ y i = 1
  agree : ∀ i ∈ E, i ∉ S → (y i : ℚ) = v i
  pexact : ∀ A ∈ P, ∑ i ∈ A, ((y i : ℚ) - x i) = 0
  fbound : ∀ A ∈ F, |∑ i ∈ A, ((y i : ℚ) - x i)| < 2 * (d : ℚ) - 1

lemma state_round (E : Finset ℕ) (P F : Finset (Finset ℕ)) (d : ℕ) (x : ℕ → ℚ)
    (hd : 0 < d) (hsub : ∀ A ∈ P ∪ F, A ⊆ E)
    (hpart : ∀ i ∈ E, (P.filter (fun A => i ∈ A)).card = 1 ∧
      (F.filter (fun A => i ∈ A)).card ≤ d)
    (hint : ∀ A ∈ P, ∃ z : ℤ, ∑ i ∈ A, x i = (z : ℚ))
    (hx01 : ∀ i ∈ E, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : ℕ → ℤ, (∀ i ∈ E, y i = 0 ∨ y i = 1) ∧
      (∀ i ∈ E, (x i = 0 ∨ x i = 1) → (y i : ℚ) = x i) ∧
      (∀ A ∈ P, ∑ i ∈ A, ((y i : ℚ) - x i) = 0) ∧
      (∀ A ∈ F, |∑ i ∈ A, ((y i : ℚ) - x i)| < 2 * (d : ℚ) - 1) := by
  classical
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdQne : (d : ℚ) ≠ 0 := ne_of_gt hdQ
  have hd1Q : (1 : ℚ) ≤ 2 * (d : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hsubP : ∀ A ∈ P, A ⊆ E := fun A hA => hsub A (Finset.mem_union_left F hA)
  have hsubF : ∀ A ∈ F, A ⊆ E := fun A hA => hsub A (Finset.mem_union_right P hA)
  have hPdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B :=
    blocks_disjoint hsubP (fun i hi => (hpart i hi).1)
  have hPcov : ∀ i ∈ E, ∃ A ∈ P, i ∈ A :=
    blocks_cover (fun i hi => (hpart i hi).1)
  let S0 : Finset ℕ := E.filter (fun i => 0 < x i ∧ x i < 1)
  have hinit : State E P F d x S0 x := by
    refine ⟨Finset.filter_subset _ _, hx01, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hiE hiS
      have hnot : ¬ (0 < x i ∧ x i < 1) := by
        intro hcon
        exact hiS (Finset.mem_filter.mpr ⟨hiE, hcon⟩)
      have h0 := hx01 i hiE
      by_cases hz : x i = 0
      · left; exact hz
      · right
        have hpos : 0 < x i := lt_of_le_of_ne h0.1 (Ne.symm hz)
        have hge : 1 ≤ x i := by
          by_contra hlt
          push Not at hlt
          exact hnot ⟨hpos, hlt⟩
        exact le_antisymm h0.2 hge
    · intro A hA
      rfl
    · intro A hA
      by_cases hbig : 2 * d ≤ (A ∩ S0).card
      · left
        exact ⟨by exact_mod_cast hbig, rfl⟩
      · right
        refine ⟨A ∩ S0, fun i hi => hi, Finset.inter_subset_left, ?_, x, ?_, ?_⟩
        · have hlt : (A ∩ S0).card < 2 * d := Nat.lt_of_not_ge hbig
          have hle : (A ∩ S0).card ≤ 2 * d - 1 := by omega
          have hcast : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
            have hd1 : 1 ≤ 2 * d := by omega
            rw [Nat.cast_sub hd1]
            push_cast
            ring
          rw [← hcast]
          exact_mod_cast hle
        · intro i hi
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        · simp
  have main : ∀ n : ℕ, ∀ (S : Finset ℕ) (v : ℕ → ℚ), S.card = n →
      State E P F d x S v → ∃ y : ℕ → ℤ, Result E P F d x S v y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S v hcard hst
      by_cases hSempty : S = ∅
      · subst hSempty
        let y : ℕ → ℤ := fun i => if i ∈ E then (if v i = 1 then (1 : ℤ) else 0) else 0
        have hyv : ∀ i ∈ E, (y i : ℚ) = v i := by
          intro i hiE
          have h0 := hst.inactive i hiE (by simp)
          rcases h0 with h0 | h0 <;> simp [y, hiE, h0]
        refine ⟨y, ?_, ?_, ?_, ?_⟩
        · intro i hiE
          by_cases h1 : v i = 1
          · right; simp [y, hiE, h1]
          · have h0 := hst.inactive i hiE (by simp)
            rcases h0 with h0 | h0
            · left; simp [y, hiE, h0]
            · exact absurd h0 h1
        · intro i hiE hiS
          exact hyv i hiE
        · intro A hA
          have he : ∑ i ∈ A, ((y i : ℚ) - x i) = ∑ i ∈ A, v i - ∑ i ∈ A, x i := by
            rw [Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            exact hyv i (hsubP A hA hi)
          rw [he, hst.pexact A hA, sub_self]
        · intro A hA
          have he : ∑ i ∈ A, ((y i : ℚ) - x i) = ∑ i ∈ A, v i - ∑ i ∈ A, x i := by
            rw [Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            exact hyv i (hsubF A hA hi)
          rcases hst.fbound A hA with hbig | ⟨R, hR1, hR2, hRcard, r, hr, hReq⟩
          · exfalso
            have h0 : (A ∩ (∅ : Finset ℕ)).card = 0 := by simp
            rw [h0] at hbig
            have h2 : 2 * (d : ℚ) ≤ 0 := by simpa using hbig.1
            linarith
          · rw [he, hReq]
            have hterm : ∀ i ∈ R, |v i - r i| < 1 := by
              intro i hi
              have hiA : i ∈ A := hR2 hi
              have hiE : i ∈ E := hsubF A hA hiA
              have hvi := hst.inactive i hiE (by simp)
              have hri := hr i hi
              rcases hvi with hvi | hvi
              · rw [hvi]
                rw [abs_lt]
                constructor <;> linarith [hri.1, hri.2]
              · rw [hvi]
                rw [abs_lt]
                constructor <;> linarith [hri.1, hri.2]
            have h1 : |∑ i ∈ R, (v i - r i)| ≤ ∑ i ∈ R, |v i - r i| :=
              Finset.abs_sum_le_sum_abs _ _
            by_cases hRne : R.Nonempty
            · have h2 : ∑ i ∈ R, |v i - r i| < ∑ i ∈ R, (1 : ℚ) :=
                Finset.sum_lt_sum (fun i hi => le_of_lt (hterm i hi))
                  ⟨hRne.choose, hRne.choose_spec, hterm _ hRne.choose_spec⟩
              have h3 : ∑ i ∈ R, (1 : ℚ) = (R.card : ℚ) := by simp
              linarith
            · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
              rw [hR0]
              simp only [Finset.sum_empty, abs_zero]
              linarith
      · -- step: S nonempty
        let PS : Finset (Finset ℕ) := P.filter (fun A => (A ∩ S).Nonempty)
        let BF : Finset (Finset ℕ) := F.filter (fun A => 2 * d ≤ (A ∩ S).card)
        let Rows : Finset (Finset ℕ) := PS ∪ BF
        have hPSsub : PS ⊆ P := Finset.filter_subset _ _
        have hBFsub : BF ⊆ F := Finset.filter_subset _ _
        have hblocksum : ∑ A ∈ P, (A ∩ S).card = S.card :=
          blocks_sum_card E S P hsubP hPdisj hPcov hst.sub
        have hPS2 : ∀ A ∈ PS, 2 ≤ (A ∩ S).card := by
          intro A hA
          have hne : (A ∩ S).Nonempty := (Finset.mem_filter.mp hA).2
          obtain ⟨i, hi⟩ := hne
          have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
          have hiA : i ∈ A := (Finset.mem_inter.mp hi).1
          have hpos : 0 < (A ∩ S).card := Finset.card_pos.mpr ⟨i, hi⟩
          by_contra hcon
          have hcard1 : (A ∩ S).card = 1 := by omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
          have hjeq : j = i := by
            have hmem : i ∈ ({j} : Finset ℕ) := by rw [← hj]; exact hi
            have hmem2 : i = j := by simpa using hmem
            exact hmem2.symm
          have hAS : A ∩ S = {i} := by rw [hj, hjeq]
          have hiE : i ∈ E := hsubP A (hPSsub hA) hiA
          have hvi := hst.active i hiS
          have hnotS : ∀ j ∈ A.erase i, j ∉ S := by
            intro j hj hjS
            have hjA : j ∈ A := Finset.mem_of_mem_erase hj
            have hmem : j ∈ A ∩ S := Finset.mem_inter.mpr ⟨hjA, hjS⟩
            have hmem' : j ∈ ({i} : Finset ℕ) := by rw [← hAS]; exact hmem
            have hji : j = i := by simpa using hmem'
            exact (Finset.mem_erase.mp hj).1 hji
          have hW : ∃ w : ℤ, (∑ j ∈ A.erase i, v j) = (w : ℚ) := by
            have h1 : ∑ j ∈ A.erase i, v j =
                ∑ j ∈ A.erase i, (if v j = 1 then (1 : ℚ) else 0) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hjE : j ∈ E := hsubP A (hPSsub hA) (Finset.mem_of_mem_erase hj)
              rcases hst.inactive j hjE (hnotS j hj) with h | h <;> simp [h]
            have h2 : ∑ j ∈ A.erase i, (if v j = 1 then (1 : ℚ) else 0) =
                (((A.erase i).filter (fun j => v j = 1)).card : ℚ) := by
              have hc := Finset.card_filter (fun j => v j = 1) (A.erase i)
              have hcast := congr_arg (fun m : ℕ => (m : ℚ)) hc
              push_cast at hcast
              rw [hcast]
            rw [h1, h2]
            exact ⟨(((A.erase i).filter (fun j => v j = 1)).card : ℤ), by simp⟩
          obtain ⟨w, hw⟩ := hW
          obtain ⟨zx, hzx⟩ := hint A (hPSsub hA)
          have hsumv : ∑ j ∈ A, v j = (zx : ℚ) := by
            rw [hst.pexact A (hPSsub hA), hzx]
          have hsplit : ∑ j ∈ A, v j = v i + ∑ j ∈ A.erase i, v j := by
            rw [Finset.add_sum_erase A (fun j => v j) hiA]
          have hvi_int : v i = ((zx - w : ℤ) : ℚ) := by
            have : v i = (zx : ℚ) - ∑ j ∈ A.erase i, v j := by linarith
            rw [this, hw]
            push_cast
            ring
          have h1 : (0 : ℚ) < ((zx - w : ℤ) : ℚ) := by rw [← hvi_int]; exact hvi.1
          have h2 : ((zx - w : ℤ) : ℚ) < 1 := by rw [← hvi_int]; exact hvi.2
          have hz1 : (0 : ℤ) < zx - w := by exact_mod_cast h1
          have hz2 : zx - w < 1 := by exact_mod_cast h2
          omega
        have hPScount : 2 * PS.card ≤ S.card := by
          have h1 : ∑ A ∈ PS, (2 : ℕ) ≤ ∑ A ∈ PS, (A ∩ S).card :=
            Finset.sum_le_sum (fun A hA => hPS2 A hA)
          have h2 : ∑ A ∈ PS, (2 : ℕ) = 2 * PS.card := by
            rw [Finset.sum_const, smul_eq_mul]
            ring
          have h3 : ∑ A ∈ PS, (A ∩ S).card ≤ ∑ A ∈ P, (A ∩ S).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hPSsub (fun A hA _ => Nat.zero_le _)
          omega
        have hFsum_eq : ∑ A ∈ F, (A ∩ S).card =
            ∑ i ∈ S, (F.filter (fun A => i ∈ A)).card := F_sum_card F S
        have hBFcount : 2 * BF.card ≤ S.card := by
          have h1 : ∑ A ∈ BF, (2 * d) ≤ ∑ A ∈ BF, (A ∩ S).card :=
            Finset.sum_le_sum (fun A hA => (Finset.mem_filter.mp hA).2)
          have h2 : ∑ A ∈ BF, (2 * d) = 2 * d * BF.card := by
            rw [Finset.sum_const, smul_eq_mul]
            ring
          have h3 : ∑ A ∈ BF, (A ∩ S).card ≤ ∑ A ∈ F, (A ∩ S).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hBFsub (fun A hA _ => Nat.zero_le _)
          have h4 : ∑ i ∈ S, (F.filter (fun A => i ∈ A)).card ≤ ∑ i ∈ S, d :=
            Finset.sum_le_sum (fun i hi => (hpart i (hst.sub hi)).2)
          have h5 : ∑ i ∈ S, d = d * S.card := by
            rw [Finset.sum_const, smul_eq_mul]
            ring
          have h6 : ∑ A ∈ BF, (A ∩ S).card ≤ d * S.card := by
            rw [hFsum_eq] at h3
            exact h3.trans (h4.trans (le_of_eq h5))
          have h7 : 2 * d * BF.card ≤ d * S.card := by
            rw [← h2]
            exact h1.trans h6
          have h8 : d * (2 * BF.card) ≤ d * S.card := by
            have : d * (2 * BF.card) = 2 * d * BF.card := by ring
            rw [this]; exact h7
          have := Nat.le_of_mul_le_mul_left h8 hd
          exact this
        have hrows_le : Rows.card ≤ S.card := by
          have h1 : Rows.card ≤ PS.card + BF.card := Finset.card_union_le PS BF
          omega
        have hkern : ∃ z : ℕ → ℚ, (∀ i ∉ S, z i = 0) ∧ (∃ i ∈ S, z i ≠ 0) ∧
            ∀ A ∈ Rows, ∑ i ∈ A, z i = 0 := by
          by_cases hlt : Rows.card < S.card
          · exact exists_kernel_vec S Rows (Or.inl hlt)
          · have heq : Rows.card = S.card := by omega
            have hsumcards : PS.card + BF.card = S.card := by
              have h1 : Rows.card ≤ PS.card + BF.card := Finset.card_union_le PS BF
              omega
            have hinter : PS ∩ BF = ∅ := by
              have hc := Finset.card_union_add_card_inter PS BF
              have hrows : (PS ∪ BF).card = S.card := heq
              have h0 : (PS ∩ BF).card = 0 := by omega
              exact Finset.card_eq_zero.mp h0
            have hPSeq : 2 * PS.card = S.card := by omega
            have hBFeq : 2 * BF.card = S.card := by omega
            -- equality of sums on F and BF
            have hFle : ∑ A ∈ F, (A ∩ S).card ≤ d * S.card := by
              calc ∑ A ∈ F, (A ∩ S).card
                  = ∑ i ∈ S, (F.filter (fun A => i ∈ A)).card := F_sum_card F S
                _ ≤ ∑ i ∈ S, d :=
                    Finset.sum_le_sum (fun i hi => (hpart i (hst.sub hi)).2)
                _ = d * S.card := by
                    rw [Finset.sum_const, smul_eq_mul]
                    ring
            have hBFd : ∑ A ∈ BF, (A ∩ S).card = d * S.card := by
              have h1 : ∑ A ∈ BF, (2 * d) ≤ ∑ A ∈ BF, (A ∩ S).card :=
                Finset.sum_le_sum (fun A hA => (Finset.mem_filter.mp hA).2)
              have h2 : ∑ A ∈ BF, (2 * d) = d * S.card := by
                rw [Finset.sum_const, smul_eq_mul]
                have h3 : BF.card * (2 * d) = d * (2 * BF.card) := by ring
                rw [h3, hBFeq]
              have h3 : ∑ A ∈ BF, (A ∩ S).card ≤ ∑ A ∈ F, (A ∩ S).card :=
                Finset.sum_le_sum_of_subset_of_nonneg hBFsub (fun A hA _ => Nat.zero_le _)
              exact le_antisymm (h3.trans hFle) (h2 ▸ h1)
            have hBFsum_eq : ∑ A ∈ BF, (A ∩ S).card = ∑ A ∈ F, (A ∩ S).card := by
              apply le_antisymm
              · exact Finset.sum_le_sum_of_subset_of_nonneg hBFsub (fun A hA _ => Nat.zero_le _)
              · exact hFle.trans (le_of_eq hBFd.symm)
            have hFsum_lt : ∀ A ∈ F \ BF, (A ∩ S).card = 0 := by
              have hsdiff : ∑ A ∈ BF, (A ∩ S).card + ∑ A ∈ F \ BF, (A ∩ S).card =
                  ∑ A ∈ F, (A ∩ S).card := by
                rw [add_comm]
                exact Finset.sum_sdiff hBFsub
              have h0 : ∑ A ∈ F \ BF, (A ∩ S).card = 0 := by omega
              intro A hA
              exact (Finset.sum_eq_zero_iff_of_nonneg (s := F \ BF)
                (f := fun A => (A ∩ S).card) (fun B hB => Nat.zero_le _)).mp h0 A hA
            have hBFeqi : ∀ i ∈ S, BF.filter (fun A => i ∈ A) = F.filter (fun A => i ∈ A) := by
              intro i hiS
              ext A
              simp only [Finset.mem_filter]
              constructor
              · intro h; exact ⟨hBFsub h.1, h.2⟩
              · rintro ⟨hAF, hiA⟩
                refine ⟨?_, hiA⟩
                by_contra hnot
                have hmem : A ∈ F \ BF := Finset.mem_sdiff.mpr ⟨hAF, hnot⟩
                have h0 := hFsum_lt A hmem
                have hpos : 0 < (A ∩ S).card :=
                  Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiA, hiS⟩⟩
                omega
            have hFcard_sum : ∑ i ∈ S, (F.filter (fun A => i ∈ A)).card = d * S.card := by
              rw [← hFsum_eq]
              exact hBFsum_eq.symm.trans hBFd
            have hFcard_eq : ∀ i ∈ S, (F.filter (fun A => i ∈ A)).card = d := by
              intro i hiS
              by_contra hne
              have hlt : (F.filter (fun A => i ∈ A)).card < d := by
                have := (hpart i (hst.sub hiS)).2
                omega
              have hsum_lt : ∑ j ∈ S, (F.filter (fun A => j ∈ A)).card < ∑ j ∈ S, d :=
                Finset.sum_lt_sum (fun j hj => (hpart j (hst.sub hj)).2) ⟨i, hiS, hlt⟩
              have hsumd : ∑ j ∈ S, d = d * S.card := by
                rw [Finset.sum_const, smul_eq_mul]
                ring
              omega
            have hPSeqi : ∀ i ∈ S, PS.filter (fun A => i ∈ A) = P.filter (fun A => i ∈ A) := by
              intro i hiS
              ext A
              simp only [PS, Finset.mem_filter]
              constructor
              · intro h; exact ⟨h.1.1, h.2⟩
              · rintro ⟨hAP, hiA⟩
                exact ⟨⟨hAP, ⟨i, Finset.mem_inter.mpr ⟨hiA, hiS⟩⟩⟩, hiA⟩
            -- define w
            let w : Finset ℕ → ℚ := fun A =>
              (if A ∈ PS then (d : ℚ) else 0) - (if A ∈ BF then (1 : ℚ) else 0)
            have hwne : ∃ A ∈ Rows, w A ≠ 0 := by
              have hSpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty)
              have hPSpos : 0 < PS.card := by omega
              obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hPSpos
              have hA0rows : A0 ∈ Rows := Finset.mem_union_left _ hA0
              have hA0notBF : A0 ∉ BF := by
                intro hmem
                have hcon : A0 ∈ PS ∩ BF := Finset.mem_inter.mpr ⟨hA0, hmem⟩
                rw [hinter] at hcon
                simp at hcon
              refine ⟨A0, hA0rows, ?_⟩
              simp only [w]
              rw [if_pos hA0, if_neg hA0notBF]
              simpa using hdQne
            have hwrel : ∀ i ∈ S,
                ∑ A ∈ Rows, w A * (if i ∈ A then (1 : ℚ) else 0) = 0 := by
              intro i hiS
              have hdisj : Disjoint PS BF := by
                rw [Finset.disjoint_iff_inter_eq_empty]
                exact hinter
              have hun : Rows = PS ∪ BF := rfl
              rw [hun, Finset.sum_union hdisj]
              have hPSt : ∑ A ∈ PS, w A * (if i ∈ A then (1 : ℚ) else 0) =
                  (d : ℚ) * (PS.filter (fun A => i ∈ A)).card := by
                have hterm : ∀ A ∈ PS, w A * (if i ∈ A then (1 : ℚ) else 0) =
                    (d : ℚ) * (if i ∈ A then (1 : ℚ) else 0) := by
                  intro A hA
                  have hnotBF : A ∉ BF := by
                    intro hmem
                    have hcon : A ∈ PS ∩ BF := Finset.mem_inter.mpr ⟨hA, hmem⟩
                    rw [hinter] at hcon
                    simp at hcon
                  simp only [w]
                  rw [if_pos hA, if_neg hnotBF]
                  ring
                rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
                congr 1
                have hc := Finset.card_filter (fun A => i ∈ A) PS
                have hcast := congr_arg (fun m : ℕ => (m : ℚ)) hc
                push_cast at hcast
                rw [hcast]
              have hBFt : ∑ A ∈ BF, w A * (if i ∈ A then (1 : ℚ) else 0) =
                  -((BF.filter (fun A => i ∈ A)).card : ℚ) := by
                have hterm : ∀ A ∈ BF, w A * (if i ∈ A then (1 : ℚ) else 0) =
                    -(if i ∈ A then (1 : ℚ) else 0) := by
                  intro A hA
                  have hnotPS : A ∉ PS := by
                    intro hmem
                    have hcon : A ∈ PS ∩ BF := Finset.mem_inter.mpr ⟨hmem, hA⟩
                    rw [hinter] at hcon
                    simp at hcon
                  simp only [w]
                  rw [if_neg hnotPS, if_pos hA]
                  ring
                rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
                congr 1
                have hc := Finset.card_filter (fun A => i ∈ A) BF
                have hcast := congr_arg (fun m : ℕ => (m : ℚ)) hc
                push_cast at hcast
                rw [hcast]
              rw [hPSt, hBFt]
              rw [hPSeqi i hiS, (hpart i (hst.sub hiS)).1]
              rw [hBFeqi i hiS, hFcard_eq i hiS]
              push_cast
              ring
            have hdep : Rows.card = S.card ∧ ∃ w : Finset ℕ → ℚ,
                (∃ A ∈ Rows, w A ≠ 0) ∧
                ∀ i ∈ S, ∑ A ∈ Rows, w A * (if i ∈ A then (1 : ℚ) else 0) = 0 :=
              ⟨heq, w, hwne, hwrel⟩
            exact exists_kernel_vec S Rows (Or.inr hdep)
        obtain ⟨z, hz0, hznz, hzrow⟩ := hkern
        have hzP : ∀ A ∈ P, ∑ i ∈ A, z i = 0 := by
          intro A hA
          by_cases hne : (A ∩ S).Nonempty
          · have hmem : A ∈ PS := Finset.mem_filter.mpr ⟨hA, hne⟩
            exact hzrow A (Finset.mem_union_left _ hmem)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            apply Finset.sum_eq_zero
            intro i hi
            have hiS : i ∉ S := by
              intro hiS
              have hmem : i ∈ A ∩ S := Finset.mem_inter.mpr ⟨hi, hiS⟩
              rw [hne] at hmem
              simp at hmem
            exact hz0 i hiS
        have hzBF : ∀ A ∈ F, 2 * d ≤ (A ∩ S).card → ∑ i ∈ A, z i = 0 := by
          intro A hA hbig
          have hmem : A ∈ BF := Finset.mem_filter.mpr ⟨hA, hbig⟩
          exact hzrow A (Finset.mem_union_right _ hmem)
        let Tset : Finset ℕ := S.filter (fun i => z i ≠ 0)
        have hTne : Tset.Nonempty := by
          obtain ⟨i, hiS, hzi⟩ := hznz
          exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hzi⟩⟩
        let tfun : ℕ → ℚ := fun i => if 0 < z i then (1 - v i) / z i else v i / (- z i)
        have htpos : ∀ i ∈ Tset, 0 < tfun i := by
          intro i hi
          have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
          have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hv := hst.active i hiS
          simp only [tfun]
          by_cases hzp : 0 < z i
          · rw [if_pos hzp]
            apply div_pos
            · linarith [hv.2]
            · exact hzp
          · have hzn : z i < 0 := by
              rcases lt_or_gt_of_ne hzi with h | h
              · exact h
              · exact absurd h hzp
            rw [if_neg hzp]
            apply div_pos
            · exact hv.1
            · linarith
        obtain ⟨i0, hi0T, hmin⟩ := Finset.exists_min_image Tset tfun hTne
        let t : ℚ := tfun i0
        have ht_pos : 0 < t := htpos i0 hi0T
        have hi0S : i0 ∈ S := (Finset.mem_filter.mp hi0T).1
        have hi0z : z i0 ≠ 0 := (Finset.mem_filter.mp hi0T).2
        have hbound : ∀ i ∈ S, 0 ≤ v i + t * z i ∧ v i + t * z i ≤ 1 := by
          intro i hiS
          by_cases hzi : z i = 0
          · have hv := hst.active i hiS
            rw [hzi, mul_zero, add_zero]
            exact ⟨le_of_lt hv.1, le_of_lt hv.2⟩
          · have hiT : i ∈ Tset := Finset.mem_filter.mpr ⟨hiS, hzi⟩
            have hle : t ≤ tfun i := hmin i hiT
            have hv := hst.active i hiS
            by_cases hzp : 0 < z i
            · have htf : tfun i = (1 - v i) / z i := by simp [tfun, hzp]
              rw [htf] at hle
              have hmul : t * z i ≤ 1 - v i := by
                have := (le_div_iff₀ hzp).mp hle
                linarith
              constructor
              · have hpos : 0 < t * z i := mul_pos ht_pos hzp
                linarith
              · linarith
            · have hzn : z i < 0 := by
                rcases lt_or_gt_of_ne hzi with h | h
                · exact h
                · exact absurd h hzp
              have htf : tfun i = v i / (- z i) := by simp [tfun, hzp]
              rw [htf] at hle
              have hmul : t * (- z i) ≤ v i := by
                have hneg : (0 : ℚ) < - z i := by linarith
                have := (le_div_iff₀ hneg).mp hle
                linarith
              constructor
              · have : t * z i = -(t * (- z i)) := by ring
                linarith
              · have hneg2 : t * z i < 0 := mul_neg_of_pos_of_neg ht_pos hzn
                linarith
        have hi0hit : v i0 + t * z i0 = 0 ∨ v i0 + t * z i0 = 1 := by
          by_cases hzp : 0 < z i0
          · right
            have htf : t = (1 - v i0) / z i0 := by simp [t, tfun, hzp]
            rw [htf]
            field_simp [ne_of_gt hzp]
            ring
          · left
            have hzn : z i0 < 0 := by
              rcases lt_or_gt_of_ne hi0z with h | h
              · exact h
              · exact absurd h hzp
            have htf : t = v i0 / (- z i0) := by simp [t, tfun, hzp]
            rw [htf]
            have hneg : - z i0 ≠ 0 := by linarith
            field_simp [hneg]
            ring
        let v' : ℕ → ℚ := fun i => v i + t * z i
        have hv'_eq : ∀ i ∉ S, v' i = v i := by
          intro i hi
          simp only [v']
          rw [hz0 i hi, mul_zero, add_zero]
        let S' : Finset ℕ := S.filter (fun i => 0 < v' i ∧ v' i < 1)
        have hS'sub : S' ⊆ S := Finset.filter_subset _ _
        have hi0_notS' : i0 ∉ S' := by
          intro hmem
          have h := (Finset.mem_filter.mp hmem).2
          rcases hi0hit with h0 | h0
          · have : v' i0 = 0 := h0
            linarith [h.1, this]
          · have : v' i0 = 1 := h0
            linarith [h.2, this]
        have hS'ne : S' ≠ S := by
          intro h
          have hmem : i0 ∈ S' := by rw [h]; exact hi0S
          exact hi0_notS' hmem
        have hS'card : S'.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, hS'ne⟩)
        have hst' : State E P F d x S' v' := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact hS'sub.trans hst.sub
          · intro i hiE
            by_cases hiS : i ∈ S
            · exact hbound i hiS
            · rw [hv'_eq i hiS]
              exact hst.range i hiE
          · intro i hi
            exact (Finset.mem_filter.mp hi).2
          · intro i hiE hiS'
            by_cases hiS : i ∈ S
            · have hb := hbound i hiS
              have hnot : ¬ (0 < v' i ∧ v' i < 1) := by
                intro hcon
                exact hiS' (Finset.mem_filter.mpr ⟨hiS, hcon⟩)
              by_cases h0 : v' i = 0
              · left; exact h0
              · right
                have hpos : 0 < v' i := lt_of_le_of_ne hb.1 (Ne.symm h0)
                have hge : 1 ≤ v' i := by
                  by_contra hlt
                  push Not at hlt
                  exact hnot ⟨hpos, hlt⟩
                exact le_antisymm hb.2 hge
            · rw [hv'_eq i hiS]
              exact hst.inactive i hiE hiS
          · intro A hA
            have hsplit : ∑ i ∈ A, v' i = ∑ i ∈ A, v i + t * ∑ i ∈ A, z i := by
              calc ∑ i ∈ A, v' i = ∑ i ∈ A, (v i + t * z i) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    simp only [v']
                _ = ∑ i ∈ A, v i + ∑ i ∈ A, t * z i := Finset.sum_add_distrib
                _ = ∑ i ∈ A, v i + t * ∑ i ∈ A, z i := by rw [Finset.mul_sum]
            rw [hsplit, hzP A hA, mul_zero, add_zero]
            exact hst.pexact A hA
          · intro A hA
            rcases hst.fbound A hA with hbig | ⟨R, hR1, hR2, hRcard, r, hr, hReq⟩
            · obtain ⟨hcardbig, hsum⟩ := hbig
              have hAcard : 2 * d ≤ (A ∩ S).card := by exact_mod_cast hcardbig
              have hzA := hzBF A hA hAcard
              have hsplit : ∑ i ∈ A, v' i = ∑ i ∈ A, v i + t * ∑ i ∈ A, z i := by
                calc ∑ i ∈ A, v' i = ∑ i ∈ A, (v i + t * z i) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      simp only [v']
                  _ = ∑ i ∈ A, v i + ∑ i ∈ A, t * z i := Finset.sum_add_distrib
                  _ = ∑ i ∈ A, v i + t * ∑ i ∈ A, z i := by rw [Finset.mul_sum]
              have hsum' : ∑ i ∈ A, v' i = ∑ i ∈ A, x i := by
                rw [hsplit, hzA, mul_zero, add_zero]
                exact hsum
              have hcard' : (A ∩ S').card ≤ (A ∩ S).card := by
                apply Finset.card_le_card
                intro i hi
                have hi' := Finset.mem_inter.mp hi
                exact Finset.mem_inter.mpr ⟨hi'.1, hS'sub hi'.2⟩
              by_cases hbig' : 2 * d ≤ (A ∩ S').card
              · left
                exact ⟨by exact_mod_cast hbig', hsum'⟩
              · right
                refine ⟨A ∩ S', fun i hi => hi, Finset.inter_subset_left, ?_, v', ?_, ?_⟩
                · have hlt : (A ∩ S').card < 2 * d := Nat.lt_of_not_ge hbig'
                  have hle : (A ∩ S').card ≤ 2 * d - 1 := by omega
                  have hcast : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
                    have hd1 : 1 ≤ 2 * d := by omega
                    rw [Nat.cast_sub hd1]
                    push_cast
                    ring
                  rw [← hcast]
                  exact_mod_cast hle
                · intro i hi
                  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
                · rw [hsum']
                  simp
            · refine Or.inr ⟨R, ?_, hR2, hRcard, r, hr, ?_⟩
              · intro i hi
                have hi' := Finset.mem_inter.mp hi
                exact hR1 (Finset.mem_inter.mpr ⟨hi'.1, hS'sub hi'.2⟩)
              · have hzA : ∑ i ∈ A, z i = ∑ i ∈ R, z i := by
                  have h1 : ∑ i ∈ A ∩ S, z i = ∑ i ∈ A, z i :=
                    Finset.sum_subset Finset.inter_subset_left (fun i hiA hiAS => hz0 i (by
                      intro hiS
                      exact hiAS (Finset.mem_inter.mpr ⟨hiA, hiS⟩)))
                  have h2 : ∑ i ∈ A ∩ S, z i = ∑ i ∈ R, z i :=
                    Finset.sum_subset hR1 (fun i hiR hiAS => hz0 i (by
                      intro hiS
                      exact hiAS (Finset.mem_inter.mpr ⟨hR2 hiR, hiS⟩)))
                  rw [← h1, h2]
                have hsplit : ∑ i ∈ A, v' i = ∑ i ∈ A, v i + t * ∑ i ∈ A, z i := by
                  calc ∑ i ∈ A, v' i = ∑ i ∈ A, (v i + t * z i) := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        simp only [v']
                    _ = ∑ i ∈ A, v i + ∑ i ∈ A, t * z i := Finset.sum_add_distrib
                    _ = ∑ i ∈ A, v i + t * ∑ i ∈ A, z i := by rw [Finset.mul_sum]
                calc ∑ i ∈ A, v' i - ∑ i ∈ A, x i
                    = (∑ i ∈ A, v i - ∑ i ∈ A, x i) + t * ∑ i ∈ A, z i := by
                        rw [hsplit]; ring
                  _ = ∑ i ∈ R, (v i - r i) + t * ∑ i ∈ R, z i := by rw [hReq, hzA]
                  _ = ∑ i ∈ R, (v i - r i) + ∑ i ∈ R, t * z i := by rw [Finset.mul_sum]
                  _ = ∑ i ∈ R, (v i - r i + t * z i) := by rw [Finset.sum_add_distrib]
                  _ = ∑ i ∈ R, (v' i - r i) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      simp only [v']
                      ring
        have hcard_lt : S'.card < n := by omega
        obtain ⟨y, hy⟩ := ih S'.card hcard_lt S' v' rfl hst'
        refine ⟨y, hy.binary, ?_, hy.pexact, hy.fbound⟩
        intro i hiE hiS
        have hiS' : i ∉ S' := fun h => hiS (hS'sub h)
        have h1 := hy.agree i hiE hiS'
        rw [hv'_eq i hiS] at h1
        exact h1
  obtain ⟨y, hyb, hya, hyp, hyf⟩ := main S0.card S0 x rfl hinit
  refine ⟨y, hyb, ?_, hyp, hyf⟩
  intro i hiE hxi
  have hiS0 : i ∉ S0 := by
    intro hmem
    have h := (Finset.mem_filter.mp hmem).2
    rcases hxi with h0 | h0 <;> linarith [h.1, h.2, h0]
  exact hya i hiE hiS0


end ProtectedBinsAux

theorem Conjectures.Goldbach.Hpu18aProtectedBins : (by
  classical
  exact
    ∀ (E : Finset ℕ) (P F : Finset (Finset ℕ)) (d : ℕ) (x : ℕ → ℚ),
      0 < d → (∀ A ∈ P ∪ F, A ⊆ E) →
      (∀ i ∈ E, (P.filter (fun A => i ∈ A)).card = 1 ∧
        (F.filter (fun A => i ∈ A)).card ≤ d) →
      (∀ A ∈ P, ∃ z : ℤ, (∑ i ∈ A, x i) = (z : ℚ)) →
      ∃ y : ℕ → ℤ, (∀ i ∈ E, |(y i : ℚ) - x i| < 1) ∧
      (∀ A ∈ P, (∑ i ∈ A, ((y i : ℚ) - x i)) = 0) ∧
      ∀ A ∈ F, |∑ i ∈ A, ((y i : ℚ) - x i)| < 2 * (d : ℚ) - 1) := by
  classical
  intro E P F d x hd hsub hpart hint
  let xf : ℕ → ℚ := fun i => x i - (Int.floor (x i) : ℚ)
  have hxf_range : ∀ i ∈ E, 0 ≤ xf i ∧ xf i ≤ 1 := by
    intro i hi
    constructor
    · simp only [xf]; linarith [Int.floor_le (x i)]
    · simp only [xf]; linarith [Int.lt_floor_add_one (x i)]
  have hxf_int : ∀ A ∈ P, ∃ z : ℤ, ∑ i ∈ A, xf i = (z : ℚ) := by
    intro A hA
    obtain ⟨z, hz⟩ := hint A hA
    refine ⟨z - ∑ i ∈ A, Int.floor (x i), ?_⟩
    have hsum : ∑ i ∈ A, xf i = ∑ i ∈ A, x i - ∑ i ∈ A, (Int.floor (x i) : ℚ) := by
      simp only [xf]
      rw [Finset.sum_sub_distrib]
    rw [hsum, hz]
    push_cast
    ring
  obtain ⟨y', hyb, hya, hyp, hyf⟩ :=
    ProtectedBinsAux.state_round E P F d xf hd hsub hpart hxf_int hxf_range
  let y : ℕ → ℤ := fun i => if i ∈ E then Int.floor (x i) + y' i else 0
  have hyx : ∀ i ∈ E, (y i : ℚ) = (Int.floor (x i) : ℚ) + (y' i : ℚ) := by
    intro i hi
    simp [y, hi]
  have hyrel : ∀ i ∈ E, ((y i : ℚ) - x i) = ((y' i : ℚ) - xf i) := by
    intro i hi
    rw [hyx i hi]
    simp only [xf]
    ring
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hiE
    rw [hyrel i hiE]
    have hx01 := hxf_range i hiE
    by_cases hmid : 0 < xf i ∧ xf i < 1
    · rcases hyb i hiE with h | h
      · rw [h]
        simp only [Int.cast_zero]
        rw [abs_lt]
        constructor <;> linarith [hmid.1, hmid.2]
      · rw [h]
        simp only [Int.cast_one]
        rw [abs_lt]
        constructor <;> linarith [hmid.1, hmid.2]
    · have h01 : xf i = 0 ∨ xf i = 1 := by
        by_cases h0 : xf i = 0
        · exact Or.inl h0
        · right
          have hpos : 0 < xf i := lt_of_le_of_ne hx01.1 (Ne.symm h0)
          have hge : 1 ≤ xf i := by
            by_contra hlt
            push Not at hlt
            exact hmid ⟨hpos, hlt⟩
          exact le_antisymm hx01.2 hge
      have h := hya i hiE h01
      rw [h]
      simp
  · intro A hA
    have h1 : ∑ i ∈ A, ((y i : ℚ) - x i) = ∑ i ∈ A, ((y' i : ℚ) - xf i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hyrel i (hsub A (Finset.mem_union_left F hA) hi)
    rw [h1]
    exact hyp A hA
  · intro A hA
    have h1 : ∑ i ∈ A, ((y i : ℚ) - x i) = ∑ i ∈ A, ((y' i : ℚ) - xf i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hyrel i (hsub A (Finset.mem_union_right P hA) hi)
    rw [h1]
    exact hyf A hA
