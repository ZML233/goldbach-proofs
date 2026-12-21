import Mathlib
import Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Common
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Spiders

namespace AntimagicCSE
open Finset Classical SimpleGraph AMLTree
noncomputable section

/-! ### Part 3: Caterpillars are Antimagic (Lozano-Mora-Seara-Tey Algorithm) -/

def catStep1 (m p : ℕ) (deg : ℕ → ℕ) : ℕ → (ℕ → ℕ) × (ℕ → ℕ) × Finset ℕ
  | 0 => (fun _ => 0, fun _ => 0, ∅)
  | 1 => (fun i => if i = 1 then (if p % 2 = 1 then 1 else m - p / 2 + 1) else 0,
          fun _ => 0, ∅)
  | 2 => (fun i => if i = 1 then (if p % 2 = 1 then 1 else m - p / 2 + 1)
                   else if i = 2 then (if p % 2 = 1 then m - p / 2 + 1 else 1) else 0,
          fun _ => 0, ∅)
  | n + 3 =>
    let i := n + 3
    let st := catStep1 m p deg (n + 2)
    let phi := st.1
    let flbl := st.2.1
    let U := st.2.2
    let base := phi (i - 2) + 1
    if h : i % 2 = p % 2 ∧
        ∃ k ∈ Finset.Icc 1 (i - 3), deg k = 3 ∧ phi (i - 1) = phi k + phi (k + 1) then
      let k0 := Classical.choose h.2
      (Function.update phi i (base + 1), Function.update flbl k0 base, insert k0 U)
    else
      (Function.update phi i base, flbl, U)

lemma catStep1_succ_stable (m p : ℕ) (deg : ℕ → ℕ) (n : ℕ) :
    let st1 := catStep1 m p deg (n + 2)
    let st2 := catStep1 m p deg (n + 3)
    (∀ j, j ≤ n + 2 → st2.1 j = st1.1 j) ∧
    st1.2.2 ⊆ st2.2.2 ∧
    (∀ k ∈ st1.2.2,
      (∀ a ∈ Finset.Icc 1 n, deg a = 3 → st1.1 (n + 2) = st1.1 a + st1.1 (a + 1) → a ∉ st1.2.2) →
      st2.2.1 k = st1.2.1 k) := by
  dsimp only [catStep1]
  split_ifs with h
  · refine ⟨fun j hj => Function.update_of_ne (by omega) _ _,
      Finset.subset_insert _ _, ?_⟩
    intro k hk hfresh
    have hk0 := Classical.choose_spec h.2
    have hne : k ≠ Classical.choose h.2 := by
      intro hEq; subst hEq
      exact hfresh _ hk0.1 hk0.2.1 hk0.2.2 hk
    exact Function.update_of_ne hne _ _
  · exact ⟨fun j hj => Function.update_of_ne (by omega) _ _, Subset.rfl, fun _ _ _ => rfl⟩

lemma catStep1_invariant (m p : ℕ) (deg : ℕ → ℕ) (hp : 3 ≤ p) (hpm : p ≤ m) :
    ∀ n : ℕ, 2 ≤ n → n ≤ p →
      let phi := (catStep1 m p deg n).1
      let flbl := (catStep1 m p deg n).2.1
      let U := (catStep1 m p deg n).2.2
      let top := (if n % 2 = p % 2 then (n + 1) / 2 else n / 2) + U.card
      (∀ r, 1 ≤ r → r ≤ n →
        (∀ j, 1 ≤ j → j ≤ r → phi j = (catStep1 m p deg r).1 j) ∧
        (catStep1 m p deg r).2.2 ⊆ U ∧
        (∀ k ∈ (catStep1 m p deg r).2.2, flbl k = (catStep1 m p deg r).2.1 k)) ∧
      (∀ j, 1 ≤ j → j ≤ n →
        (j % 2 = p % 2 → phi j = (j + 1) / 2 + (catStep1 m p deg j).2.2.card) ∧
        (j % 2 ≠ p % 2 → phi j = m - p / 2 + (j + 1) / 2)) ∧
      (∀ r, 1 ≤ r → r < n → (r + 1) % 2 ≠ p % 2 →
        (catStep1 m p deg (r + 1)).2.2 = (catStep1 m p deg r).2.2) ∧
      (∀ k ∈ U, 1 ≤ k ∧ k + 2 < n ∧ deg k = 3 ∧
        ∃ j ∈ Finset.Icc 3 n, j % 2 = p % 2 ∧ k + 2 < j ∧
          phi (j - 1) = phi k + phi (k + 1) ∧ flbl k = phi (j - 2) + 1 ∧ phi j = phi (j - 2) + 2) ∧
      (∀ j ∈ Finset.Icc 3 n, j % 2 = p % 2 → ∀ k ∈ Finset.Icc 1 (j - 3),
        deg k = 3 → phi (j - 1) = phi k + phi (k + 1) → k ∈ U) ∧
      (∀ j, 1 ≤ j → j ≤ n → j % 2 = p % 2 → 1 ≤ phi j ∧ phi j ≤ top) ∧
      (∀ k ∈ U, 1 ≤ flbl k ∧ flbl k ≤ top) ∧
      Set.InjOn phi ((Finset.Icc 1 n).filter fun j => j % 2 = p % 2) ∧
      Set.InjOn flbl U ∧
      (∀ j, 1 ≤ j → j ≤ n → j % 2 = p % 2 → ∀ k ∈ U, phi j ≠ flbl k) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n' ih =>
    intro hnp
    cases n' with
    | zero => omega
    | succ n'' =>
      cases n'' with
      | zero =>
        -- Base case n = 2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr1 hr2
          have hr : r = 1 ∨ r = 2 := by omega
          rcases hr with rfl | rfl
          · refine ⟨fun j hj1 hj2 => ?_, Subset.rfl, fun k hk => (Finset.notMem_empty k hk).elim⟩
            have hj : j = 1 := by omega
            subst hj; simp [catStep1]
          · exact ⟨fun _ _ _ => rfl, Subset.rfl, fun _ _ => rfl⟩
        · intro j hj1 hj2
          have hj : j = 1 ∨ j = 2 := by omega
          rcases hj with rfl | rfl
          · constructor <;> intro h <;> (simp only [catStep1, Finset.card_empty]; split_ifs <;> omega)
          · constructor <;> intro h <;> (simp only [catStep1, Finset.card_empty]; split_ifs <;> omega)
        · intro r hr1 hr2 _
          have hr : r = 1 := by omega
          subst hr; rfl
        · intro k hk; exact (Finset.notMem_empty k hk).elim
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro j hj1 hj2 hpar
          have hj : j = 1 ∨ j = 2 := by omega
          rcases hj with rfl | rfl <;> (dsimp only [catStep1]; split_ifs <;> omega)
        · intro k hk; exact (Finset.notMem_empty k hk).elim
        · intro a ha b hb _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
        · intro a ha; exact (Finset.notMem_empty a ha).elim
        · intro _ _ _ _ k hk; exact (Finset.notMem_empty k hk).elim
      | succ t =>
        -- Inductive step from i - 1 = t + 2 to i = t + 3
        set i := t + 3
        obtain ⟨ih_stab, ih_form, ih_Ueq, ih_Uchar, ih_Ucomp, ih_rphi, ih_rflbl,
          ih_iphi, ih_iflbl, ih_disj⟩ := ih (by omega) (by omega)
        set phi0 := (catStep1 m p deg (t + 2)).1
        set flbl0 := (catStep1 m p deg (t + 2)).2.1
        set U0 := (catStep1 m p deg (t + 2)).2.2
        -- Strict monotonicity of phi0 on step-2 indices and of phi0 k + phi0 (k+1) up to t + 2
        have hphi0_step2 : ∀ a, 1 ≤ a → a + 2 ≤ t + 2 → phi0 a < phi0 (a + 2) := by
          intro a ha1 ha2
          by_cases hpar : a % 2 = p % 2
          · have h1 := (ih_form a ha1 (by omega)).1 hpar
            have h2 := (ih_form (a + 2) (by omega) ha2).1 (by omega)
            have hsub : (catStep1 m p deg a).2.2 ⊆ (catStep1 m p deg (a + 2)).2.2 := by
              have h1' := (ih_stab a ha1 (by omega)).2.1
              -- Direct step-by-step subset via ih_stab on a+2? Wait: use catStep1_succ_stable!
              have hU_mono : ∀ r, 1 ≤ r → r ≤ t + 1 →
                  (catStep1 m p deg r).2.2 ⊆ (catStep1 m p deg (r + 1)).2.2 := by
                intro r hr1 hr2
                cases r with
                | zero => omega
                | succ r' =>
                  cases r' with
                  | zero => exact Subset.rfl
                  | succ r'' => exact (catStep1_succ_stable m p deg r'').2.1
              exact (hU_mono a ha1 (by omega)).trans (hU_mono (a + 1) (by omega) (by omega))
            have hcle := Finset.card_le_card hsub
            rw [h1, h2]; omega
          · have h1 := (ih_form a ha1 (by omega)).2 hpar
            have h2 := (ih_form (a + 2) (by omega) ha2).2 (by omega)
            rw [h1, h2]; omega
        have hsum0_strict : ∀ a b, 1 ≤ a → a < b → b + 1 ≤ t + 2 →
            phi0 a + phi0 (a + 1) < phi0 b + phi0 (b + 1) := by
          intro a b ha hab hb
          have hstep : ∀ d, 1 ≤ d → d + 2 ≤ t + 2 →
              phi0 d + phi0 (d + 1) < phi0 (d + 1) + phi0 (d + 2) := by
            intro d hd1 hd2; have := hphi0_step2 d hd1 hd2; omega
          have hrec : ∀ s, a + s ≤ b → phi0 a + phi0 (a + 1) ≤ phi0 (a + s) + phi0 (a + s + 1) := by
            intro s
            induction s with
            | zero => intro _; simp
            | succ s' ihs =>
              intro hs
              have h1 := ihs (by omega)
              have h2 := hstep (a + s') (by omega) (by omega)
              have heq1 : a + (s' + 1) = a + s' + 1 := by omega
              have heq2 : a + s' + 1 + 1 = a + s' + 2 := by omega
              rw [heq1, heq2]; omega
          have h1 := hrec (b - 1 - a) (by omega)
          have h2 := hstep (b - 1) (by omega) (by omega)
          have heq1 : a + (b - 1 - a) = b - 1 := by omega
          have heq2 : b - 1 + 1 = b := by omega
          have heq3 : b - 1 + 2 = b + 1 := by omega
          rw [heq1, heq2] at h1; rw [heq2, heq3] at h2; omega
        -- Any k matching Q(i) is unique and NOT in U0!
        have hfresh : i % 2 = p % 2 → ∀ a ∈ Finset.Icc 1 t, deg a = 3 →
            phi0 (t + 2) = phi0 a + phi0 (a + 1) → a ∉ U0 := by
          intro hi_par a ha _ heqa haU
          obtain ⟨_, _, _, j, hjIcc, hjpar, _, hj_eq, _, _⟩ := ih_Uchar a haU
          simp only [Finset.mem_Icc] at ha hjIcc
          have h1 := (ih_form (t + 2) (by omega) le_rfl).2 (by omega)
          have h2 := (ih_form (j - 1) (by omega) (by omega)).2 (by omega)
          omega
        -- Unfold catStep1 at i = t + 3
        have hstep_eq : catStep1 m p deg i =
            if h : i % 2 = p % 2 ∧
                ∃ k ∈ Finset.Icc 1 (i - 3), deg k = 3 ∧ phi0 (i - 1) = phi0 k + phi0 (k + 1) then
              (Function.update phi0 i (phi0 (i - 2) + 2),
               Function.update flbl0 (Classical.choose h.2) (phi0 (i - 2) + 1),
               insert (Classical.choose h.2) U0)
            else
              (Function.update phi0 i (phi0 (i - 2) + 1), flbl0, U0) := by
          dsimp only [i, phi0, flbl0, U0, catStep1]
          split_ifs <;> rfl
        have hphi_old : ∀ j, j ≤ t + 2 → (catStep1 m p deg i).1 j = phi0 j := by
          intro j hj; rw [hstep_eq]; split_ifs <;> exact Function.update_of_ne (by omega) _ _
        have hU_sub : U0 ⊆ (catStep1 m p deg i).2.2 := by
          rw [hstep_eq]; split_ifs
          · exact Finset.subset_insert _ _
          · exact Subset.rfl
        have hflbl_old : ∀ k ∈ U0, (catStep1 m p deg i).2.1 k = flbl0 k := by
          intro k hk; rw [hstep_eq]; split_ifs with h
          · dsimp only
            have hk0 := Classical.choose_spec h.2
            have hnot : Classical.choose h.2 ∉ U0 :=
              hfresh h.1 _ (by simpa [i] using hk0.1) hk0.2.1 (by simpa [i] using hk0.2.2)
            exact Function.update_of_ne (fun hEq => hnot (by rwa [← hEq])) _ _
          · rfl
        -- Compute phi0 (t + 1) when i % 2 = p % 2, and clean upper bounds from IH
        have htop_prev : i % 2 = p % 2 → phi0 (t + 1) = (t + 2) / 2 + U0.card := by
          intro hi_par
          have h1 := (ih_form (t + 1) (by omega) (by omega)).1 (by omega)
          have h2 : U0 = (catStep1 m p deg (t + 1)).2.2 :=
            ih_Ueq (t + 1) (by omega) (by omega) (by omega)
          rw [h1, ← h2]
        have ih_rphi_le : i % 2 = p % 2 → ∀ j, 1 ≤ j → j ≤ t + 2 → j % 2 = p % 2 →
            phi0 j ≤ phi0 (t + 1) := by
          intro hi_par j hj1 hj2 hjpar
          have hr := (ih_rphi j hj1 hj2 hjpar).2
          have ht0 := htop_prev hi_par
          split_ifs at hr <;> omega
        have ih_rflbl_le : i % 2 = p % 2 → ∀ k ∈ U0, flbl0 k ≤ phi0 (t + 1) := by
          intro hi_par k hk
          have hr := (ih_rflbl k hk).2
          have ht0 := htop_prev hi_par
          split_ifs at hr <;> omega
        -- Now prove all 10 conjuncts
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- (1) Stability
          intro r hr1 hri
          by_cases hreq : r = i
          · subst hreq; exact ⟨fun _ _ _ => rfl, Subset.rfl, fun _ _ => rfl⟩
          · have hr2 : r ≤ t + 2 := by omega
            obtain ⟨hs1, hs2, hs3⟩ := ih_stab r hr1 hr2
            exact ⟨fun j hj1 hjr => (hphi_old j (by omega)).trans (hs1 j hj1 hjr),
              hs2.trans hU_sub,
              fun k hk => (hflbl_old k (hs2 hk)).trans (hs3 k hk)⟩
        · -- (2) Closed form for phi
          intro j hj1 hji
          by_cases hjeq : j = i
          · subst hjeq
            constructor
            · intro hi_par
              have h1 := htop_prev hi_par
              have hUeq' : U0 = (catStep1 m p deg (t + 1)).2.2 :=
                ih_Ueq (t + 1) (by omega) (by omega) (by omega)
              rw [hstep_eq]; split_ifs with h <;> dsimp only
              · have hk0 := Classical.choose_spec h.2
                have hnot : Classical.choose h.2 ∉ U0 :=
                  hfresh h.1 _ (by simpa [i] using hk0.1) hk0.2.1 (by simpa [i] using hk0.2.2)
                rw [Function.update_self, Finset.card_insert_of_notMem hnot]
                have := (ih_form (t + 1) (by omega) (by omega)).1 (by omega)
                rw [← hUeq'] at this
                have hsub : i - 2 = t + 1 := by omega
                rw [hsub, this]; omega
              · rw [Function.update_self]
                have := (ih_form (t + 1) (by omega) (by omega)).1 (by omega)
                rw [← hUeq'] at this
                have hsub : i - 2 = t + 1 := by omega
                rw [hsub, this]; omega
            · intro hi_npar
              rw [hstep_eq, dite_eq_right (fun h => hi_npar h.1)]; dsimp only; rw [Function.update_self]
              have := (ih_form (t + 1) (by omega) (by omega)).2 (by omega)
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub, this]; omega
          · rw [hphi_old j (by omega)]
            exact ih_form j hj1 (by omega)
        · -- (3) U unchanged on odd parity step
          intro r hr1 hri hr_npar
          by_cases hreq : r = t + 2
          · subst hreq
            change (catStep1 m p deg i).2.2 = U0
            rw [hstep_eq, dite_eq_right (fun h => hr_npar h.1)]
          · exact ih_Ueq r hr1 (by omega) hr_npar
        · -- (4) Characterization of U
          intro k hk
          rw [hstep_eq] at hk
          split_ifs at hk with h <;> dsimp only at hk
          · rcases Finset.mem_insert.mp hk with rfl | hk0
            · have hspec := Classical.choose_spec h.2
              have hmemIcc := Finset.mem_Icc.mp hspec.1
              refine ⟨hmemIcc.1, by omega, hspec.2.1, i, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
                h.1, by omega, ?_, ?_, ?_⟩
              · rw [hphi_old (i - 1) (by omega), hphi_old _ (by omega), hphi_old _ (by omega)]
                exact hspec.2.2
              · rw [hphi_old (i - 2) (by omega), hstep_eq, dite_eq_left h]; dsimp only; rw [Function.update_self]
              · rw [hphi_old (i - 2) (by omega), hstep_eq, dite_eq_left h]; dsimp only; rw [Function.update_self]
            · obtain ⟨hk1, hk2, hkd, j, hjIcc, hjpar, hkj, hjeq, hjf, hjphi⟩ := ih_Uchar k hk0
              have hjle := (Finset.mem_Icc.mp hjIcc).2
              refine ⟨hk1, by omega, hkd, j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjIcc).1, by omega⟩,
                hjpar, hkj, ?_, ?_, ?_⟩
              · rw [hphi_old (j - 1) (by omega), hphi_old k (by omega), hphi_old (k + 1) (by omega)]
                exact hjeq
              · rw [hflbl_old k hk0, hphi_old (j - 2) (by omega)]; exact hjf
              · rw [hphi_old j (by omega), hphi_old (j - 2) (by omega)]; exact hjphi
          · obtain ⟨hk1, hk2, hkd, j, hjIcc, hjpar, hkj, hjeq, hjf, hjphi⟩ := ih_Uchar k hk
            have hjle := (Finset.mem_Icc.mp hjIcc).2
            refine ⟨hk1, by omega, hkd, j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjIcc).1, by omega⟩,
              hjpar, hkj, ?_, ?_, ?_⟩
            · rw [hphi_old (j - 1) (by omega), hphi_old k (by omega), hphi_old (k + 1) (by omega)]
              exact hjeq
            · rw [hflbl_old k hk, hphi_old (j - 2) (by omega)]; exact hjf
            · rw [hphi_old j (by omega), hphi_old (j - 2) (by omega)]; exact hjphi
        · -- (5) Completeness of U (every matching k is in U!)
          intro j hjIcc hjpar k hkIcc hdk hjeq
          have hj_bounds := Finset.mem_Icc.mp hjIcc
          have hk_bounds := Finset.mem_Icc.mp hkIcc
          by_cases hjeqi : j = i
          · subst hjeqi
            rw [hphi_old (i - 1) (by omega), hphi_old k (by omega), hphi_old (k + 1) (by omega)] at hjeq
            have hcond : i % 2 = p % 2 ∧
                ∃ a ∈ Finset.Icc 1 (i - 3), deg a = 3 ∧ phi0 (i - 1) = phi0 a + phi0 (a + 1) :=
              ⟨hjpar, k, hkIcc, hdk, hjeq⟩
            rw [hstep_eq, dite_eq_left hcond]
            have hspec := Classical.choose_spec hcond.2
            have ha_bounds := Finset.mem_Icc.mp hspec.1
            have hk_eq : k = Classical.choose hcond.2 := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have := hsum0_strict k (Classical.choose hcond.2) hk_bounds.1 hlt (by omega)
                omega
              · have := hsum0_strict (Classical.choose hcond.2) k ha_bounds.1 hgt (by omega)
                omega
            rw [hk_eq]; exact Finset.mem_insert_self _ _
          · rw [hphi_old (j - 1) (by omega), hphi_old k (by omega), hphi_old (k + 1) (by omega)] at hjeq
            exact hU_sub (ih_Ucomp j (Finset.mem_Icc.mpr ⟨hj_bounds.1, by omega⟩) hjpar k hkIcc hdk hjeq)
        · -- (6) Range of phi on E0
          intro j hj1 hji hjpar
          by_cases hjeq : j = i
          · subst hjeq
            have htop0 := htop_prev hjpar
            have hge1 : 1 ≤ phi0 (t + 1) := (ih_rphi (t + 1) (by omega) (by omega) (by omega)).1
            rw [hstep_eq]
            by_cases h : i % 2 = p % 2 ∧
                ∃ k ∈ Finset.Icc 1 (i - 3), deg k = 3 ∧ phi0 (i - 1) = phi0 k + phi0 (k + 1)
            · rw [dite_eq_left h]; dsimp only
              have hk0 := Classical.choose_spec h.2
              have hnot : Classical.choose h.2 ∉ U0 :=
                hfresh h.1 _ (by simpa [i] using hk0.1) hk0.2.1 (by simpa [i] using hk0.2.2)
              rw [Function.update_self, Finset.card_insert_of_notMem hnot, ite_eq_left hjpar]
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub]; omega
            · rw [dite_eq_right h]; dsimp only
              rw [Function.update_self, ite_eq_left hjpar]
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub]; omega
          · rw [hphi_old j (by omega)]
            have hr := ih_rphi j hj1 (by omega) hjpar
            have hcle := Finset.card_le_card hU_sub
            split_ifs at hr ⊢ <;> omega
        · -- (7) Range of flbl on U
          intro k hk
          rw [hstep_eq] at hk ⊢
          by_cases h : i % 2 = p % 2 ∧
              ∃ k ∈ Finset.Icc 1 (i - 3), deg k = 3 ∧ phi0 (i - 1) = phi0 k + phi0 (k + 1)
          · rw [dite_eq_left h] at hk ⊢; dsimp only at hk ⊢
            have hk0 := Classical.choose_spec h.2
            have hnot : Classical.choose h.2 ∉ U0 :=
              hfresh h.1 _ (by simpa [i] using hk0.1) hk0.2.1 (by simpa [i] using hk0.2.2)
            rw [Finset.card_insert_of_notMem hnot]
            have htop0 := htop_prev h.1
            have hsub : i - 2 = t + 1 := by omega
            rcases Finset.mem_insert.mp hk with rfl | hkU
            · rw [Function.update_self, hsub, ite_eq_left h.1]; omega
            · rw [Function.update_of_ne (fun hEq => hnot (by rwa [← hEq]))]
              have hr := ih_rflbl k hkU
              split_ifs at hr ⊢ <;> omega
          · rw [dite_eq_right h] at hk ⊢; dsimp only at hk ⊢
            have hr := ih_rflbl k hk
            split_ifs at hr ⊢ <;> omega
        · -- (8) InjOn phi on E0
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
          by_cases hai : a = i <;> by_cases hbi : b = i
          · omega
          · subst hai
            have htop0 := htop_prev ha.2
            have hble := ih_rphi_le ha.2 b hb.1.1 (by omega) hb.2
            rw [hphi_old b (by omega)] at hab
            rw [hstep_eq] at hab; split_ifs at hab with h <;> dsimp only at hab
            · rw [Function.update_self] at hab
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub] at hab; omega
            · rw [Function.update_self] at hab
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub] at hab; omega
          · subst hbi
            have htop0 := htop_prev hb.2
            have hale := ih_rphi_le hb.2 a ha.1.1 (by omega) ha.2
            rw [hphi_old a (by omega)] at hab
            rw [hstep_eq] at hab; split_ifs at hab with h <;> dsimp only at hab
            · rw [Function.update_self] at hab
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub] at hab; omega
            · rw [Function.update_self] at hab
              have hsub : i - 2 = t + 1 := by omega
              rw [hsub] at hab; omega
          · rw [hphi_old a (by omega), hphi_old b (by omega)] at hab
            exact ih_iphi (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha.1.1, by omega⟩, ha.2⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1.1, by omega⟩, hb.2⟩) hab
        · -- (9) InjOn flbl on U
          intro a ha b hb hab
          rw [hstep_eq] at ha hb hab
          split_ifs at ha hb hab with h <;> dsimp only at ha hb hab
          · have hk0 := Classical.choose_spec h.2
            have hnot : Classical.choose h.2 ∉ U0 :=
              hfresh h.1 _ (by simpa [i] using hk0.1) hk0.2.1 (by simpa [i] using hk0.2.2)
            have htop0 := htop_prev h.1
            have hsub : i - 2 = t + 1 := by omega
            rcases Finset.mem_insert.mp ha with rfl | ha0 <;> rcases Finset.mem_insert.mp hb with rfl | hb0
            · rfl
            · rw [Function.update_self, Function.update_of_ne (fun hEq => hnot (by rwa [← hEq])), hsub] at hab
              have hble := ih_rflbl_le h.1 b hb0; omega
            · rw [Function.update_self, Function.update_of_ne (fun hEq => hnot (by rwa [← hEq])), hsub] at hab
              have hale := ih_rflbl_le h.1 a ha0; omega
            · rw [Function.update_of_ne (fun hEq => hnot (by rwa [← hEq])),
                Function.update_of_ne (fun hEq => hnot (by rwa [← hEq]))] at hab
              exact ih_iflbl ha0 hb0 hab
          · exact ih_iflbl ha hb hab
        · -- (10) Disjointness between phi(E0) and flbl(U)
          intro j hj1 hji hjpar k hk heq
          rw [hstep_eq] at hk heq
          split_ifs at hk heq with h <;> dsimp only at hk heq
          · have hk0 := Classical.choose_spec h.2
            have hnot : Classical.choose h.2 ∉ U0 :=
              hfresh h.1 _ (by simpa [i] using hk0.1) hk0.2.1 (by simpa [i] using hk0.2.2)
            have htop0 := htop_prev h.1
            have hsub : i - 2 = t + 1 := by omega
            by_cases hji' : j = i
            · subst hji'
              rw [Function.update_self, hsub] at heq
              rcases Finset.mem_insert.mp hk with rfl | hkU
              · rw [Function.update_self] at heq; omega
              · rw [Function.update_of_ne (fun hEq => hnot (by rwa [← hEq]))] at heq
                have hkle := ih_rflbl_le h.1 k hkU; omega
            · rw [Function.update_of_ne hji'] at heq
              rcases Finset.mem_insert.mp hk with rfl | hkU
              · rw [Function.update_self, hsub] at heq
                have hjle := ih_rphi_le h.1 j hj1 (by omega) hjpar; omega
              · rw [Function.update_of_ne (fun hEq => hnot (by rwa [← hEq]))] at heq
                exact ih_disj j hj1 (by omega) hjpar k hkU heq
          · by_cases hji' : j = i
            · subst hji'
              have htop0 := htop_prev hjpar
              have hsub : i - 2 = t + 1 := by omega
              rw [Function.update_self, hsub] at heq
              have hkle := ih_rflbl_le hjpar k hk; omega
            · rw [Function.update_of_ne hji'] at heq
              exact ih_disj j hj1 (by omega) hjpar k hk heq

lemma caterpillar_spine_extract {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hcat : ∀ v : V, 2 ≤ G.degree v →
      (Finset.univ.filter fun u : V => G.Adj v u ∧ 2 ≤ G.degree u).card ≤ 2)
    (hC2 : 2 ≤ (Finset.univ.filter fun v : V => 2 ≤ G.degree v).card) :
    ∃ (p : ℕ) (v : Fin (p + 1) → V),
      3 ≤ p ∧ Function.Injective v ∧
      (∀ i : ℕ, (hi : i < p) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩)) ∧
      G.degree (v ⟨0, by omega⟩) = 1 ∧
      G.degree (v ⟨p, by omega⟩) = 1 ∧
      (∀ i : ℕ, 0 < i → (hi : i < p) → 2 ≤ G.degree (v ⟨i, by omega⟩)) ∧
      (∀ x : V, x ∉ (Finset.univ : Finset (Fin (p + 1))).image v → G.degree x = 1) := by
  classical
  set C : Finset V := Finset.univ.filter fun v : V => 2 ≤ G.degree v
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨par, hpar⟩ := AMLTree.rooting ht c0
  -- Every u ∈ C.erase c0 has par u ∈ C!
  have hC_closed : ∀ u ∈ C.erase c0, par u ∈ C := by
    intro u hu
    obtain ⟨huc0, _⟩ := Finset.mem_erase.mp hu
    by_cases hpc0 : par u = c0
    · exact hpc0 ▸ hc0
    · have h1 : G.Adj (par u) u := (hpar.adj u huc0).symm
      have h2 : G.Adj (par u) (par (par u)) := hpar.adj (par u) hpc0
      have hne : u ≠ par (par u) := by
        intro hEq
        have hl : AMLTree.line par u = AMLTree.line par (par u) := by
          unfold AMLTree.line; rw [← hEq, Sym2.eq_swap]
        exact h1.ne (hpar.inj hl).symm
      have hdeg2 : 2 ≤ G.degree (par u) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc 2 = ({u, par (par u)} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ (G.neighborFinset (par u)).card := Finset.card_le_card (by
            intro w hw; simp at hw; rcases hw with rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr h1
            · exact (G.mem_neighborFinset _ _).mpr h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2⟩
  -- Hence C.filter (G.Adj v) has size = (if v = c0 then 0 else 1) + ((C.erase c0).filter (par · = v)).card
  have hC_deg_eq : ∀ v ∈ C, (C.filter (G.Adj v)).card =
      (if v = c0 then 0 else 1) + ((C.erase c0).filter fun u => par u = v).card := by
    intro v hvC
    by_cases hvc0 : v = c0
    · subst hvc0
      rw [ite_eq_left rfl, zero_add]
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨huC, hadj⟩
        exact ⟨⟨hadj.ne.symm, huC⟩, hpar.near u hadj.symm⟩
      · rintro ⟨⟨huc0, huC⟩, hpu⟩
        exact ⟨huC, (hpu ▸ hpar.adj u huc0).symm⟩
    · rw [ite_eq_right hvc0]
      have hpar_mem : par v ∈ C.filter (G.Adj v) :=
        Finset.mem_filter.mpr ⟨hC_closed v (Finset.mem_erase.mpr ⟨hvc0, hvC⟩), hpar.adj v hvc0⟩
      rw [← Finset.card_erase_add_one hpar_mem, Nat.add_comm _ 1]
      congr 2; ext u; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hune, huC, hadj⟩
        have hpu : par u = v := hpar.back v u hadj (Ne.symm hune)
        have huc0 : u ≠ c0 := by
          intro hEq; subst hEq
          exact hune (hpar.near v hadj).symm
        exact ⟨⟨huc0, huC⟩, hpu⟩
      · rintro ⟨⟨huc0, huC⟩, hpu⟩
        have hadj : G.Adj v u := (hpu ▸ hpar.adj u huc0).symm
        have hune : u ≠ par v := by
          intro hEq
          have hl : AMLTree.line par u = AMLTree.line par v := by
            unfold AMLTree.line; rw [hpu, ← hEq, Sym2.eq_swap]
          exact hadj.ne (hpar.inj hl).symm
        exact ⟨hune, huC, hadj⟩
  have hC_sum : 2 * C.card ≤ (∑ v ∈ C, (C.filter (G.Adj v)).card) + 2 := by
    have hsum1 : ∑ v ∈ C, (C.filter (G.Adj v)).card =
        (∑ v ∈ C, if v = c0 then 0 else 1) + ∑ v ∈ C, ((C.erase c0).filter fun u => par u = v).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => hC_deg_eq v hv
    have h1 : (∑ v ∈ C, if v = c0 then (0 : ℕ) else 1) = C.card - 1 := by
      rw [← Finset.add_sum_erase C _ hc0, ite_eq_left rfl, zero_add]
      have : ∀ x ∈ C.erase c0, (if x = c0 then (0 : ℕ) else 1) = 1 := fun x hx =>
        ite_eq_right (Finset.mem_erase.mp hx).1
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hc0]
    have h2 : ∑ v ∈ C, ((C.erase c0).filter fun u => par u = v).card = (C.erase c0).card := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := C.erase c0) (t := C) (g := par)
        (fun u hu => hC_closed u hu) (fun _ => (1 : ℕ))
      simpa using hf
    rw [hsum1, h1, h2, Finset.card_erase_of_mem hc0]
    omega
  have hC_deg2 : ∀ v ∈ C, (C.filter (G.Adj v)).card ≤ 2 := by
    intro v hv
    have heq : C.filter (G.Adj v) = Finset.univ.filter fun u : V => G.Adj v u ∧ 2 ≤ G.degree u := by
      ext u; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [heq]; exact hcat v (Finset.mem_filter.mp hv).2
  set k := C.card
  obtain ⟨π, hπ_inj, hπ_mem, hπ_surj, hπ_adj⟩ :=
    path_enum_of_induced_tree ht.isAcyclic C ⟨c0, hc0⟩ hC_deg2 hC_sum
  have hk : 2 ≤ k := hC2
  have hmin : ∀ x : V, 1 ≤ G.degree x := by
    intro x
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨w⟩ := ht.connected x y
    cases w with
    | nil => exact (hy rfl).elim
    | @cons _ b _ hxb _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hxb⟩
  -- Pick leaf v0 adjacent to π 0 (distinct from π 1)
  have hdeg0 : 2 ≤ G.degree (π ⟨0, by omega⟩) := (Finset.mem_filter.mp (hπ_mem ⟨0, by omega⟩)).2
  have hcard0 : 1 ≤ ((G.neighborFinset (π ⟨0, by omega⟩)).erase (π ⟨1, by omega⟩)).card := by
    have h1 : π ⟨1, by omega⟩ ∈ G.neighborFinset (π ⟨0, by omega⟩) :=
      (G.mem_neighborFinset _ _).mpr ((hπ_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
    rw [Finset.card_erase_of_mem h1, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨v0, hv0_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard0)
  obtain ⟨hv0_ne1, hv0_adj'⟩ := Finset.mem_erase.mp hv0_mem
  have hv0_adj : G.Adj (π ⟨0, by omega⟩) v0 := (G.mem_neighborFinset _ _).mp hv0_adj'
  have hv0_deg1 : G.degree v0 = 1 := by
    have hnotC : v0 ∉ C := by
      intro hv0C
      obtain ⟨j, rfl⟩ := hπ_surj v0 hv0C
      have := (hπ_adj ⟨0, by omega⟩ j).mp hv0_adj; dsimp only at this
      exact hv0_ne1 (congrArg π (Fin.ext (by (try dsimp only); omega)))
    have hlt2 : ¬ 2 ≤ G.degree v0 := fun h => hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hmin v0; omega
  -- Pick leaf vp adjacent to π (k - 1) (distinct from π (k - 2))
  have hdegL : 2 ≤ G.degree (π ⟨k - 1, by omega⟩) := (Finset.mem_filter.mp (hπ_mem ⟨k - 1, by omega⟩)).2
  have hcardL : 1 ≤ ((G.neighborFinset (π ⟨k - 1, by omega⟩)).erase (π ⟨k - 2, by omega⟩)).card := by
    have h1 : π ⟨k - 2, by omega⟩ ∈ G.neighborFinset (π ⟨k - 1, by omega⟩) :=
      (G.mem_neighborFinset _ _).mpr ((hπ_adj ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩).mpr (Or.inr (by dsimp only; omega)))
    rw [Finset.card_erase_of_mem h1, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨vp, hvp_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcardL)
  obtain ⟨hvp_ne, hvp_adj'⟩ := Finset.mem_erase.mp hvp_mem
  have hvp_adj : G.Adj (π ⟨k - 1, by omega⟩) vp := (G.mem_neighborFinset _ _).mp hvp_adj'
  have hvp_deg1 : G.degree vp = 1 := by
    have hnotC : vp ∉ C := by
      intro hvpC
      obtain ⟨j, rfl⟩ := hπ_surj vp hvpC
      have := (hπ_adj ⟨k - 1, by omega⟩ j).mp hvp_adj; dsimp only at this
      exact hvp_ne (congrArg π (Fin.ext (by (try dsimp only); omega)))
    have hlt2 : ¬ 2 ≤ G.degree vp := fun h => hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hmin vp; omega
  have hv0_ne_vp : v0 ≠ vp := by
    intro hEq
    have hnbr : (G.neighborFinset v0).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hv0_deg1]
    have h1 : π ⟨0, by omega⟩ ∈ G.neighborFinset v0 := (G.mem_neighborFinset _ _).mpr hv0_adj.symm
    have h2 : π ⟨k - 1, by omega⟩ ∈ G.neighborFinset v0 := (G.mem_neighborFinset _ _).mpr (hEq ▸ hvp_adj.symm)
    have hEq2 := Finset.card_le_one.mp (le_of_eq hnbr) _ h1 _ h2
    have := congrArg Fin.val (hπ_inj hEq2); dsimp only at this; omega
  set p := k + 1
  let v : Fin (p + 1) → V := fun i =>
    if hi0 : i.1 = 0 then v0
    else if hip : i.1 = p then vp
    else π ⟨i.1 - 1, by omega⟩
  refine ⟨p, v, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · omega
    · by_cases hbp : b.1 = p
      · simp only [v, dite_eq_left ha0, dite_eq_right hb0, dite_eq_left hbp] at hab
        exact (hv0_ne_vp hab).elim
      · simp only [v, dite_eq_left ha0, dite_eq_right hb0, dite_eq_right hbp] at hab
        have := (Finset.mem_filter.mp (hπ_mem ⟨b.1 - 1, by omega⟩)).2; rw [← hab] at this; omega
    · by_cases hap : a.1 = p
      · simp only [v, dite_eq_right ha0, dite_eq_left hap, dite_eq_left hb0] at hab
        exact (hv0_ne_vp hab.symm).elim
      · simp only [v, dite_eq_right ha0, dite_eq_right hap, dite_eq_left hb0] at hab
        have := (Finset.mem_filter.mp (hπ_mem ⟨a.1 - 1, by omega⟩)).2; rw [hab] at this; omega
    · by_cases hap : a.1 = p <;> by_cases hbp : b.1 = p
      · omega
      · simp only [v, dite_eq_right ha0, dite_eq_left hap, dite_eq_right hb0, dite_eq_right hbp] at hab
        have := (Finset.mem_filter.mp (hπ_mem ⟨b.1 - 1, by omega⟩)).2; rw [← hab] at this; omega
      · simp only [v, dite_eq_right ha0, dite_eq_right hap, dite_eq_right hb0, dite_eq_left hbp] at hab
        have := (Finset.mem_filter.mp (hπ_mem ⟨a.1 - 1, by omega⟩)).2; rw [hab] at this; omega
      · simp only [v, dite_eq_right ha0, dite_eq_right hap, dite_eq_right hb0, dite_eq_right hbp] at hab
        have := congrArg Fin.val (hπ_inj hab); dsimp only at this; omega
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [v, dite_eq_left rfl, dite_eq_right (by omega : 1 ≠ 0), dite_eq_right (by omega : 1 ≠ p)]
      exact hv0_adj.symm
    · by_cases hik : i = k
      · subst i
        simp only [v, dite_eq_right (by omega : k ≠ 0), dite_eq_right (by omega : k ≠ p),
          dite_eq_right (by omega : k + 1 ≠ 0), dite_eq_left (by omega : k + 1 = p)]
        exact hvp_adj
      · simp only [v, dite_eq_right hi0, dite_eq_right (by omega : i ≠ p),
          dite_eq_right (by omega : i + 1 ≠ 0), dite_eq_right (by omega : i + 1 ≠ p)]
        exact (hπ_adj ⟨i - 1, by omega⟩ ⟨i, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  · simp only [v, dite_eq_left rfl]; exact hv0_deg1
  · change G.degree (if hi0 : p = 0 then v0 else if hip : p = p then vp else π ⟨p - 1, by omega⟩) = 1
    rw [dite_eq_right (by omega : p ≠ 0), dite_eq_left rfl]; exact hvp_deg1
  · intro i hi0 hip
    change 2 ≤ G.degree (if hi0' : i = 0 then v0 else if hip' : i = p then vp else π ⟨i - 1, by omega⟩)
    rw [dite_eq_right (by omega : i ≠ 0), dite_eq_right (by omega : i ≠ p)]
    exact (Finset.mem_filter.mp (hπ_mem ⟨i - 1, by omega⟩)).2
  · intro x hx
    have hnotC : x ∉ C := by
      intro hxC
      obtain ⟨j, rfl⟩ := hπ_surj x hxC
      apply hx
      refine Finset.mem_image.mpr ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [v, dite_eq_right (by omega : j.1 + 1 ≠ 0), dite_eq_right (by omega : j.1 + 1 ≠ p),
        Nat.add_sub_cancel]
    have hlt2 : ¬ 2 ≤ G.degree x := fun h => hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hmin x; omega

set_option maxHeartbeats 600000 in
lemma caterpillar_antimagic {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hcat : ∀ v : V, 2 ≤ G.degree v →
      (Finset.univ.filter fun u : V => G.Adj v u ∧ 2 ≤ G.degree u).card ≤ 2) :
    IsAntimagicG G := by
  classical
  set C : Finset V := Finset.univ.filter fun v : V => 2 ≤ G.degree v
  by_cases hC1 : C.card ≤ 1
  · have hsp : (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card ≤ 1 := by
      calc (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card
          ≤ C.card := Finset.card_le_card (fun v hv => by
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega)
        _ ≤ 1 := hC1
    obtain ⟨f, hf⟩ := spider_strongly_antimagic (Fintype.card V) V G rfl ht hn hsp
    exact ⟨f, hf.1, hf.2.1⟩
  · obtain ⟨p, v, hp3, hv_inj, hv_adj, hv0_deg, hvp_deg, hv_mid_deg, hout_deg⟩ :=
      caterpillar_spine_extract ht hn hcat (show 2 ≤ C.card by omega)
    set m := G.edgeFinset.card
    have hm_eq : m + 1 = Fintype.card V := ht.card_edgeFinset
    let Pset : Finset V := (Finset.univ : Finset (Fin (p + 1))).image v
    have hP_card : Pset.card = p + 1 := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have hpm : p ≤ m := by
      have : Pset.card ≤ Fintype.card V := Finset.card_le_univ Pset; omega
    let r0 : V := v ⟨0, by omega⟩
    obtain ⟨par, hpar⟩ := AMLTree.rooting ht r0
    -- Parent along spine path v_0 - v_1 - ... - v_p
    have hpar_v : ∀ i : ℕ, (hi : i < p) → par (v ⟨i + 1, by omega⟩) = v ⟨i, by omega⟩ := by
      intro i
      induction i with
      | zero => intro hi; exact hpar.near (v ⟨1, by omega⟩) (hv_adj 0 hi).symm
      | succ k ih =>
        intro hi
        have hpk := ih (by omega)
        have hne : par (v ⟨k + 1, by omega⟩) ≠ v ⟨k + 2, by omega⟩ := by
          rw [hpk]; intro h; have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        exact hpar.back _ _ (hv_adj (k + 1) hi) hne
    -- Every leaf x ∉ Pset has par x = v k for some 1 ≤ k ≤ p - 1, and kids x = ∅!
    let B : Finset V := (Finset.univ : Finset V) \ Pset
    have hB_card : B.card = m - p := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Pset), Finset.card_univ, hP_card]; omega
    have hB_par : ∀ x ∈ B, ∃ (k : ℕ) (hk : k ∈ Finset.Icc 1 (p - 1)), par x = v ⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩ := by
      intro x hxB
      have hxP : x ∉ Pset := (Finset.mem_sdiff.mp hxB).2
      have hx0 : x ≠ r0 := fun h => hxP (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
      have hadj : G.Adj x (par x) := hpar.adj x hx0
      have hpar_deg2 : 2 ≤ G.degree (par x) := by
        by_contra hlt
        have h1 : (G.neighborFinset (par x)).card ≤ 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
        -- par x ≠ r0 (otherwise r0 has neighbors x and v 1, deg ≥ 2!)
        by_cases hpr0 : par x = r0
        · have hm1 : x ∈ G.neighborFinset r0 := (G.mem_neighborFinset _ _).mpr (hpr0 ▸ hadj.symm)
          have hm2 : v ⟨1, by omega⟩ ∈ G.neighborFinset r0 := (G.mem_neighborFinset _ _).mpr (hv_adj 0 (by omega))
          have hEq := Finset.card_le_one.mp (hpr0 ▸ h1) _ hm1 _ hm2
          exact hxP (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, hEq.symm⟩)
        · have hm1 : x ∈ G.neighborFinset (par x) := (G.mem_neighborFinset _ _).mpr hadj.symm
          have hm2 : par (par x) ∈ G.neighborFinset (par x) := (G.mem_neighborFinset _ _).mpr (hpar.adj _ hpr0)
          have hEq := Finset.card_le_one.mp h1 _ hm1 _ hm2
          have hl : AMLTree.line par x = AMLTree.line par (par x) := by
            unfold AMLTree.line; rw [← hEq, Sym2.eq_swap]
          exact hadj.ne (hpar.inj hl)
      have hparP : par x ∈ Pset := by
        by_contra hnotP
        have := hout_deg (par x) hnotP; omega
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hparP
      have hj0 : j.1 ≠ 0 := by intro h; rw [← hj, show j = ⟨0, by omega⟩ from Fin.ext h] at hpar_deg2; omega
      have hjp : j.1 ≠ p := by intro h; rw [← hj, show j = ⟨p, by omega⟩ from Fin.ext h] at hpar_deg2; omega
      exact ⟨j.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj.symm⟩
    let legs : ℕ → Finset V := fun k =>
      if hk : k < p + 1 then B.filter fun x => par x = v ⟨k, hk⟩ else ∅
    have hkids_B : ∀ x ∈ B, AMLTree.kids par (AMLTree.nr r0) x = ∅ := by
      intro x hxB
      have hxP : x ∉ Pset := (Finset.mem_sdiff.mp hxB).2
      have hx0 : x ≠ r0 := fun h => hxP (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
      have hc := hpar.count x
      rw [ite_eq_right hx0, hout_deg x hxP] at hc
      exact Finset.card_eq_zero.mp (by omega)
    have hkids_v0 : AMLTree.kids par (AMLTree.nr r0) r0 = {v ⟨1, by omega⟩} := by
      have h1 : v ⟨1, by omega⟩ ∈ AMLTree.kids par (AMLTree.nr r0) r0 :=
        Finset.mem_filter.mpr ⟨(AMLTree.mem_nr _).mpr (fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega), hpar_v 0 (by omega)⟩
      have hc := hpar.count r0
      rw [ite_eq_left rfl, zero_add] at hc
      have hcard1 : (AMLTree.kids par (AMLTree.nr r0) r0).card = 1 := hc.trans hv0_deg
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      rw [hw] at h1 ⊢; rw [Finset.mem_singleton.mp h1]
    have hkids_vp : AMLTree.kids par (AMLTree.nr r0) (v ⟨p, by omega⟩) = ∅ := by
      have hne : v ⟨p, by omega⟩ ≠ r0 := fun h => by
        have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
      have hc := hpar.count (v ⟨p, by omega⟩)
      rw [ite_eq_right hne, hvp_deg] at hc
      exact Finset.card_eq_zero.mp (by omega)
    have hkids_mid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p),
        AMLTree.kids par (AMLTree.nr r0) (v ⟨k, by omega⟩) =
          insert (v ⟨k + 1, by omega⟩) (legs k) := by
      intro k hk1 hkp; ext u
      simp only [AMLTree.kids, AMLTree.mem_nr, Finset.mem_filter, Finset.mem_insert,
        legs, dite_eq_left (by omega : k < p + 1), B, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu0, hpu⟩
        by_cases huP : u ∈ Pset
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huP
          have hj0 : j.1 ≠ 0 := fun h => hu0 (congrArg v (Fin.ext h))
          have hpj : par (v j) = v ⟨j.1 - 1, by omega⟩ := by
            have h := hpar_v (j.1 - 1) (by omega)
            have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext (by (try dsimp only); omega)
            rwa [hfin] at h
          rw [hpj] at hpu
          have := congrArg Fin.val (hv_inj hpu); dsimp only at this
          left; exact congrArg v (Fin.ext (by (try dsimp only); omega))
        · exact Or.inr ⟨huP, hpu⟩
      · rintro (rfl | ⟨huP, hpu⟩)
        · exact ⟨fun h => by have := congrArg Fin.val (hv_inj h); dsimp only at this; omega,
            hpar_v k hkp⟩
        · exact ⟨fun h => huP (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩), hpu⟩
    have hlegs_card : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p),
        (legs k).card = G.degree (v ⟨k, by omega⟩) - 2 := by
      intro k hk1 hkp
      have hne : v ⟨k, by omega⟩ ≠ r0 := fun h => by
        have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
      have hnot_leg : v ⟨k + 1, by omega⟩ ∉ legs k := by
        simp only [legs, dite_eq_left (by omega : k < p + 1), B, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro h; exact h.1 (Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hc := hpar.count (v ⟨k, by omega⟩)
      rw [ite_eq_right hne, hkids_mid k hk1 hkp, Finset.card_insert_of_notMem hnot_leg] at hc
      omega
    -- Run Step 1!
    let deg : ℕ → ℕ := fun k => if hk : k < p + 1 then G.degree (v ⟨k, hk⟩) else 0
    have hdeg_eq : ∀ (k : ℕ) (hk : k < p + 1), deg k = G.degree (v ⟨k, hk⟩) := fun k hk =>
      dite_eq_left hk
    obtain ⟨h_stab, h_form, h_Ueq, h_Uchar, h_Ucomp, h_rphi, h_rflbl,
      h_iphi, h_iflbl, h_disj⟩ := catStep1_invariant m p deg hp3 hpm p (by omega) le_rfl
    set phi := (catStep1 m p deg p).1
    set flbl := (catStep1 m p deg p).2.1
    set U := (catStep1 m p deg p).2.2
    -- Every k ∈ U has (legs k).card = 1; pick its unique leg lightLeg k
    have hU_leg1 : ∀ k ∈ U, (legs k).card = 1 := by
      intro k hk
      obtain ⟨hk1, hk2, hdk, _⟩ := h_Uchar k hk
      rw [hlegs_card k hk1 (by omega), ← hdeg_eq k (by omega), hdk]
    have hU_sub_mid : U ⊆ Finset.Icc 1 (p - 1) := fun k hk => by
      obtain ⟨hk1, hk2, _⟩ := h_Uchar k hk; exact Finset.mem_Icc.mpr ⟨hk1, by omega⟩
    let lightLeg : ℕ → V := fun k =>
      if hk : k ∈ U then Classical.choose (Finset.card_eq_one.mp (hU_leg1 k hk)) else r0
    have hlight_eq : ∀ k (hk : k ∈ U), legs k = {lightLeg k} := fun k hk => by
      simp only [lightLeg, dite_eq_left hk]
      exact Classical.choose_spec (Finset.card_eq_one.mp (hU_leg1 k hk))
    have hlight_mem : ∀ k (hk : k ∈ U), lightLeg k ∈ legs k := fun k hk => by
      rw [hlight_eq k hk]; exact Finset.mem_singleton_self _
    have hlight_B : ∀ k (hk : k ∈ U), lightLeg k ∈ B := fun k hk => by
      have hm := hlight_mem k hk
      obtain ⟨_, hk2, _⟩ := h_Uchar k hk
      simp only [legs, dite_eq_left (by omega : k < p + 1), Finset.mem_filter] at hm
      exact hm.1
    have hlight_par : ∀ k (hk : k ∈ U), par (lightLeg k) = v ⟨k, by
        obtain ⟨_, hk2, _⟩ := h_Uchar k hk; omega⟩ := fun k hk => by
      have hm := hlight_mem k hk
      obtain ⟨_, hk2, _⟩ := h_Uchar k hk
      simp only [legs, dite_eq_left (by omega : k < p + 1), Finset.mem_filter] at hm
      exact hm.2
    have hlight_inj : Set.InjOn lightLeg U := by
      intro a ha b hb hab
      obtain ⟨_, ha2, _⟩ := h_Uchar a ha
      obtain ⟨_, hb2, _⟩ := h_Uchar b hb
      have h1 := hlight_par a ha
      have h2 := hlight_par b hb
      rw [hab] at h1
      have := congrArg Fin.val (hv_inj (h1.symm.trans h2)); dsimp only at this; exact this
    let F0 : Finset V := U.image lightLeg
    have hF0_sub : F0 ⊆ B := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hlight_B k hk
    have hF0_card : F0.card = U.card := Finset.card_image_of_injOn hlight_inj
    have hU_le_B : U.card ≤ m - p := by
      rw [← hB_card, ← hF0_card]; exact Finset.card_le_card hF0_sub
    -- Heavy vertices W and remaining legs E2 = B \ F0
    let W : Finset ℕ := (Finset.Icc 1 (p - 1)).filter fun k => 3 ≤ deg k ∧ k ∉ U
    let E2 : Finset V := B \ F0
    have hE2_card : E2.card = m - p - U.card := by
      rw [Finset.card_sdiff_of_subset hF0_sub, hB_card, hF0_card]
    have hW_leg_pos : ∀ k ∈ W, (legs k).Nonempty := by
      intro k hk
      obtain ⟨hkIcc, hdk, _⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hkIcc
      rw [← Finset.card_pos, hlegs_card k hk1 (by omega), ← hdeg_eq k (by omega)]; omega
    let lastLeg : ℕ → V := fun k =>
      if hk : k ∈ W then Classical.choose (hW_leg_pos k hk) else r0
    have hlast_mem : ∀ k (hk : k ∈ W), lastLeg k ∈ legs k := fun k hk => by
      simp only [lastLeg, dite_eq_left hk]; exact Classical.choose_spec (hW_leg_pos k hk)
    have hlast_B : ∀ k (hk : k ∈ W), lastLeg k ∈ B := fun k hk => by
      have hm := hlast_mem k hk
      have hkp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      simp only [legs, dite_eq_left (by omega : k < p + 1), Finset.mem_filter] at hm
      exact hm.1
    have hlast_par : ∀ k (hk : k ∈ W), par (lastLeg k) = v ⟨k, by
        have hkp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega⟩ := fun k hk => by
      have hm := hlast_mem k hk
      have hkp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      simp only [legs, dite_eq_left (by omega : k < p + 1), Finset.mem_filter] at hm
      exact hm.2
    have hlast_E2 : ∀ k (hk : k ∈ W), lastLeg k ∈ E2 := by
      intro k hk
      refine Finset.mem_sdiff.mpr ⟨hlast_B k hk, ?_⟩
      intro hF
      obtain ⟨a, haU, haeq⟩ := Finset.mem_image.mp hF
      obtain ⟨_, ha2, _⟩ := h_Uchar a haU
      have hkp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have h1 := hlight_par a haU
      have h2 := hlast_par k hk
      rw [haeq] at h1
      have hka : a = k := by have := congrArg Fin.val (hv_inj (h1.symm.trans h2)); dsimp only at this; exact this
      exact (Finset.mem_filter.mp hk).2.2 (hka ▸ haU)
    have hlast_inj : Set.InjOn lastLeg W := by
      intro a ha b hb hab
      have hap := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hbp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have h1 := hlast_par a ha
      have h2 := hlast_par b hb
      rw [hab] at h1
      have := congrArg Fin.val (hv_inj (h1.symm.trans h2)); dsimp only at this; exact this
    let E2last : Finset V := W.image lastLeg
    let E2rest : Finset V := E2 \ E2last
    have hE2last_sub : E2last ⊆ E2 := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hlast_E2 k hk
    have hE2last_card : E2last.card = W.card := Finset.card_image_of_injOn hlast_inj
    have hW_le_E2 : W.card ≤ E2.card := by rw [← hE2last_card]; exact Finset.card_le_card hE2last_sub
    -- Step 2: label E2rest with Icc lo (hi - W.card)
    set lo := (p + 1) / 2 + U.card + 1
    set hi := m - p / 2
    have hlo_hi : hi + 1 - lo = E2.card := by omega
    have hE2rest_card : E2rest.card = (Finset.Icc lo (hi - W.card)).card := by
      rw [Finset.card_sdiff_of_subset hE2last_sub, hE2last_card, Nat.card_Icc]; omega
    let eqRest : ↥E2rest ≃ ↥(Finset.Icc lo (hi - W.card)) := Finset.equivOfCardEq hE2rest_card
    let Lrest : V → ℕ := fun x => if hx : x ∈ E2rest then (eqRest ⟨x, hx⟩).1 else 0
    have hLrest_range : ∀ x (hx : x ∈ E2rest), lo ≤ Lrest x ∧ Lrest x ≤ hi - W.card := by
      intro x hx; simp only [Lrest, dite_eq_left hx]; exact Finset.mem_Icc.mp (eqRest ⟨x, hx⟩).2
    have hLrest_inj : Set.InjOn Lrest E2rest := by
      intro x hx y hy hxy
      have hx' : Lrest x = (eqRest ⟨x, hx⟩).1 := dite_eq_left hx
      have hy' : Lrest y = (eqRest ⟨y, hy⟩).1 := dite_eq_left hy
      rw [hx', hy'] at hxy
      exact congrArg Subtype.val (eqRest.injective (Subtype.ext hxy))
    -- Step 3: sort W by accumulated sum using exists_monotone_equiv
    let partSum : ↥W → ℕ := fun k =>
      phi k.1 + phi (k.1 + 1) + ∑ x ∈ (legs k.1).erase (lastLeg k.1), Lrest x
    obtain ⟨ew, hew_mono⟩ := exists_monotone_equiv partSum
    have hW_card_ft : Fintype.card ↥W = W.card := Fintype.card_coe W
    let rankW : ℕ → ℕ := fun k =>
      if hk : k ∈ W then (ew.symm ⟨k, hk⟩).1 else 0
    have hrankW_lt : ∀ k ∈ W, rankW k < W.card := fun k hk => by
      simp only [rankW, dite_eq_left hk]; have := (ew.symm ⟨k, hk⟩).2; omega
    have hrankW_inj : Set.InjOn rankW W := by
      intro a ha b hb hab
      have ha' : rankW a = (ew.symm ⟨a, ha⟩).1 := dite_eq_left ha
      have hb' : rankW b = (ew.symm ⟨b, hb⟩).1 := dite_eq_left hb
      rw [ha', hb'] at hab
      exact congrArg Subtype.val (ew.symm.injective (Fin.ext hab))
    have hrankW_mono : ∀ (a : ℕ) (ha : a ∈ W) (b : ℕ) (hb : b ∈ W), rankW a < rankW b →
        partSum ⟨a, ha⟩ ≤ partSum ⟨b, hb⟩ := by
      intro a ha b hb hlt
      have ha' : rankW a = (ew.symm ⟨a, ha⟩).1 := dite_eq_left ha
      have hb' : rankW b = (ew.symm ⟨b, hb⟩).1 := dite_eq_left hb
      rw [ha', hb'] at hlt
      have h := hew_mono (show ew.symm ⟨a, ha⟩ ≤ ew.symm ⟨b, hb⟩ from Nat.le_of_lt hlt)
      simpa using h
    -- Assemble full vertex-indexed edge labeling L on nr r0
    let idxP : V → ℕ := fun x =>
      if hx : x ∈ Pset then (Classical.choose (Finset.mem_image.mp hx)).1 else 0
    have hidxP : ∀ i : Fin (p + 1), idxP (v i) = i.1 := by
      intro i; have hm : v i ∈ Pset := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [idxP, dite_eq_left hm]
      exact congrArg Fin.val (hv_inj (Classical.choose_spec (Finset.mem_image.mp hm)).2)
    let kOfF0 : V → ℕ := fun x =>
      if hx : x ∈ F0 then Classical.choose (Finset.mem_image.mp hx) else 0
    have hkOfF0 : ∀ k (hk : k ∈ U), kOfF0 (lightLeg k) = k := by
      intro k hk; have hm : lightLeg k ∈ F0 := Finset.mem_image.mpr ⟨k, hk, rfl⟩
      simp only [kOfF0, dite_eq_left hm]
      have hsp := Classical.choose_spec (Finset.mem_image.mp hm)
      exact hlight_inj hsp.1 hk hsp.2
    let kOfLast : V → ℕ := fun x =>
      if hx : x ∈ E2last then Classical.choose (Finset.mem_image.mp hx) else 0
    have hkOfLast : ∀ k (hk : k ∈ W), kOfLast (lastLeg k) = k := by
      intro k hk; have hm : lastLeg k ∈ E2last := Finset.mem_image.mpr ⟨k, hk, rfl⟩
      simp only [kOfLast, dite_eq_left hm]
      have hsp := Classical.choose_spec (Finset.mem_image.mp hm)
      exact hlast_inj hsp.1 hk hsp.2
    let L : V → ℕ := fun x =>
      if x ∈ Pset then phi (idxP x)
      else if x ∈ F0 then flbl (kOfF0 x)
      else if x ∈ E2last then hi - W.card + 1 + rankW (kOfLast x)
      else Lrest x
    have hL_v : ∀ i : Fin (p + 1), L (v i) = phi i.1 := by
      intro i; have hm : v i ∈ Pset := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [L, ite_eq_left hm, hidxP]
    have hL_light : ∀ k (hk : k ∈ U), L (lightLeg k) = flbl k := by
      intro k hk
      have h1 : lightLeg k ∉ Pset := (Finset.mem_sdiff.mp (hlight_B k hk)).2
      have h2 : lightLeg k ∈ F0 := Finset.mem_image.mpr ⟨k, hk, rfl⟩
      simp only [L, ite_eq_right h1, ite_eq_left h2, hkOfF0 k hk]
    have hL_last : ∀ k (hk : k ∈ W), L (lastLeg k) = hi - W.card + 1 + rankW k := by
      intro k hk
      have h1 : lastLeg k ∉ Pset := (Finset.mem_sdiff.mp (hlast_B k hk)).2
      have h2 : lastLeg k ∉ F0 := (Finset.mem_sdiff.mp (hlast_E2 k hk)).2
      have h3 : lastLeg k ∈ E2last := Finset.mem_image.mpr ⟨k, hk, rfl⟩
      simp only [L, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hkOfLast k hk]
    have hL_rest : ∀ x (hx : x ∈ E2rest), L x = Lrest x := by
      intro x hx
      have hxE2 : x ∈ E2 := (Finset.mem_sdiff.mp hx).1
      have h3 : x ∉ E2last := (Finset.mem_sdiff.mp hx).2
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hxE2).1
      have h2 : x ∉ F0 := (Finset.mem_sdiff.mp hxE2).2
      have h1 : x ∉ Pset := (Finset.mem_sdiff.mp hxB).2
      simp only [L, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    -- Helper: every x ∈ legs k (for k ∈ W) with x ≠ lastLeg k is in E2rest!
    have hlegs_W_rest : ∀ k (hk : k ∈ W), ∀ x ∈ (legs k).erase (lastLeg k), x ∈ E2rest := by
      intro k hk x hx
      obtain ⟨hxne, hxleg⟩ := Finset.mem_erase.mp hx
      have hkp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      simp only [legs, dite_eq_left (by omega : k < p + 1), Finset.mem_filter] at hxleg
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxleg.1, ?_⟩, ?_⟩
      · intro hxF0
        obtain ⟨a, haU, haeq⟩ := Finset.mem_image.mp hxF0
        obtain ⟨_, ha2, _⟩ := h_Uchar a haU
        have h1 := hlight_par a haU; rw [haeq, hxleg.2] at h1
        have hka : k = a := by have := congrArg Fin.val (hv_inj h1); dsimp only at this; exact this
        exact (Finset.mem_filter.mp hk).2.2 (hka ▸ haU)
      · intro hxL
        obtain ⟨a, haW, haeq⟩ := Finset.mem_image.mp hxL
        have hap := (Finset.mem_Icc.mp (Finset.mem_filter.mp haW).1).2
        have h1 := hlast_par a haW; rw [haeq, hxleg.2] at h1
        have hka : k = a := by have := congrArg Fin.val (hv_inj h1); dsimp only at this; exact this
        exact hxne (hka ▸ haeq.symm)
    -- Step 1 inequalities on phi (Lemma 2 of paper)
    have hphi_E0 : ∀ j, 1 ≤ j → j ≤ p → j % 2 = p % 2 → 1 ≤ phi j ∧ phi j ≤ lo - 1 := by
      intro j hj1 hjp hjpar
      have := h_rphi j hj1 hjp hjpar
      rw [ite_eq_left rfl] at this; omega
    have hphi_E1 : ∀ j, 1 ≤ j → j ≤ p → j % 2 ≠ p % 2 → hi + 1 ≤ phi j ∧ phi j ≤ m := by
      intro j hj1 hjp hjnpar
      have := (h_form j hj1 hjp).2 hjnpar; omega
    have hflbl_range : ∀ k ∈ U, 1 ≤ flbl k ∧ flbl k ≤ lo - 1 := by
      intro k hk; have := h_rflbl k hk; rw [ite_eq_left rfl] at this; omega
    have hphi_step2 : ∀ a, 1 ≤ a → a + 2 ≤ p → phi a < phi (a + 2) := by
      intro a ha1 ha2
      by_cases hpar' : a % 2 = p % 2
      · have h1 := (h_form a ha1 (by omega)).1 hpar'
        have h2 := (h_form (a + 2) (by omega) ha2).1 (by omega)
        have hU_mono : ∀ r, 1 ≤ r → r < p →
            (catStep1 m p deg r).2.2 ⊆ (catStep1 m p deg (r + 1)).2.2 := by
          intro r hr1 hrp
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero => exact Subset.rfl
            | succ r'' => exact (catStep1_succ_stable m p deg r'').2.1
        have hsub : (catStep1 m p deg a).2.2 ⊆ (catStep1 m p deg (a + 2)).2.2 :=
          (hU_mono a ha1 (by omega)).trans (hU_mono (a + 1) (by omega) (by omega))
        have hcle := Finset.card_le_card hsub
        rw [h1, h2]; omega
      · have h1 := (h_form a ha1 (by omega)).2 hpar'
        have h2 := (h_form (a + 2) (by omega) ha2).2 (by omega)
        rw [h1, h2]; omega
    have hsum_bounds : ∀ a, 1 ≤ a → a < p →
        hi + 2 ≤ phi a + phi (a + 1) ∧ phi a + phi (a + 1) ≤ m + lo - 1 := by
      intro a ha1 hap
      by_cases hpar' : a % 2 = p % 2
      · have h1 := (h_form a ha1 (by omega)).1 hpar'
        have h2 := (h_form (a + 1) (by omega) (by omega)).2 (by omega)
        have hsub : (catStep1 m p deg a).2.2 ⊆ U := (h_stab a ha1 (by omega)).2.1
        have hcle := Finset.card_le_card hsub
        rw [h1, h2]; omega
      · have h1 := (h_form a ha1 (by omega)).2 hpar'
        have h2 := (h_form (a + 1) (by omega) (by omega)).1 (by omega)
        have hsub : (catStep1 m p deg (a + 1)).2.2 ⊆ U := (h_stab (a + 1) (by omega) (by omega)).2.1
        have hcle := Finset.card_le_card hsub
        rw [h1, h2]; omega
    have hsum_strict : ∀ a b, 1 ≤ a → a < b → b < p →
        phi a + phi (a + 1) < phi b + phi (b + 1) := by
      intro a b ha hab hb
      have hstep : ∀ d, 1 ≤ d → d + 2 ≤ p →
          phi d + phi (d + 1) < phi (d + 1) + phi (d + 2) := fun d hd1 hd2 => by
        have := hphi_step2 d hd1 hd2; omega
      have hrec : ∀ s, a + s ≤ b → phi a + phi (a + 1) ≤ phi (a + s) + phi (a + s + 1) := by
        intro s; induction s with
        | zero => intro _; simp
        | succ s' ihs =>
          intro hs; have h1 := ihs (by omega); have h2 := hstep (a + s') (by omega) (by omega)
          have heq1 : a + (s' + 1) = a + s' + 1 := by omega
          have heq2 : a + s' + 1 + 1 = a + s' + 2 := by omega
          rw [heq1, heq2]; omega
      have h1 := hrec (b - 1 - a) (by omega)
      have h2 := hstep (b - 1) (by omega) (by omega)
      have heq1 : a + (b - 1 - a) = b - 1 := by omega
      have heq2 : b - 1 + 1 = b := by omega
      have heq3 : b - 1 + 2 = b + 1 := by omega
      rw [heq1, heq2] at h1; rw [heq2, heq3] at h2; omega
    -- Check L maps nr r0 injectively into Icc 1 m
    have hL_range : ∀ x ∈ AMLTree.nr r0, 1 ≤ L x ∧ L x ≤ m := by
      intro x hx
      have hx0 : x ≠ r0 := (AMLTree.mem_nr x).mp hx
      by_cases hxP : x ∈ Pset
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxP
        have hi0 : 1 ≤ i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL_v i]
        by_cases hpar' : i.1 % 2 = p % 2
        · have := hphi_E0 i.1 hi0 (by omega) hpar'; omega
        · have := hphi_E1 i.1 hi0 (by omega) hpar'; omega
      · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩
        by_cases hxF0 : x ∈ F0
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxF0
          rw [hL_light k hk]; have := hflbl_range k hk; omega
        · have hxE2 : x ∈ E2 := Finset.mem_sdiff.mpr ⟨hxB, hxF0⟩
          by_cases hxL : x ∈ E2last
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxL
            rw [hL_last k hk]; have := hrankW_lt k hk; omega
          · have hxR : x ∈ E2rest := Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩
            rw [hL_rest x hxR]; have := hLrest_range x hxR; omega
    have hL_inj : Set.InjOn L (AMLTree.nr r0) := by
      intro x hx y hy hxy
      have hx0 : x ≠ r0 := (AMLTree.mem_nr x).mp hx
      have hy0 : y ≠ r0 := (AMLTree.mem_nr y).mp hy
      -- Tag each element of nr r0 into 5 disjoint label bands: E0, F0 (both ≤ lo-1), E2rest ([lo, hi-W]), E2last ([hi-W+1, hi]), E1 ([hi+1, m])
      by_cases hxP : x ∈ Pset <;> by_cases hyP : y ∈ Pset
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxP
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyP
        have hi0 : 1 ≤ i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        have hj0 : 1 ≤ j.1 := by by_contra h; exact hy0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL_v i, hL_v j] at hxy
        by_cases hip : i.1 % 2 = p % 2 <;> by_cases hjp : j.1 % 2 = p % 2
        · have hij := h_iphi (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi0, by omega⟩, hip⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0, by omega⟩, hjp⟩) hxy
          exact congrArg v (Fin.ext hij)
        · have := hphi_E0 i.1 hi0 (by omega) hip; have := hphi_E1 j.1 hj0 (by omega) hjp; omega
        · have := hphi_E1 i.1 hi0 (by omega) hip; have := hphi_E0 j.1 hj0 (by omega) hjp; omega
        · have h1 := (h_form i.1 hi0 (by omega)).2 hip
          have h2 := (h_form j.1 hj0 (by omega)).2 hjp
          exact congrArg v (Fin.ext (by omega))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxP
        have hi0 : 1 ≤ i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL_v i] at hxy
        have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyP⟩
        by_cases hyF0 : y ∈ F0
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hyF0
          rw [hL_light k hk] at hxy
          by_cases hip : i.1 % 2 = p % 2
          · exact (h_disj i.1 hi0 (by omega) hip k hk hxy).elim
          · have := hphi_E1 i.1 hi0 (by omega) hip; have := hflbl_range k hk; omega
        · have hyE2 : y ∈ E2 := Finset.mem_sdiff.mpr ⟨hyB, hyF0⟩
          have hLy_bnd : lo ≤ L y ∧ L y ≤ hi := by
            by_cases hyL : y ∈ E2last
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hyL
              rw [hL_last k hk]; have := hrankW_lt k hk; omega
            · have hyR : y ∈ E2rest := Finset.mem_sdiff.mpr ⟨hyE2, hyL⟩
              rw [hL_rest y hyR]; have := hLrest_range y hyR; omega
          by_cases hip : i.1 % 2 = p % 2
          · have := hphi_E0 i.1 hi0 (by omega) hip; omega
          · have := hphi_E1 i.1 hi0 (by omega) hip; omega
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyP
        have hj0 : 1 ≤ j.1 := by by_contra h; exact hy0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL_v j] at hxy
        have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩
        by_cases hxF0 : x ∈ F0
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxF0
          rw [hL_light k hk] at hxy
          by_cases hjp : j.1 % 2 = p % 2
          · exact (h_disj j.1 hj0 (by omega) hjp k hk hxy.symm).elim
          · have := hphi_E1 j.1 hj0 (by omega) hjp; have := hflbl_range k hk; omega
        · have hxE2 : x ∈ E2 := Finset.mem_sdiff.mpr ⟨hxB, hxF0⟩
          have hLx_bnd : lo ≤ L x ∧ L x ≤ hi := by
            by_cases hxL : x ∈ E2last
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxL
              rw [hL_last k hk]; have := hrankW_lt k hk; omega
            · have hxR : x ∈ E2rest := Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩
              rw [hL_rest x hxR]; have := hLrest_range x hxR; omega
          by_cases hjp : j.1 % 2 = p % 2
          · have := hphi_E0 j.1 hj0 (by omega) hjp; omega
          · have := hphi_E1 j.1 hj0 (by omega) hjp; omega
      · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩
        have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyP⟩
        by_cases hxF0 : x ∈ F0 <;> by_cases hyF0 : y ∈ F0
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxF0
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyF0
          rw [hL_light a ha, hL_light b hb] at hxy
          exact congrArg lightLeg (h_iflbl ha hb hxy)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxF0
          rw [hL_light a ha] at hxy
          have hyE2 : y ∈ E2 := Finset.mem_sdiff.mpr ⟨hyB, hyF0⟩
          have hLy_lo : lo ≤ L y := by
            by_cases hyL : y ∈ E2last
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hyL
              rw [hL_last k hk]; omega
            · rw [hL_rest y (Finset.mem_sdiff.mpr ⟨hyE2, hyL⟩)]
              exact (hLrest_range y (Finset.mem_sdiff.mpr ⟨hyE2, hyL⟩)).1
          have := hflbl_range a ha; omega
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyF0
          rw [hL_light b hb] at hxy
          have hxE2 : x ∈ E2 := Finset.mem_sdiff.mpr ⟨hxB, hxF0⟩
          have hLx_lo : lo ≤ L x := by
            by_cases hxL : x ∈ E2last
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxL
              rw [hL_last k hk]; omega
            · rw [hL_rest x (Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩)]
              exact (hLrest_range x (Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩)).1
          have := hflbl_range b hb; omega
        · have hxE2 : x ∈ E2 := Finset.mem_sdiff.mpr ⟨hxB, hxF0⟩
          have hyE2 : y ∈ E2 := Finset.mem_sdiff.mpr ⟨hyB, hyF0⟩
          by_cases hxL : x ∈ E2last <;> by_cases hyL : y ∈ E2last
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxL
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyL
            rw [hL_last a ha, hL_last b hb] at hxy
            exact congrArg lastLeg (hrankW_inj ha hb (by omega))
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxL
            have hyR : y ∈ E2rest := Finset.mem_sdiff.mpr ⟨hyE2, hyL⟩
            rw [hL_last a ha, hL_rest y hyR] at hxy
            have := hLrest_range y hyR; omega
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyL
            have hxR : x ∈ E2rest := Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩
            rw [hL_rest x hxR, hL_last b hb] at hxy
            have := hLrest_range x hxR; omega
          · exact hLrest_inj (Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩) (Finset.mem_sdiff.mpr ⟨hyE2, hyL⟩)
              (by rwa [← hL_rest x (Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩),
                ← hL_rest y (Finset.mem_sdiff.mpr ⟨hyE2, hyL⟩)])
    -- Build f from L via Function.extend (AMLTree.line par) L
    let f : Sym2 V → ℕ := Function.extend (AMLTree.line par) L (fun _ => 0)
    have hf : ∀ x, f (AMLTree.line par x) = L x := hpar.inj.extend_apply L _
    have hnr_card : (AMLTree.nr r0).card = m := by
      change (AMLTree.nr r0).card = G.edgeFinset.card
      rw [← hpar.onto, Finset.card_image_of_injective _ hpar.inj]
    -- Vertex sums for each vertex type
    have hvsum_r0 : vsum G f r0 = phi 1 := by
      unfold vsum
      rw [hpar.eval f L hf r0, AMLTree.score, ite_eq_left rfl, zero_add, hkids_v0,
        Finset.sum_singleton, hL_v]
    have hvsum_vp : vsum G f (v ⟨p, by omega⟩) = phi p := by
      unfold vsum
      have hne : v ⟨p, by omega⟩ ≠ r0 := fun h => by
        have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
      rw [hpar.eval f L hf, AMLTree.score, ite_eq_right hne, hkids_vp,
        Finset.sum_empty, add_zero, hL_v]
    have hvsum_B : ∀ x ∈ B, vsum G f x = L x := by
      intro x hxB
      have hxP : x ∉ Pset := (Finset.mem_sdiff.mp hxB).2
      have hx0 : x ≠ r0 := fun h => hxP (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
      unfold vsum
      rw [hpar.eval f L hf, AMLTree.score, ite_eq_right hx0, hkids_B x hxB, Finset.sum_empty, add_zero]
    have hvsum_mid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p),
        vsum G f (v ⟨k, by omega⟩) = phi k + phi (k + 1) + ∑ x ∈ legs k, L x := by
      intro k hk1 hkp
      have hne : v ⟨k, by omega⟩ ≠ r0 := fun h => by
        have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
      have hnot_leg : v ⟨k + 1, by omega⟩ ∉ legs k := by
        simp only [legs, dite_eq_left (by omega : k < p + 1), B, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro h; exact h.1 (Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      unfold vsum
      rw [hpar.eval f L hf, AMLTree.score, ite_eq_right hne, hkids_mid k hk1 hkp,
        Finset.sum_insert hnot_leg, hL_v, hL_v]; dsimp only; omega
    -- Interval bounds for V1 (leaves), V2 (deg 2 and light U), V3 (heavy W)
    have hV1_ub : ∀ x : V, G.degree x = 1 → vsum G f x ≤ hi + 1 := by
      intro x hx1
      by_cases hxP : x ∈ Pset
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxP
        by_cases hi0 : i.1 = 0
        · rw [show v i = r0 from congrArg v (Fin.ext hi0), hvsum_r0]
          by_cases hpar' : 1 % 2 = p % 2
          · have := hphi_E0 1 le_rfl (by omega) hpar'; omega
          · have := (h_form 1 le_rfl (by omega)).2 hpar'; omega
        · by_cases hip : i.1 = p
          · rw [show v i = v ⟨p, by omega⟩ from congrArg v (Fin.ext hip), hvsum_vp]
            have := hphi_E0 p (by omega) le_rfl rfl; omega
          · have := hv_mid_deg i.1 (by omega) (by omega)
            have heq : v ⟨i.1, by omega⟩ = v i := congrArg v (Fin.ext rfl)
            rw [heq] at this; omega
      · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩
        rw [hvsum_B x hxB]
        by_cases hxF0 : x ∈ F0
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxF0
          rw [hL_light k hk]; have := hflbl_range k hk; omega
        · have hxE2 : x ∈ E2 := Finset.mem_sdiff.mpr ⟨hxB, hxF0⟩
          by_cases hxL : x ∈ E2last
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxL
            rw [hL_last k hk]; have := hrankW_lt k hk; omega
          · rw [hL_rest x (Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩)]
            have := hLrest_range x (Finset.mem_sdiff.mpr ⟨hxE2, hxL⟩); omega
    have hV2_deg2_sum : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p), deg k = 2 →
        vsum G f (v ⟨k, by omega⟩) = phi k + phi (k + 1) := by
      intro k hk1 hkp hdk
      rw [hvsum_mid k hk1 hkp]
      have hemp : legs k = ∅ := Finset.card_eq_zero.mp (by
        rw [hlegs_card k hk1 hkp, ← hdeg_eq k (by omega), hdk])
      rw [hemp, Finset.sum_empty, add_zero]
    have hV2_light_sum : ∀ k (hk : k ∈ U),
        vsum G f (v ⟨k, by obtain ⟨_, hk2, _⟩ := h_Uchar k hk; omega⟩) =
          phi k + phi (k + 1) + flbl k := by
      intro k hk
      obtain ⟨hk1, hk2, _, _⟩ := h_Uchar k hk
      rw [hvsum_mid k hk1 (by omega), hlight_eq k hk, Finset.sum_singleton, hL_light k hk]

    have hV2_bounds : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p), (deg k = 2 ∨ k ∈ U) →
        hi + 2 ≤ vsum G f (v ⟨k, by omega⟩) ∧ vsum G f (v ⟨k, by omega⟩) ≤ m + lo - 1 := by
      intro k hk1 hkp hV2
      rcases hV2 with hdk | hkU
      · rw [hV2_deg2_sum k hk1 hkp hdk]; exact hsum_bounds k hk1 hkp
      · rw [hV2_light_sum k hkU]
        obtain ⟨_, _, _, j, hjIcc, hjpar, hkj, hjeq, hjf, hphi_j⟩ := h_Uchar k hkU
        have hj_b := Finset.mem_Icc.mp hjIcc
        have hlo_b := (hsum_bounds k hk1 hkp).1
        have h1 := hphi_E1 (j - 1) (by omega) (by omega) (by omega)
        have h3 := hphi_E0 j (by omega) hj_b.2 hjpar
        omega
    have hV3_sum : ∀ k (hk : k ∈ W),
        vsum G f (v ⟨k, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega⟩) =
          partSum ⟨k, hk⟩ + (hi - W.card + 1 + rankW k) := by
      intro k hk
      have hk_b := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      rw [hvsum_mid k hk_b.1 (by omega)]
      rw [← Finset.sum_erase_add _ _ (hlast_mem k hk), hL_last k hk]
      have hcongr : ∑ x ∈ (legs k).erase (lastLeg k), L x =
          ∑ x ∈ (legs k).erase (lastLeg k), Lrest x :=
        Finset.sum_congr rfl fun x hx => hL_rest x (hlegs_W_rest k hk x hx)
      rw [hcongr]; dsimp only [partSum]; omega
    have hV3_lb : ∀ k (hk : k ∈ W),
        m + lo + 1 ≤ vsum G f (v ⟨k, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega⟩) := by
      intro k hk
      obtain ⟨hkIcc, hdk3, hk_notU⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hkIcc
      rw [hvsum_mid k hk1 (by omega)]
      -- Every leg x ∈ legs k has L x ≥ lo
      have hleg_lo : ∀ x ∈ legs k, lo ≤ L x := by
        intro x hx
        by_cases hxlast : x = lastLeg k
        · subst hxlast; rw [hL_last k hk]; omega
        · have hxR := hlegs_W_rest k hk x (Finset.mem_erase.mpr ⟨hxlast, hx⟩)
          rw [hL_rest x hxR]; exact (hLrest_range x hxR).1
      by_cases hdk_eq3 : deg k = 3
      · -- Show phi k + phi (k + 1) ≥ m + 1
        have hgt_m : m + 1 ≤ phi k + phi (k + 1) := by
          by_contra hle
          have hb := hsum_bounds k hk1 (by omega)
          -- Find j ∈ Icc 3 p with j % 2 = p % 2 and phi (j - 1) = phi k + phi (k + 1)
          let target := phi k + phi (k + 1) - hi
          have ht_b : 2 ≤ target ∧ target ≤ p / 2 := by omega
          let j0 := if p % 2 = 1 then 2 * target + 1 else 2 * target
          have hj0_Icc : j0 ∈ Finset.Icc 3 p := Finset.mem_Icc.mpr ⟨by dsimp [j0]; split_ifs <;> omega, by dsimp [j0]; split_ifs <;> omega⟩
          have hj0_par : j0 % 2 = p % 2 := by dsimp [j0]; split_ifs <;> omega
          have hj0_b := Finset.mem_Icc.mp hj0_Icc
          have hphi_j0 : phi (j0 - 1) = phi k + phi (k + 1) := by
            have := (h_form (j0 - 1) (by omega) (by omega)).2 (by omega)
            dsimp [j0, target] at this ⊢; split_ifs at this ⊢ <;> omega
          -- Check k ≤ j0 - 3
          have hkj0 : k ≤ j0 - 3 := by
            by_cases hkp' : k % 2 = p % 2
            · have h1 := (h_form k hk1 (by omega)).1 hkp'
              have h2 := (h_form (k + 1) (by omega) (by omega)).2 (by omega)
              dsimp [j0, target] at *; split_ifs <;> omega
            · have h1 := (h_form k hk1 (by omega)).2 hkp'
              have h2 := (h_form (k + 1) (by omega) (by omega)).1 (by omega)
              dsimp [j0, target] at *; split_ifs <;> omega
          exact hk_notU (h_Ucomp j0 hj0_Icc hj0_par k (Finset.mem_Icc.mpr ⟨hk1, hkj0⟩) hdk_eq3 hphi_j0)
        have hsum_ge : lo ≤ ∑ x ∈ legs k, L x := by
          have h1 := hleg_lo (lastLeg k) (hlast_mem k hk)
          have h2 := Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (hlast_mem k hk)
          omega
        omega
      · -- deg k ≥ 4: at least 2 distinct legs in E2, so sum ≥ lo + (lo + 1)
        have hcard2 : 2 ≤ (legs k).card := by
          rw [hlegs_card k hk1 (by omega), ← hdeg_eq k (by omega)]; omega
        obtain ⟨x1, hx1, x2, hx2, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < (legs k).card)
        have hL1 := hleg_lo x1 hx1
        have hL2 := hleg_lo x2 hx2
        have hx1_nr : x1 ∈ AMLTree.nr r0 := by
          simp only [legs, dite_eq_left (by omega : k < p + 1), B, Finset.mem_filter,
            Finset.mem_sdiff, Finset.mem_univ, true_and] at hx1
          exact (AMLTree.mem_nr _).mpr (fun h => hx1.1 (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩))
        have hx2_nr : x2 ∈ AMLTree.nr r0 := by
          simp only [legs, dite_eq_left (by omega : k < p + 1), B, Finset.mem_filter,
            Finset.mem_sdiff, Finset.mem_univ, true_and] at hx2
          exact (AMLTree.mem_nr _).mpr (fun h => hx2.1 (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩))
        have hLne : L x1 ≠ L x2 := fun h => hxne (hL_inj hx1_nr hx2_nr h)
        have hsum_ge : L x1 + L x2 ≤ ∑ x ∈ legs k, L x := by
          rw [← Finset.sum_pair hxne]
          exact Finset.sum_le_sum_of_subset (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
        have hb := (hsum_bounds k hk1 (by omega)).1
        omega
    -- Finally build BijOn + Injective (vsum G f)!
    refine ⟨f, ?_, ?_⟩
    · have himg : (AMLTree.nr r0).image L = Finset.Icc 1 m := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_Icc.mpr (hL_range x hx)
        · rw [Nat.card_Icc, Finset.card_image_of_injOn hL_inj, hnr_card]; omega
      have himg' := congrArg (fun s : Finset ℕ => (s : Set ℕ)) himg
      rw [Finset.coe_image, Finset.coe_Icc] at himg'
      change Set.BijOn f G.edgeSet (Set.Icc 1 m)
      rw [← himg', ← SimpleGraph.coe_edgeFinset, ← hpar.onto, Finset.coe_image]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hf x).symm⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [hf, hf] at hxy; exact congrArg _ (hL_inj hx hy hxy)
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, hf x⟩
    · -- Injectivity of vsum G f using 3-way partition V1 / V2 / V3
      have hpart : ∀ x : V, G.degree x = 1 ∨
          (∃ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p), x = v ⟨k, by omega⟩ ∧ (deg k = 2 ∨ k ∈ U)) ∨
          (∃ (k : ℕ) (hk : k ∈ W), x = v ⟨k, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega⟩) := by
        intro x
        by_cases hx1 : G.degree x = 1
        · exact Or.inl hx1
        · have hxP : x ∈ Pset := by by_contra h; exact hx1 (hout_deg x h)
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxP
          have hi0 : 1 ≤ i.1 := by by_contra h; rw [show v i = r0 from congrArg v (Fin.ext (by (try dsimp only); omega))] at hx1; exact hx1 hv0_deg
          have hip : i.1 < p := by by_contra h; rw [show v i = v ⟨p, by omega⟩ from congrArg v (Fin.ext (by (try dsimp only); omega))] at hx1; exact hx1 hvp_deg
          have hdeg2 : 2 ≤ deg i.1 := by
            rw [hdeg_eq i.1 i.2]; exact hv_mid_deg i.1 (by omega) hip
          by_cases hV2 : deg i.1 = 2 ∨ i.1 ∈ U
          · exact Or.inr (Or.inl ⟨i.1, hi0, hip, congrArg v (Fin.ext rfl), hV2⟩)
          · have hiW : i.1 ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi0, by omega⟩, by omega, fun h => hV2 (Or.inr h)⟩
            exact Or.inr (Or.inr ⟨i.1, hiW, congrArg v (Fin.ext rfl)⟩)
      -- Helper: injectivity on V1 (leaves)
      have hV1_inj : ∀ x y : V, G.degree x = 1 → G.degree y = 1 → vsum G f x = vsum G f y → x = y := by
        intro x y hx1 hy1 hxy
        -- For every leaf z, there is a unique incident edge e_z with vsum G f z = f e_z
        have hleaf_edge : ∀ z : V, G.degree z = 1 → ∃ e ∈ G.edgeSet, z ∈ e ∧ vsum G f z = f e := by
          intro z hz1
          have hc : (G.incidenceFinset z).card = 1 := by rw [SimpleGraph.card_incidenceFinset_eq_degree, hz1]
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
          have he_mem : e ∈ G.incidenceFinset z := by rw [he]; exact Finset.mem_singleton_self e
          rw [SimpleGraph.mem_incidenceFinset] at he_mem
          exact ⟨e, he_mem.1, he_mem.2, by unfold vsum; rw [he, Finset.sum_singleton]⟩
        obtain ⟨ex, hexE, hxin, hfx⟩ := hleaf_edge x hx1
        obtain ⟨ey, heyE, hyin, hfy⟩ := hleaf_edge y hy1
        have hex_nr : ∃ ax ∈ AMLTree.nr r0, AMLTree.line par ax = ex := by
          have : ex ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hexE
          rw [← hpar.onto] at this; exact Finset.mem_image.mp this
        have hey_nr : ∃ ay ∈ AMLTree.nr r0, AMLTree.line par ay = ey := by
          have : ey ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr heyE
          rw [← hpar.onto] at this; exact Finset.mem_image.mp this
        obtain ⟨ax, hax, rfl⟩ := hex_nr
        obtain ⟨ay, hay, rfl⟩ := hey_nr
        rw [hf] at hfx; rw [hf] at hfy
        have haxay : ax = ay := hL_inj hax hay (hfx.symm.trans (hxy.trans hfy))
        subst haxay
        -- Both x and y belong to edge s(ax, par ax), and G has ≥ 3 vertices so cannot have two adjacent leaves!
        have hadj : G.Adj ax (par ax) := hpar.adj ax ((AMLTree.mem_nr _).mp hax)
        have hnot_both : ¬ (G.degree ax = 1 ∧ G.degree (par ax) = 1) := by
          rintro ⟨h1, h2⟩
          -- Pick z ∉ {ax, par ax} (exists since card V ≥ 3) and take walk from ax to z
          have hlt : ({ax, par ax} : Finset V).card < (Finset.univ : Finset V).card := by
            rw [Finset.card_univ, Finset.card_pair hadj.ne]; omega
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          obtain ⟨q⟩ := ht.connected ax z
          have hreach : ∀ {a b : V} (w : G.Walk a b), a ∈ ({ax, par ax} : Finset V) →
              b ∈ ({ax, par ax} : Finset V) := by
            intro a b w
            induction w with
            | nil => intro ha; exact ha
            | @cons a c b hac w' ih =>
              intro ha; apply ih
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
              rcases ha with ha1 | ha2
              · subst a
                have hc1 : (G.neighborFinset ax).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, h1]
                right; exact Finset.card_le_one.mp (le_of_eq hc1) _ ((G.mem_neighborFinset _ _).mpr hac)
                  _ ((G.mem_neighborFinset _ _).mpr hadj)
              · subst a
                have hc2 : (G.neighborFinset (par ax)).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, h2]
                left; exact Finset.card_le_one.mp (le_of_eq hc2) _ ((G.mem_neighborFinset _ _).mpr hac)
                  _ ((G.mem_neighborFinset _ _).mpr hadj.symm)
          exact hz (hreach q (Finset.mem_insert_self _ _))
        simp only [AMLTree.line, Sym2.mem_iff] at hxin hyin
        rcases hxin with rfl | rfl <;> rcases hyin with rfl | rfl
        · rfl
        · exact (hnot_both ⟨hx1, hy1⟩).elim
        · exact (hnot_both ⟨hy1, hx1⟩).elim
        · rfl
      -- Helper: injectivity on V2 (deg 2 and light U)
      have hV2_inj : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p),
          (deg a = 2 ∨ a ∈ U) → (deg b = 2 ∨ b ∈ U) →
          vsum G f (v ⟨a, by omega⟩) = vsum G f (v ⟨b, by omega⟩) → a = b := by
        intro a b ha1 hap hb1 hbp haV2 hbV2 heq
        by_contra hne
        have hlight_vs_deg2 : ∀ (k d : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hd1 : 1 ≤ d) (hdp : d < p),
            k ∈ U → deg d = 2 → vsum G f (v ⟨k, by omega⟩) ≠ vsum G f (v ⟨d, by omega⟩) := by
          intro k d hk1 hkp hd1 hdp hkU hdd hEq'
          rw [hV2_light_sum k hkU, hV2_deg2_sum d hd1 hdp hdd] at hEq'
          obtain ⟨_, _, _, j, hjIcc, hjpar, hkj, hjeq, hjf, hjphi⟩ := h_Uchar k hkU
          have hj_b := Finset.mem_Icc.mp hjIcc
          by_cases hdle : d ≤ j - 2
          · have h1 : phi d + phi (d + 1) ≤ phi (j - 2) + phi (j - 1) := by
              by_cases hdeq : d = j - 2
              · subst d; exact le_of_eq (by rw [show j - 2 + 1 = j - 1 by omega])
              · have := hsum_strict d (j - 2) hd1 (by omega) (by omega)
                have h2 : j - 2 + 1 = j - 1 := by omega
                rw [h2] at this; omega
            omega
          · have h1 : phi (j - 1) + phi j ≤ phi d + phi (d + 1) := by
              by_cases hdeq : d = j - 1
              · subst d; exact le_of_eq (by rw [show j - 1 + 1 = j by omega])
              · have := hsum_strict (j - 1) d (by omega) (by omega) hdp
                have h2 : j - 1 + 1 = j := by omega
                rw [h2] at this; omega
            omega
        have hlight_mono : ∀ a' b', a' ∈ U → b' ∈ U → a' < b' → flbl a' < flbl b' := by
          intro a' b' ha' hb' hab'
          obtain ⟨ha'1, ha'2, _, ja, hjaIcc, hjapar, _, hjaeq, hjaf, _⟩ := h_Uchar a' ha'
          obtain ⟨hb'1, hb'2, _, jb, hjbIcc, hjbpar, _, hjbeq, hjbf, _⟩ := h_Uchar b' hb'
          have hja_b := Finset.mem_Icc.mp hjaIcc
          have hjb_b := Finset.mem_Icc.mp hjbIcc
          have hlt_sum := hsum_strict a' b' ha'1 hab' (by omega)
          have hj_lt : ja < jb := by
            have h1 := (h_form (ja - 1) (by omega) (by omega)).2 (by omega)
            have h2 := (h_form (jb - 1) (by omega) (by omega)).2 (by omega)
            omega
          have h1 := (h_form (ja - 2) (by omega) (by omega)).1 (by omega)
          have h2 := (h_form (jb - 2) (by omega) (by omega)).1 (by omega)
          have hsub : (catStep1 m p deg (ja - 2)).2.2 ⊆ (catStep1 m p deg (jb - 2)).2.2 := by
            have hU_mono : ∀ r, 1 ≤ r → r < p →
                (catStep1 m p deg r).2.2 ⊆ (catStep1 m p deg (r + 1)).2.2 := by
              intro r hr1 hrp
              cases r with
              | zero => omega
              | succ r' =>
                cases r' with
                | zero => exact Subset.rfl
                | succ r'' => exact (catStep1_succ_stable m p deg r'').2.1
            have hrec : ∀ s, ja - 2 + s ≤ jb - 2 →
                (catStep1 m p deg (ja - 2)).2.2 ⊆ (catStep1 m p deg (ja - 2 + s)).2.2 := by
              intro s; induction s with
              | zero => intro _; simp
              | succ s' ihs =>
                intro hs; exact (ihs (by omega)).trans (hU_mono (ja - 2 + s') (by omega) (by omega))
            have h := hrec ((jb - 2) - (ja - 2)) (by omega)
            have heq' : ja - 2 + (jb - 2 - (ja - 2)) = jb - 2 := by omega
            rwa [heq'] at h
          have hcle := Finset.card_le_card hsub
          omega
        rcases haV2 with hda | haU <;> rcases hbV2 with hdb | hbU
        · rw [hV2_deg2_sum a ha1 hap hda, hV2_deg2_sum b hb1 hbp hdb] at heq
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd heq (ne_of_lt (hsum_strict a b ha1 hlt hbp))
          · exact absurd heq (ne_of_gt (hsum_strict b a hb1 hgt hap))
        · exact hlight_vs_deg2 b a hb1 hbp ha1 hap hbU hda heq.symm
        · exact hlight_vs_deg2 a b ha1 hap hb1 hbp haU hdb heq
        · rw [hV2_light_sum a haU, hV2_light_sum b hbU] at heq
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hsum_strict a b ha1 hlt hbp; have := hlight_mono a b haU hbU hlt; omega
          · have := hsum_strict b a hb1 hgt hap; have := hlight_mono b a hbU haU hgt; omega
      -- Combine all 3 classes
      intro x y hxy
      rcases hpart x with hx1 | ⟨a, ha1, hap, rfl, haV2⟩ | ⟨a, haW, rfl⟩ <;>
        rcases hpart y with hy1 | ⟨b, hb1, hbp, rfl, hbV2⟩ | ⟨b, hbW, rfl⟩
      · exact hV1_inj x y hx1 hy1 hxy
      · have := hV1_ub x hx1; have := (hV2_bounds b hb1 hbp hbV2).1; omega
      · have := hV1_ub x hx1; have := hV3_lb b hbW; omega
      · have := (hV2_bounds a ha1 hap haV2).1; have := hV1_ub y hy1; omega
      · exact congrArg v (Fin.ext (hV2_inj a b ha1 hap hb1 hbp haV2 hbV2 hxy))
      · have := (hV2_bounds a ha1 hap haV2).2; have := hV3_lb b hbW; omega
      · have := hV3_lb a haW; have := hV1_ub y hy1; omega
      · have := hV3_lb a haW; have := (hV2_bounds b hb1 hbp hbV2).2; omega
      · rw [hV3_sum a haW, hV3_sum b hbW] at hxy
        by_contra hne
        have hne_ab : a ≠ b := fun h => hne (congrArg v (Fin.ext h))
        have hr_ne : rankW a ≠ rankW b := fun h => hne_ab (hrankW_inj haW hbW h)
        rcases Nat.lt_or_gt_of_ne hr_ne with hlt | hgt
        · have := hrankW_mono a haW b hbW hlt; omega
        · have := hrankW_mono b hbW a haW hgt; omega

end
end AntimagicCSE
