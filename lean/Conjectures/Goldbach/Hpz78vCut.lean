import Mathlib

namespace Hpz78vCutAux

private abbrev V := ℕ × Bool

private def AltPath (E S : Finset V) (step : V → V → Prop) (labelFree : V → Prop)
    (m : ℕ) (ps : Fin (m + 1) → V) (qs : Fin m → V) : Prop :=
  (∀ r : Fin (m + 1), ps r ∈ E \ S) ∧
  (∀ r : Fin m, qs r ∈ S) ∧
  labelFree (ps 0) ∧
  (∀ r : Fin m, step (ps r.castSucc) (qs r)) ∧
  (∀ r : Fin m, (ps r.succ).1 = (qs r).1)

private lemma altPath_truncate {E S : Finset V} {step : V → V → Prop} {labelFree : V → Prop}
    {m : ℕ} {ps : Fin (m + 1) → V} {qs : Fin m → V}
    (hp : AltPath E S step labelFree m ps qs) (r : Fin (m + 1)) :
    ∃ (ps' : Fin (r.val + 1) → V) (qs' : Fin r.val → V),
      AltPath E S step labelFree r.val ps' qs' ∧ ps' (Fin.last r.val) = ps r := by
  let ps' : Fin (r.val + 1) → V := fun i => ps ⟨i.val, by omega⟩
  let qs' : Fin r.val → V := fun i => qs ⟨i.val, by omega⟩
  refine ⟨ps', qs', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; exact hp.1 ⟨i.val, by omega⟩
  · intro i; exact hp.2.1 ⟨i.val, by omega⟩
  · exact hp.2.2.1
  · intro i; exact hp.2.2.2.1 ⟨i.val, by omega⟩
  · intro i; exact hp.2.2.2.2 ⟨i.val, by omega⟩
  · rfl

private lemma altPath_shortcut {E S : Finset V} {step : V → V → Prop} {labelFree : V → Prop}
    {m : ℕ} {ps : Fin (m + 1) → V} {qs : Fin m → V}
    (hp : AltPath E S step labelFree m ps qs)
    {r s : ℕ} (hrs : r < s) (hsm : s < m)
    (hstep : step (ps ⟨r, by omega⟩) (qs ⟨s, hsm⟩)) :
    ∃ (m' : ℕ) (ps' : Fin (m' + 1) → V) (qs' : Fin m' → V),
      m' < m ∧ AltPath E S step labelFree m' ps' qs' ∧ ps' (Fin.last m') = ps (Fin.last m) := by
  let d : ℕ := s - r
  let m' : ℕ := m - d
  have hm'_lt : m' < m := by omega
  let ps' : Fin (m' + 1) → V := fun i =>
    if h : i.val ≤ r then ps ⟨i.val, by omega⟩ else ps ⟨i.val + d, by omega⟩
  let qs' : Fin m' → V := fun i =>
    if h : i.val < r then qs ⟨i.val, by omega⟩ else qs ⟨i.val + d, by omega⟩
  refine ⟨m', ps', qs', hm'_lt, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only [ps']
    split_ifs <;> exact hp.1 _
  · intro i
    dsimp only [qs']
    split_ifs <;> exact hp.2.1 _
  · dsimp only [ps']
    have h0 : (0 : ℕ) ≤ r := Nat.zero_le r
    simp only [Fin.val_zero, h0, ↓reduceDIte]
    exact hp.2.2.1
  · intro i
    dsimp only [ps', qs']
    by_cases hlt : i.val < r
    · have hle : i.val ≤ r := le_of_lt hlt
      simp only [Fin.val_castSucc, hle, hlt, ↓reduceDIte]
      exact hp.2.2.2.1 ⟨i.val, by omega⟩
    · by_cases heq : i.val = r
      · have hle : i.val ≤ r := le_of_eq heq
        simp only [Fin.val_castSucc, hle, hlt, ↓reduceDIte]
        have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ := Fin.ext heq
        have h2 : (⟨i.val + d, by omega⟩ : Fin m) = ⟨s, hsm⟩ := Fin.ext (by dsimp only; omega)
        rw [h1, h2]
        exact hstep
      · have hnle : ¬ i.val ≤ r := by omega
        simp only [Fin.val_castSucc, hnle, hlt, ↓reduceDIte]
        exact hp.2.2.2.1 ⟨i.val + d, by omega⟩
  · intro i
    dsimp only [ps', qs']
    by_cases hlt : i.val < r
    · have hle : i.val + 1 ≤ r := by omega
      simp only [Fin.val_succ, hle, hlt, ↓reduceDIte]
      exact hp.2.2.2.2 ⟨i.val, by omega⟩
    · have hnle : ¬ i.val + 1 ≤ r := by omega
      simp only [Fin.val_succ, hnle, hlt, ↓reduceDIte]
      have h1 : (⟨i.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨i.val + d, by omega⟩ : Fin m).succ :=
        Fin.ext (by simp; omega)
      rw [h1]
      exact hp.2.2.2.2 ⟨i.val + d, by omega⟩
  · dsimp only [ps']
    have hnle : ¬ m' ≤ r := by omega
    simp only [Fin.val_last, hnle, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp [Fin.val_last]; omega)

private lemma exists_altPath_of_reach {E S : Finset V} {step : V → V → Prop} {labelFree : V → Prop}
    (hlf_mem : ∀ u, labelFree u → u ∈ E \ S)
    (hstep_bip : ∀ u v, step u v → (u ∈ E \ S ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ E \ S ∧ v.1 = u.1))
    {u v : V} (hu : labelFree u) (hr : Relation.ReflTransGen step u v) :
    (v ∈ E \ S → ∃ (m : ℕ) (ps : Fin (m + 1) → V) (qs : Fin m → V),
      AltPath E S step labelFree m ps qs ∧ ps (Fin.last m) = v) ∧
    (v ∈ S → ∃ (m : ℕ) (ps : Fin (m + 1) → V) (qs : Fin m → V),
      AltPath E S step labelFree m ps qs ∧ step (ps (Fin.last m)) v) := by
  induction hr with
  | refl =>
    have huES : u ∈ E \ S := hlf_mem u hu
    constructor
    · intro _
      refine ⟨0, fun _ => u, Fin.elim0, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · intro _; exact huES
      · intro r; exact Fin.elim0 r
      · exact hu
      · intro r; exact Fin.elim0 r
      · intro r; exact Fin.elim0 r
    · intro huS
      exact False.elim ((Finset.mem_sdiff.mp huES).2 huS)
  | @tail w z _ hstep ih =>
    rcases hstep_bip w z hstep with ⟨hwES, hzS⟩ | ⟨hwS, hzES, hz1⟩
    · constructor
      · intro hzES
        exact False.elim ((Finset.mem_sdiff.mp hzES).2 hzS)
      · intro _
        rcases ih.1 hwES with ⟨m, ps, qs, hp, hlast⟩
        refine ⟨m, ps, qs, hp, ?_⟩
        rwa [hlast]
    · constructor
      · intro _
        rcases ih.2 hwS with ⟨m, ps, qs, hp, hstep_last⟩
        let ps' : Fin (m + 2) → V := Fin.snoc ps z
        let qs' : Fin (m + 1) → V := Fin.snoc qs w
        refine ⟨m + 1, ps', qs', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · simp [ps', hzES]
          · intro j; simp [ps', hp.1 j]
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · simp [qs', hwS]
          · intro j; simp [qs', hp.2.1 j]
        · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
          rw [h0]
          simpa [ps'] using hp.2.2.1
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · simp only [ps', qs', Fin.snoc_last]
            have hcast : (Fin.last m).castSucc = (Fin.last m : Fin (m + 1)).castSucc := rfl
            rw [Fin.snoc_castSucc]
            exact hstep_last
          · intro j
            simp only [ps', qs', Fin.snoc_castSucc]
            exact hp.2.2.2.1 j
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · simp only [ps', qs', Fin.succ_last, Fin.snoc_last]
            exact hz1
          · intro j
            simp only [ps', qs', Fin.snoc_castSucc]
            have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
            rw [hsucc, Fin.snoc_castSucc]
            exact hp.2.2.2.2 j
        · simp [ps']
      · intro hzS
        exact False.elim ((Finset.mem_sdiff.mp hzES).2 hzS)

end Hpz78vCutAux

theorem Conjectures.Goldbach.Hpz78vCut : (by
  classical
  exact
    ∀ (E : Finset (ℕ × Bool)) (F : Finset (Finset (ℕ × Bool))) (b : Finset (ℕ × Bool) → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
      let left := fun J : Finset (Finset (ℕ × Bool)) =>
        ((E.filter fun p => p ∉ J.biUnion id).image Prod.fst).card
      let cost := fun J => left J + ∑ A ∈ J, b A
      let ok := fun S : Finset (ℕ × Bool) => S ⊆ E ∧
        Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) ∧ ∀ A ∈ F, (S ∩ A).card ≤ b A
      ∃ J ⊆ F, (∀ K ⊆ F, cost J ≤ cost K) ∧
        IsGreatest {m : ℕ | ∃ S, ok S ∧ S.card = m} (cost J)) := by
  classical
  intro E F b hlam left cost ok
  have hweak : ∀ S, ok S → ∀ K ⊆ F, S.card ≤ cost K := by
    intro S hS K hKF
    let Sout := S.filter fun p => p ∉ K.biUnion id
    let Sin := S.filter fun p => p ∈ K.biUnion id
    have hdisj : Disjoint Sout Sin := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hunion : Sout ∪ Sin = S := by
      ext p
      simp only [Sout, Sin, Finset.mem_union, Finset.mem_filter]
      by_cases h : p ∈ K.biUnion id <;> tauto
    have hcardS : S.card = Sout.card + Sin.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hSout_le : Sout.card ≤ left K := by
      have hinj : Set.InjOn Prod.fst (↑Sout : Set (ℕ × Bool)) :=
        hS.2.1.mono (Finset.filter_subset _ _)
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card (Finset.image_subset_image ?_)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpnot⟩
      exact Finset.mem_filter.mpr ⟨hS.1 hpS, hpnot⟩
    have hSin_le : Sin.card ≤ ∑ A ∈ K, b A := by
      have hsub : Sin ⊆ K.biUnion (fun A => S ∩ A) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpU⟩
        rcases Finset.mem_biUnion.mp hpU with ⟨A, hAK, hpA⟩
        exact Finset.mem_biUnion.mpr ⟨A, hAK, Finset.mem_inter.mpr ⟨hpS, hpA⟩⟩
      calc
        Sin.card ≤ (K.biUnion fun A => S ∩ A).card := Finset.card_le_card hsub
        _ ≤ ∑ A ∈ K, (S ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ A ∈ K, b A := Finset.sum_le_sum fun A hAK => hS.2.2 A (hKF hAK)
    dsimp only [cost]
    omega
  let Valid : Finset (Finset (ℕ × Bool)) := E.powerset.filter ok
  have hValid_ne : Valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨Finset.empty_subset _, by simp, fun A _ => by simp⟩
  rcases Finset.exists_max_image Valid Finset.card hValid_ne with ⟨S, hS_mem, hS_max⟩
  have hS_ok : ok S := (Finset.mem_filter.mp hS_mem).2
  have hS_opt : ∀ S', ok S' → S'.card ≤ S.card := by
    intro S' hS'
    exact hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'.1, hS'⟩)
  let Ftight : Finset (Finset (ℕ × Bool)) := F.filter fun A => (S ∩ A).card = b A
  have hex_minTight : ∀ p : ℕ × Bool, (∃ A ∈ Ftight, p ∈ A) →
      ∃ A ∈ Ftight, p ∈ A ∧ ∀ B ∈ Ftight, p ∈ B → A ⊆ B := by
    intro p hp
    let Tp := Ftight.filter fun A => p ∈ A
    have hTp_ne : Tp.Nonempty := by
      rcases hp with ⟨A, hA, hpA⟩
      exact ⟨A, Finset.mem_filter.mpr ⟨hA, hpA⟩⟩
    rcases Finset.exists_min_image Tp Finset.card hTp_ne with ⟨A, hATp, hAmin⟩
    rcases Finset.mem_filter.mp hATp with ⟨hAFt, hpA⟩
    refine ⟨A, hAFt, hpA, ?_⟩
    intro B hBFt hpB
    have hAF : A ∈ F := (Finset.mem_filter.mp hAFt).1
    have hBF : B ∈ F := (Finset.mem_filter.mp hBFt).1
    rcases hlam A hAF B hBF with hAB | hBA | hdisj
    · exact hAB
    · have hle : A.card ≤ B.card := hAmin B (Finset.mem_filter.mpr ⟨hBFt, hpB⟩)
      have heq : B = A := Finset.eq_of_subset_of_card_le hBA hle
      rw [heq]
    · exact False.elim (Finset.disjoint_left.mp hdisj hpA hpB)
  let labelFree : (ℕ × Bool) → Prop := fun p => p ∈ E \ S ∧ ∀ q ∈ S, q.1 ≠ p.1
  let capFree : (ℕ × Bool) → Prop := fun p => p ∈ E \ S ∧ ∀ A ∈ Ftight, p ∉ A
  let step : (ℕ × Bool) → (ℕ × Bool) → Prop := fun u v =>
    (u ∈ E \ S ∧ v ∈ S ∧ ∃ A ∈ Ftight, u ∈ A ∧ (∀ B ∈ Ftight, u ∈ B → A ⊆ B) ∧ v ∈ A) ∨
    (u ∈ S ∧ v ∈ E \ S ∧ v.1 = u.1)
  have hstep_bip : ∀ u v, step u v →
      (u ∈ E \ S ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ E \ S ∧ v.1 = u.1) := by
    intro u v h
    rcases h with ⟨h1, h2, _⟩ | h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h
  have hno_aug : ∀ u v, labelFree u → Relation.ReflTransGen step u v → ¬ capFree v := by
    intro u v hu hr hv
    have hex : ∃ m : ℕ, ∃ (ps : Fin (m + 1) → ℕ × Bool) (qs : Fin m → ℕ × Bool),
        Hpz78vCutAux.AltPath E S step labelFree m ps qs ∧ capFree (ps (Fin.last m)) := by
      rcases (Hpz78vCutAux.exists_altPath_of_reach (fun w hw => hw.1) hstep_bip hu hr).1 hv.1 with
        ⟨m, ps, qs, hp, hlast⟩
      exact ⟨m, ps, qs, hp, hlast.symm ▸ hv⟩
    let m : ℕ := Nat.find hex
    rcases Nat.find_spec hex with ⟨ps, qs, hp, hcap_last⟩
    have hm_min : ∀ m' < m, ¬ ∃ (ps' : Fin (m' + 1) → ℕ × Bool) (qs' : Fin m' → ℕ × Bool),
        Hpz78vCutAux.AltPath E S step labelFree m' ps' qs' ∧ capFree (ps' (Fin.last m')) :=
      fun m' hm' => Nat.find_min hex hm'
    have hno_short : ∀ {r s : ℕ} (hrs : r < s) (hsm : s < m),
        ¬ step (ps ⟨r, by omega⟩) (qs ⟨s, hsm⟩) := by
      intro r s hrs hsm hst
      rcases Hpz78vCutAux.altPath_shortcut hp hrs hsm hst with ⟨m', ps', qs', hm', hp', hlast'⟩
      exact hm_min m' hm' ⟨ps', qs', hp', hlast'.symm ▸ hcap_last⟩
    have hno_early_cap : ∀ r : Fin (m + 1), r.val < m → ¬ capFree (ps r) := by
      intro r hrm hcapr
      rcases Hpz78vCutAux.altPath_truncate hp r with ⟨ps', qs', hp', hlast'⟩
      exact hm_min r.val hrm ⟨ps', qs', hp', hlast'.symm ▸ hcapr⟩
    have hps_inj : Function.Injective ps := by
      intro r₁ r₂ heq
      by_contra hne
      have hlt_or : r₁.val < r₂.val ∨ r₂.val < r₁.val := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h <;> tauto
      rcases hlt_or with hlt | hlt
      · by_cases htop : r₂.val = m
        · have hr2 : r₂ = Fin.last m := Fin.ext htop
          rw [hr2] at heq
          exact hno_early_cap r₁ (by omega) (heq ▸ hcap_last)
        · have hstep2 := hp.2.2.2.1 ⟨r₂.val, by omega⟩
          have h1 : (⟨r₂.val, by omega⟩ : Fin m).castSucc = r₂ := Fin.ext rfl
          have h2 : (⟨r₁.val, by omega⟩ : Fin (m + 1)) = r₁ := Fin.ext rfl
          rw [h1, ← heq, ← h2] at hstep2
          exact hno_short hlt (by omega) hstep2
      · by_cases htop : r₁.val = m
        · have hr1 : r₁ = Fin.last m := Fin.ext htop
          rw [hr1] at heq
          exact hno_early_cap r₂ (by omega) (heq.symm ▸ hcap_last)
        · have hstep1 := hp.2.2.2.1 ⟨r₁.val, by omega⟩
          have h1 : (⟨r₁.val, by omega⟩ : Fin m).castSucc = r₁ := Fin.ext rfl
          have h2 : (⟨r₂.val, by omega⟩ : Fin (m + 1)) = r₂ := Fin.ext rfl
          rw [h1, heq, ← h2] at hstep1
          exact hno_short hlt (by omega) hstep1
    have hqs_inj : Function.Injective qs := by
      intro r₁ r₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · have hstep1 := hp.2.2.2.1 r₁
        rw [heq] at hstep1
        exact hno_short hlt r₂.isLt hstep1
      · have hstep2 := hp.2.2.2.1 r₂
        rw [← heq] at hstep2
        exact hno_short hlt r₁.isLt hstep2
    let Pset : Finset (ℕ × Bool) := Finset.univ.image ps
    let Qset : Finset (ℕ × Bool) := Finset.univ.image qs
    have hPcard : Pset.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hps_inj]; simp [m]
    have hQcard : Qset.card = m := by
      rw [Finset.card_image_of_injective _ hqs_inj]; simp [m]
    have hQsubS : Qset ⊆ S := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩
      exact hp.2.1 r
    have hPdisjS : Disjoint Pset S := by
      rw [Finset.disjoint_left]
      intro p hpP hpS
      rcases Finset.mem_image.mp hpP with ⟨r, _, rfl⟩
      exact (Finset.mem_sdiff.mp (hp.1 r)).2 hpS
    let S' : Finset (ℕ × Bool) := (S \ Qset) ∪ Pset
    have hS'_card : S'.card = S.card + 1 := by
      have hdisj : Disjoint (S \ Qset) Pset :=
        (hPdisjS.symm).mono_left Finset.sdiff_subset
      have h1 : S'.card = (S \ Qset).card + Pset.card := Finset.card_union_of_disjoint hdisj
      have h2 : (S \ Qset).card + Qset.card = S.card := by
        rw [Finset.card_sdiff_of_subset hQsubS]
        have := Finset.card_le_card hQsubS
        omega
      omega
    have hS'_ok : ok S' := by
      refine ⟨?_, ?_, ?_⟩
      · refine Finset.union_subset (Finset.sdiff_subset.trans hS_ok.1) ?_
        intro p hpP
        rcases Finset.mem_image.mp hpP with ⟨r, _, rfl⟩
        exact (Finset.mem_sdiff.mp (hp.1 r)).1
      · intro x hx y hy hfst
        rcases Finset.mem_union.mp hx with hxS | hxP <;> rcases Finset.mem_union.mp hy with hyS | hyP
        · exact hS_ok.2.1 (Finset.mem_sdiff.mp hxS).1 (Finset.mem_sdiff.mp hyS).1 hfst
        · rcases Finset.mem_image.mp hyP with ⟨r, _, rfl⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · exact False.elim (hp.2.2.1.2 x (Finset.mem_sdiff.mp hxS).1 hfst)
          · have hqj : (qs j).1 = x.1 := by rw [← hp.2.2.2.2 j, hfst]
            have hxeq : x = qs j := hS_ok.2.1 (Finset.mem_sdiff.mp hxS).1 (hp.2.1 j) hqj.symm
            exact False.elim ((Finset.mem_sdiff.mp hxS).2 (hxeq ▸ Finset.mem_image_of_mem qs (Finset.mem_univ j)))
        · rcases Finset.mem_image.mp hxP with ⟨r, _, rfl⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · exact False.elim (hp.2.2.1.2 y (Finset.mem_sdiff.mp hyS).1 hfst.symm)
          · have hqj : (qs j).1 = y.1 := by rw [← hp.2.2.2.2 j, ← hfst]
            have hyeq : y = qs j := hS_ok.2.1 (Finset.mem_sdiff.mp hyS).1 (hp.2.1 j) hqj.symm
            exact False.elim ((Finset.mem_sdiff.mp hyS).2 (hyeq ▸ Finset.mem_image_of_mem qs (Finset.mem_univ j)))
        · rcases Finset.mem_image.mp hxP with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hyP with ⟨r₂, _, rfl⟩
          rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨j₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨j₂, rfl⟩
          · rfl
          · have hq2 : (qs j₂).1 = (ps 0).1 := by rw [← hp.2.2.2.2 j₂, hfst]
            exact False.elim (hp.2.2.1.2 (qs j₂) (hp.2.1 j₂) hq2)
          · have hq1 : (qs j₁).1 = (ps 0).1 := by rw [← hp.2.2.2.2 j₁, ← hfst]
            exact False.elim (hp.2.2.1.2 (qs j₁) (hp.2.1 j₁) hq1)
          · have hqeq : (qs j₁).1 = (qs j₂).1 := by rw [← hp.2.2.2.2 j₁, ← hp.2.2.2.2 j₂, hfst]
            have hj : j₁ = j₂ := hqs_inj (hS_ok.2.1 (hp.2.1 j₁) (hp.2.1 j₂) hqeq)
            rw [hj]
      · intro B hBF
        have hS'B : (S' ∩ B).card + (Qset ∩ B).card = (S ∩ B).card + (Pset ∩ B).card := by
          have h1 : S' ∩ B = ((S \ Qset) ∩ B) ∪ (Pset ∩ B) := by
            ext z; simp only [S', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
          have hdisj1 : Disjoint ((S \ Qset) ∩ B) (Pset ∩ B) :=
            (hPdisjS.symm).mono (Finset.inter_subset_left.trans Finset.sdiff_subset) Finset.inter_subset_left
          have h2 : (S ∩ B) = ((S \ Qset) ∩ B) ∪ (Qset ∩ B) := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hzS, hzB⟩
              by_cases hzQ : z ∈ Qset <;> tauto
            · rintro (⟨⟨hzS, _⟩, hzB⟩ | ⟨hzQ, hzB⟩)
              · exact ⟨hzS, hzB⟩
              · exact ⟨hQsubS hzQ, hzB⟩
          have hdisj2 : Disjoint ((S \ Qset) ∩ B) (Qset ∩ B) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).1).2 (Finset.mem_inter.mp hz2).1
          rw [h1, Finset.card_union_of_disjoint hdisj1, h2, Finset.card_union_of_disjoint hdisj2]
          omega
        let PB : Finset (Fin (m + 1)) := Finset.univ.filter fun r => ps r ∈ B
        let QB : Finset (Fin m) := Finset.univ.filter fun r => qs r ∈ B
        have hPB_card : (Pset ∩ B).card = PB.card := by
          have himg : PB.image ps = Pset ∩ B := by
            ext z
            simp only [PB, Pset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
            constructor
            · rintro ⟨r, hrB, rfl⟩; exact ⟨⟨r, rfl⟩, hrB⟩
            · rintro ⟨⟨r, rfl⟩, hzB⟩; exact ⟨r, hzB, rfl⟩
          rw [← himg, Finset.card_image_of_injective _ hps_inj]
        have hQB_card : (Qset ∩ B).card = QB.card := by
          have himg : QB.image qs = Qset ∩ B := by
            ext z
            simp only [QB, Qset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
            constructor
            · rintro ⟨r, hrB, rfl⟩; exact ⟨⟨r, rfl⟩, hrB⟩
            · rintro ⟨⟨r, rfl⟩, hzB⟩; exact ⟨r, hzB, rfl⟩
          rw [← himg, Finset.card_image_of_injective _ hqs_inj]
        have hstep_tight : ∀ r : Fin m,
            ∃ A ∈ Ftight, ps r.castSucc ∈ A ∧ (∀ C ∈ Ftight, ps r.castSucc ∈ C → A ⊆ C) ∧ qs r ∈ A := by
          intro r
          rcases hp.2.2.2.1 r with ⟨_, _, hA⟩ | ⟨hS', _, _⟩
          · exact hA
          · exact False.elim ((Finset.mem_sdiff.mp (hp.1 r.castSucc)).2 hS')
        let Pgood : Finset (Fin (m + 1)) := PB.filter fun r =>
          ∃ h : r.val < m, qs ⟨r.val, h⟩ ∈ B
        let Pbad : Finset (Fin (m + 1)) := PB.filter fun r =>
          ¬ ∃ h : r.val < m, qs ⟨r.val, h⟩ ∈ B
        have hPgood_le : Pgood.card ≤ QB.card := by
          have hsub_img : ∀ r ∈ Pgood, ∃ h : r.val < m, ⟨r.val, h⟩ ∈ QB := by
            intro r hr
            rcases (Finset.mem_filter.mp hr).2 with ⟨h, hqB⟩
            exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩⟩
          have hle_sum : Pgood.card ≤ (QB.image Fin.castSucc).card := by
            refine Finset.card_le_card fun r hr => ?_
            rcases hsub_img r hr with ⟨h, hqQB⟩
            refine Finset.mem_image.mpr ⟨⟨r.val, h⟩, hqQB, Fin.ext rfl⟩
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m)] at hle_sum
          exact hle_sum
        have hPB_split : PB.card = Pgood.card + Pbad.card := by
          have hdisj : Disjoint Pgood Pbad := by
            rw [Finset.disjoint_left]
            intro r h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion : Pgood ∪ Pbad = PB := by
            ext r; simp only [Pgood, Pbad, Finset.mem_union, Finset.mem_filter]; by_cases h : ∃ h : r.val < m, qs ⟨r.val, h⟩ ∈ B <;> tauto
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        have hPbad_le1 : Pbad.card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro r₁ hr₁ r₂ hr₂
          by_contra hne
          have hord : ∀ a b : Fin (m + 1), a ∈ Pbad → b ∈ Pbad → a.val < b.val → False := by
            intro a b ha hb hab
            have haB : ps a ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have hbB : ps b ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have ha_lt : a.val < m := by omega
            have hqa_notB : qs ⟨a.val, ha_lt⟩ ∉ B := fun hq =>
              (Finset.mem_filter.mp ha).2 ⟨ha_lt, hq⟩
            rcases hstep_tight ⟨a.val, ha_lt⟩ with ⟨Aa, hAaFt, hpa_Aa, hAa_min, hqa_Aa⟩
            have hAaF : Aa ∈ F := (Finset.mem_filter.mp hAaFt).1
            have hBAa : B ⊆ Aa := by
              rcases hlam Aa hAaF B hBF with hsub | hsub | hdisj
              · exact False.elim (hqa_notB (hsub hqa_Aa))
              · exact hsub
              · exact False.elim (Finset.disjoint_left.mp hdisj hpa_Aa haB)
            have hpb_Aa : ps b ∈ Aa := hBAa hbB
            by_cases hb_top : b.val = m
            · have hb_last : b = Fin.last m := Fin.ext hb_top
              rw [hb_last] at hpb_Aa
              exact hcap_last.2 Aa hAaFt hpb_Aa
            · have hb_lt : b.val < m := by omega
              rcases hstep_tight ⟨b.val, hb_lt⟩ with ⟨Ab, hAbFt, hpb_Ab, hAb_min, hqb_Ab⟩
              have hAb_sub : Ab ⊆ Aa := hAb_min Aa hAaFt hpb_Aa
              have hqb_Aa : qs ⟨b.val, hb_lt⟩ ∈ Aa := hAb_sub hqb_Ab
              have hst : step (ps ⟨a.val, by omega⟩) (qs ⟨b.val, hb_lt⟩) :=
                Or.inl ⟨hp.1 a, hp.2.1 ⟨b.val, hb_lt⟩, Aa, hAaFt, hpa_Aa, hAa_min, hqb_Aa⟩
              exact hno_short hab hb_lt hst
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hord r₁ r₂ hr₁ hr₂ hlt
          · exact hord r₂ r₁ hr₂ hr₁ hgt
        by_cases hBtight : B ∈ Ftight
        · have hPbad0 : Pbad = ∅ := by
            ext r
            simp only [Finset.notMem_empty, iff_false]
            intro hr
            have hrB : ps r ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
            by_cases htop : r.val = m
            · have hr_last : r = Fin.last m := Fin.ext htop
              rw [hr_last] at hrB
              exact hcap_last.2 B hBtight hrB
            · have hr_lt : r.val < m := by omega
              rcases hstep_tight ⟨r.val, hr_lt⟩ with ⟨Ar, _, _, hAr_min, hqr_Ar⟩
              have hqr_B : qs ⟨r.val, hr_lt⟩ ∈ B := hAr_min B hBtight hrB hqr_Ar
              exact (Finset.mem_filter.mp hr).2 ⟨hr_lt, hqr_B⟩
          have hSB : (S ∩ B).card = b B := (Finset.mem_filter.mp hBtight).2
          rw [hPbad0, Finset.card_empty, add_zero] at hPB_split
          omega
        · have hSB_lt : (S ∩ B).card < b B := by
            have hle := hS_ok.2.2 B hBF
            have hne : (S ∩ B).card ≠ b B := fun heq => hBtight (Finset.mem_filter.mpr ⟨hBF, heq⟩)
            omega
          omega
    have hle := hS_opt S' hS'_ok
    omega
  let R : Finset (ℕ × Bool) := E.filter fun v => ∃ u, labelFree u ∧ Relation.ReflTransGen step u v
  let J₀ : Finset (Finset (ℕ × Bool)) :=
    Ftight.filter fun A => ∃ p ∈ R \ S, p ∈ A ∧ ∀ B ∈ Ftight, p ∈ B → A ⊆ B
  let J : Finset (Finset (ℕ × Bool)) :=
    J₀.filter fun A => ∀ B ∈ J₀, A ⊆ B → A = B
  have hJF : J ⊆ F := fun A hA =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).1
  have hJ_tight : ∀ A ∈ J, (S ∩ A).card = b A := fun A hA =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2
  have hJ_disj : Set.PairwiseDisjoint (↑J : Set (Finset (ℕ × Bool))) id := by
    intro A hA B hB hne
    have hAJ₀ : A ∈ J₀ := (Finset.mem_filter.mp hA).1
    have hBJ₀ : B ∈ J₀ := (Finset.mem_filter.mp hB).1
    rcases hlam A (hJF hA) B (hJF hB) with hAB | hBA | hdisj
    · exact False.elim (hne ((Finset.mem_filter.mp hA).2 B hBJ₀ hAB))
    · exact False.elim (hne ((Finset.mem_filter.mp hB).2 A hAJ₀ hBA).symm)
    · exact hdisj
  have hJ₀_to_J : ∀ A ∈ J₀, ∃ B ∈ J, A ⊆ B := by
    intro A hA
    let Sup := J₀.filter fun B => A ⊆ B
    have hSup_ne : Sup.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, subset_rfl⟩⟩
    rcases Finset.exists_max_image Sup Finset.card hSup_ne with ⟨B, hBSup, hBmax⟩
    rcases Finset.mem_filter.mp hBSup with ⟨hBJ₀, hAB⟩
    refine ⟨B, Finset.mem_filter.mpr ⟨hBJ₀, ?_⟩, hAB⟩
    intro C hCJ₀ hBC
    have hCSup : C ∈ Sup := Finset.mem_filter.mpr ⟨hCJ₀, hAB.trans hBC⟩
    have hle : C.card ≤ B.card := hBmax C hCSup
    exact Finset.eq_of_subset_of_card_le hBC hle
  have hR_sub_J : R \ S ⊆ J.biUnion id := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpR, hpnotS⟩
    rcases Finset.mem_filter.mp hpR with ⟨hpE, u, hu, hrup⟩
    have hnot_cap : ¬ capFree p := hno_aug u p hu hrup
    have hexA : ∃ A ∈ Ftight, p ∈ A := by
      by_contra hno
      apply hnot_cap
      refine ⟨Finset.mem_sdiff.mpr ⟨hpE, hpnotS⟩, fun A hA hpA => hno ⟨A, hA, hpA⟩⟩
    rcases hex_minTight p hexA with ⟨A, hAFt, hpA, hAmin⟩
    have hAJ₀ : A ∈ J₀ := Finset.mem_filter.mpr ⟨hAFt, p, hp, hpA, hAmin⟩
    rcases hJ₀_to_J A hAJ₀ with ⟨B, hBJ, hAB⟩
    exact Finset.mem_biUnion.mpr ⟨B, hBJ, hAB hpA⟩
  have hJS_sub_R : ∀ q ∈ S, q ∈ J.biUnion id → q ∈ R := by
    intro q hqS hqJ
    rcases Finset.mem_biUnion.mp hqJ with ⟨A, hAJ, hqA⟩
    have hAJ₀ : A ∈ J₀ := (Finset.mem_filter.mp hAJ).1
    rcases Finset.mem_filter.mp hAJ₀ with ⟨hAFt, p, hpRS, hpA, hAmin⟩
    rcases Finset.mem_sdiff.mp hpRS with ⟨hpR, hpnotS⟩
    rcases Finset.mem_filter.mp hpR with ⟨hpE, u, hu, hrup⟩
    have hstep_pq : step p q :=
      Or.inl ⟨Finset.mem_sdiff.mpr ⟨hpE, hpnotS⟩, hqS, A, hAFt, hpA, hAmin, hqA⟩
    exact Finset.mem_filter.mpr ⟨hS_ok.1 hqS, u, hu, Relation.ReflTransGen.tail hrup hstep_pq⟩
  have hS_eq_cost : S.card = cost J := by
    let Sout := S.filter fun p => p ∉ J.biUnion id
    let Sin := S.filter fun p => p ∈ J.biUnion id
    have hdisj : Disjoint Sout Sin := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hunion : Sout ∪ Sin = S := by
      ext p
      simp only [Sout, Sin, Finset.mem_union, Finset.mem_filter]
      by_cases h : p ∈ J.biUnion id <;> tauto
    have hcardS : S.card = Sout.card + Sin.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hSin_eq : Sin.card = ∑ A ∈ J, b A := by
      have hbi : J.biUnion (fun A => S ∩ A) = Sin := by
        ext p
        simp only [Sin, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨A, hAJ, hpS, hpA⟩; exact ⟨hpS, A, hAJ, hpA⟩
        · rintro ⟨hpS, A, hAJ, hpA⟩; exact ⟨A, hAJ, hpS, hpA⟩
      have hpw : Set.PairwiseDisjoint (↑J : Set (Finset (ℕ × Bool))) (fun A => S ∩ A) := by
        intro A hA B hB hne
        exact (hJ_disj hA hB hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← hbi, Finset.card_biUnion hpw]
      exact Finset.sum_congr rfl fun A hA => hJ_tight A hA
    have hSout_eq : Sout.card = left J := by
      have hinj : Set.InjOn Prod.fst (↑Sout : Set (ℕ × Bool)) :=
        hS_ok.2.1.mono (Finset.filter_subset _ _)
      rw [← Finset.card_image_of_injOn hinj]
      dsimp only [left]
      congr 1
      ext n
      simp only [Sout, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpS, hpnot⟩, rfl⟩
        exact ⟨p, ⟨hS_ok.1 hpS, hpnot⟩, rfl⟩
      · rintro ⟨p, ⟨hpE, hpnot⟩, rfl⟩
        by_cases hpS : p ∈ S
        · exact ⟨p, ⟨hpS, hpnot⟩, rfl⟩
        · have hnot_lf : ¬ labelFree p := by
            intro hlf
            have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hpE, p, hlf, Relation.ReflTransGen.refl⟩
            exact hpnot (hR_sub_J (Finset.mem_sdiff.mpr ⟨hpR, hpS⟩))
          have hexq : ∃ q ∈ S, q.1 = p.1 := by
            by_contra hno
            apply hnot_lf
            refine ⟨Finset.mem_sdiff.mpr ⟨hpE, hpS⟩, fun q hqS heq => hno ⟨q, hqS, heq⟩⟩
          rcases hexq with ⟨q, hqS, hqp⟩
          have hqnot : q ∉ J.biUnion id := by
            intro hqJ
            have hqR : q ∈ R := hJS_sub_R q hqS hqJ
            rcases Finset.mem_filter.mp hqR with ⟨_, u, hu, hruq⟩
            have hstep_qp : step q p := Or.inr ⟨hqS, Finset.mem_sdiff.mpr ⟨hpE, hpS⟩, hqp.symm⟩
            have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hpE, u, hu, Relation.ReflTransGen.tail hruq hstep_qp⟩
            exact hpnot (hR_sub_J (Finset.mem_sdiff.mpr ⟨hpR, hpS⟩))
          exact ⟨q, ⟨hqS, hqnot⟩, hqp⟩
    dsimp only [cost]
    omega
  refine ⟨J, hJF, ?_, ?_⟩
  · intro K hKF
    rw [← hS_eq_cost]
    exact hweak S hS_ok K hKF
  · refine ⟨⟨S, hS_ok, hS_eq_cost⟩, ?_⟩
    rintro m ⟨S', hS', rfl⟩
    exact hweak S' hS' J hJF
