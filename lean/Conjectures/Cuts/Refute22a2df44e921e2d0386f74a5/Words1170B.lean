import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Words1170

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Finite words below the second uncountable cardinal inside an arbitrary model M of ZFC.
Part 2: low-letter bound, large repeated letter, interval comparison,
simultaneous comparison, and joint decomposition (Words1170.low/large/joint).
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Words1170B
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Reusable helpers: word membership from step -/

lemma final_mem_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W t a d : M}
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (hω₂ : IsHartogs ω₁ ω₂) (hKi : ∀ s : M, Mem s ω₂ → InjOn_M (val K s) s ω₁)
    (ht : Mem t ω₂) (ha : Mem a t) (hd : IsPivot K t a d) :
    wmem hM (A := ω₁) (val (val K t) d) (val (val W t) a) := by
  rw [hW_step t a d ht ha hd]
  have hdω := ord_trans hω₂.1 ht d hd.1
  have haω := ord_trans hω₂.1 ht a ha
  have hwd := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W d)).mp (val_mem_cod hW hdω)).2
  exact wmem_snoc_self hM (val_mem_cod hwd haω) (val_mem_cod (hKi t ht).1 hd.1)

lemma prev_mem_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W t a d v : M}
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (hω₂ : IsHartogs ω₁ ω₂) (hKi : ∀ s : M, Mem s ω₂ → InjOn_M (val K s) s ω₁)
    (ht : Mem t ω₂) (ha : Mem a t) (hd : IsPivot K t a d)
    (hv : wmem hM (A := ω₁) v (val (val W d) a)) :
    wmem hM (A := ω₁) v (val (val W t) a) := by
  rw [hW_step t a d ht ha hd]
  have hdω := ord_trans hω₂.1 ht d hd.1
  have haω := ord_trans hω₂.1 ht a ha
  have hwd := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W d)).mp (val_mem_cod hW hdω)).2
  exact wmem_snoc_left hM (val_mem_cod hwd haω) (val_mem_cod (hKi t ht).1 hd.1) hv

lemma wmem_val_cod (hM : M ⊨ ZFC) {A w v : M} (hw : Mem w (wordsSet hM A))
    (hv : wmem hM (A := A) v w) : Mem v A := by
  obtain ⟨k, hk, rfl⟩ := hv
  exact val_mem_cod ((mem_funSpace_iff hM _ _ _).mp (isWord_of_mem hM hw).2.1).2 hk

/-! ### Part 2a: Low-letter countability bound -/

/-- Formula for: ∀ v ∈ ω₁, wmem v (val (val W t) a) → v = b ∨ Mem v b. (W, ω₁, t, b, a) -/
noncomputable def isLowPredFm : L.BoundedFormula Empty 5 :=
  (allIn (varT 1) fun v =>
    impF (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7))
                            (embedFm isWmemFm (![⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7)))
         (orF (eqF (varT v) (varT 3)) (memF (varT v) (varT 3)))) 5

lemma realize_isLowPredFm (hM : M ⊨ ZFC) {ω₁ ω₂ W t b a : M}
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (ht : Mem t ω₂) (ha : Mem a ω₂) :
    isLowPredFm.Realize Empty.elim ![W, ω₁, t, b, a] ↔
      ∀ v : M, wmem hM (A := ω₁) v (val (val W t) a) → v = b ∨ Mem v b := by
  have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp (val_mem_cod hW ht)).2
  have hw := val_mem_cod hwt_f ha
  simp only [isLowPredFm, allIn, exF, Nat.reduceAdd,
    realize_allF, realize_impF, realize_memF, BoundedFormula.realize_ex, realize_exF, realize_andF,
    realize_orF, realize_eqF, realize_embedFm,
    realize_varT_lt (show (1:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
    realize_varT_lt (show (5:ℕ) < 6 by omega),
    snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_eq]
  have h0 : (![W, ω₁, t, b, a] : Fin 5 → M) ⟨1, by omega⟩ = ω₁ := rfl
  have h3 : (![W, ω₁, t, b, a] : Fin 5 → M) ⟨3, by omega⟩ = b := rfl
  simp only [h0, h3]
  have h1 : ∀ v w : M,
      (fun j : Fin 4 => (Fin.snoc (Fin.snoc ![W, ω₁, t, b, a] v) w : Fin 7 → M)
        ((![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7) j)) = ![W, t, a, w] := by
    intro v w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
  have h2 : ∀ v w : M,
      (fun j : Fin 2 => (Fin.snoc (Fin.snoc ![W, ω₁, t, b, a] v) w : Fin 7 → M)
        ((![⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7) j)) = ![v, w] := by
    intro v w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
  constructor
  · intro h v hv
    have hv1 := wmem_val_cod hM hw hv
    exact h v hv1 ⟨val (val W t) a,
      by rw [h1 v _]; exact (realize_val2EqFm W t a _).mpr ((val2_iff_eq hW ht ha).mpr rfl),
      by rw [h2 v _]; exact (realize_isWmemFm hM hw).mpr hv⟩
  · rintro h v _ ⟨w, hval, hwm⟩
    have hweq : w = val (val W t) a :=
      (val2_iff_eq hW ht ha).mp ((realize_val2EqFm W t a w).mp (by rwa [h1 v w] at hval))
    subst hweq
    exact h v ((realize_isWmemFm hM hw).mp (by rwa [h2 v _] at hwm))

theorem low_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d)) :
    ∀ t b : M, Mem t ω₂ → Mem b ω₁ →
      ∃ S : M, (∀ a : M, Mem a S ↔ Mem a t ∧ ∀ v : M, wmem hM (A := ω₁) v (val (val W t) a) → v = b ∨ Mem v b) ∧
        Countable_M S := by
  let isLowRowFm : Fm :=
    allIn (varT 1) fun b => exF fun S =>
      andF (allF fun a => iffF (memF (varT a) (varT S))
              (andF (memF (varT a) (varT 2))
                (embedFm isLowPredFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6))))
           (embedFm isCountableFm (![⟨4, by omega⟩] : Fin 1 → Fin 5))
  let Q (t : M) : Prop :=
    ∀ b : M, Mem b ω₁ →
      ∃ S : M, (∀ a : M, Mem a S ↔ Mem a t ∧ ∀ v : M, wmem hM (A := ω₁) v (val (val W t) a) → v = b ∨ Mem v b) ∧
        Countable_M S
  have hQ : ∀ t : M, Mem t ω₂ → ((isLowRowFm 3).Realize Empty.elim (Fin.snoc ![W, ω₁] t) ↔ Q t) := by
    intro t ht
    simp only [isLowRowFm, allIn, exF, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, BoundedFormula.realize_ex, realize_exF, realize_andF,
      realize_iffF, realize_embedFm,
      realize_varT_lt (show (1:ℕ) < 4 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
      realize_varT_lt (show (3:ℕ) < 4 by omega),
      realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_eq, Q]
    have h1 : (Fin.snoc ![W, ω₁] t : Fin 3 → M) ⟨1, by omega⟩ = ω₁ := rfl
    have h2 : (Fin.snoc ![W, ω₁] t : Fin 3 → M) ⟨2, by omega⟩ = t := rfl
    simp only [h1, h2]
    refine forall_congr' fun b => imp_congr_right fun _ => exists_congr fun S => ?_
    have hct : (fun j : Fin 1 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁] t) b) S : Fin 5 → M)
        ((![⟨4, by omega⟩] : Fin 1 → Fin 5) j)) = ![S] := by
      funext j; fin_cases j; simp [snoc_eq]
    refine and_congr (forall_congr' fun a => iff_congr Iff.rfl ?_)
      (Iff.of_eq (congrArg (isCountableFm.Realize Empty.elim) hct) |>.trans (realize_isCountableFm S))
    constructor
    · rintro ⟨hat, hlp⟩
      refine ⟨hat, ?_⟩
      have haω := ord_trans hω₂.1 ht a hat
      have harg : (fun j : Fin 5 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁] t) b) S) a : Fin 6 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6) j)) =
          ![W, ω₁, t, b, a] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact (realize_isLowPredFm hM hW ht haω).mp (by rwa [harg] at hlp)
    · rintro ⟨hat, hlp⟩
      refine ⟨hat, ?_⟩
      have haω := ord_trans hω₂.1 ht a hat
      have harg : (fun j : Fin 5 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁] t) b) S) a : Fin 6 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6) j)) =
          ![W, ω₁, t, b, a] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      rw [harg]; exact (realize_isLowPredFm hM hW ht haω).mpr hlp
  by_contra hno; push Not at hno
  obtain ⟨Bad, hBad⟩ := sep_Fm hM (notF isLowRowFm) ![W, ω₁] ω₂
    (fun t => ¬ (isLowRowFm 3).Realize Empty.elim (Fin.snoc ![W, ω₁] t))
    (fun t => realize_notF _ _)
  have hBne : Bad ≠ emp := by
    obtain ⟨t₀, b₀, ht₀, hb₀, hnt₀⟩ := hno
    exact fun h => ax_emptyset hM t₀ (h ▸ (hBad t₀).mpr ⟨ht₀,
      fun hr => by obtain ⟨S, hS, hcnt⟩ := (hQ t₀ ht₀).mp hr b₀ hb₀; exact hnt₀ S hS hcnt⟩)
  obtain ⟨t, htB, hmin⟩ := ord_min hM hω₂.1 (fun z hz => ((hBad z).mp hz).1) hBne
  obtain ⟨htω, htN⟩ := (hBad t).mp htB
  have hprev : ∀ d : M, Mem d t → Q d := fun d hdt => by
    have hdω := ord_trans hω₂.1 htω d hdt
    by_contra hnd
    exact hmin d ((hBad d).mpr ⟨hdω, fun hr => hnd ((hQ d hdω).mp hr)⟩) hdt
  refine htN ((hQ t htω).mpr fun b hb => ?_)
  have hkt := hKi t htω
  obtain ⟨I, hI⟩ := preimage_exists hM (val K t) t ω₁ (succ hM b) hkt.1
  have hI_cnt : Countable_M I := by
    have hIsub : Sub I t := fun d hd => ((hI d).mp hd).1
    obtain ⟨fI, hfIm, hfv⟩ := restrict_exists hM (val K t) t ω₁ I hkt.1 hIsub
    have hfI := ((mem_funSpace_iff hM I ω₁ fI).mp hfIm).2
    have hfI_to : InjOn_M fI I (succ hM b) :=
      ⟨fun d hd => ⟨val fI d, by rw [hfv d hd]; exact ((hI d).mp hd).2,
        app_val_of_funcOn hfI hd, fun y hy => (val_eq_of_app hfI hd hy).symm⟩,
       fun d₁ h1 d₂ h2 y _ h1y h2y => by
        have e1 : y = val (val K t) d₁ := (val_eq_of_app hfI h1 h1y).symm.trans (hfv d₁ h1)
        have e2 : y = val (val K t) d₂ := (val_eq_of_app hfI h2 h2y).symm.trans (hfv d₂ h2)
        exact hkt.2 d₁ (hIsub d₁ h1) d₂ (hIsub d₂ h2) (val (val K t) d₁) (val_mem_cod hkt.1 (hIsub d₁ h1))
          (app_val_of_funcOn hkt.1 (hIsub d₁ h1))
          ((e1.symm.trans e2) ▸ app_val_of_funcOn hkt.1 (hIsub d₂ h2))⟩
    exact countable_of_inj hM ⟨fI, hfI_to⟩ (countable_Iic_ω₁ hM hω₁ hb)
  -- Build U_d = {a ∈ d | LowPred W ω₁ d b a} ∪ {d} for d ∈ I via mk_fun_of_graph.
  let fibLowFm : Fm :=
    allF fun a => iffF (memF (varT a) (varT 4))
      (orF (eqF (varT a) (varT 3))
           (andF (memF (varT a) (varT 3))
             (embedFm isLowPredFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6))))
  let isULow (d U : M) : Prop :=
    ∀ a : M, Mem a U ↔ a = d ∨ (Mem a d ∧ ∀ v : M, wmem hM (A := ω₁) v (val (val W d) a) → v = b ∨ Mem v b)
  let isULowR (d U : M) : Prop :=
    ∀ a : M, Mem a U ↔ a = d ∨ (Mem a d ∧ isLowPredFm.Realize Empty.elim ![W, ω₁, d, b, a])
  obtain ⟨Fam, hFam, hFv⟩ := mk_fun_of_graph hM I (pow ω₂) fibLowFm ![W, ω₁, b] isULowR
    (fun d U => by
      simp only [fibLowFm, realize_allF, realize_iffF, realize_orF, realize_eqF,
        realize_andF, realize_memF, realize_embedFm,
        realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_eq, isULowR]
      refine forall_congr' fun a => iff_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))
      have harg : (fun j : Fin 5 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, b] d) U) a : Fin 6 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6) j)) =
          ![W, ω₁, d, b, a] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact Iff.of_eq (congrArg (isLowPredFm.Realize Empty.elim) harg))
    (fun d _ => by
      obtain ⟨D, hD⟩ := sep_Fm hM
        (embedFm isLowPredFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 5 → Fin 5))
        ![W, ω₁, b, d] d (fun a => isLowPredFm.Realize Empty.elim ![W, ω₁, d, b, a])
        (fun a => by
          rw [realize_embedFm]
          have harg : (fun j : Fin 5 => (Fin.snoc ![W, ω₁, b, d] a : Fin 5 → M)
              ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 5 → Fin 5) j)) =
              ![W, ω₁, d, b, a] := by
            funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
          exact Iff.of_eq (congrArg (isLowPredFm.Realize Empty.elim) harg))
      refine ⟨binUnion hM (sing hM d) D, fun a => by rw [mem_binUnion_iff, mem_sing_iff, hD],
        fun U' hU' => ax_ext hM U' _ fun a => (hU' a).trans (by rw [mem_binUnion_iff, mem_sing_iff, hD])⟩)
    (fun d U hd hU => (ax_pow hM ω₂ U).mpr fun a ha => by
      have hdt := ((hI d).mp hd).1
      have hdω := ord_trans hω₂.1 htω d hdt
      rcases (hU a).mp ha with rfl | ⟨had, _⟩
      · exact hdω
      · exact ord_trans hω₂.1 hdω a had)
  have hFam_f := ((mem_funSpace_iff hM I (pow ω₂) Fam).mp hFam).2
  obtain ⟨Uall, hUall⟩ := iUnion_fun_exists hM I (pow ω₂) Fam hFam_f
  have hU_cnt : Countable_M Uall :=
    countable_iUnion hM hI_cnt hFam_f hUall fun d hd => by
      have hdt := ((hI d).mp hd).1
      have hdω := ord_trans hω₂.1 htω d hdt
      obtain ⟨Sd, hSd, hSd_c⟩ := hprev d hdt b hb
      have hSd' : ∀ a : M, Mem a (val Fam d) ↔ Mem a (binUnion hM (sing hM d) Sd) := fun a => by
        rw [hFv d hd a, mem_binUnion_iff, mem_sing_iff, hSd]
        refine or_congr Iff.rfl (and_congr_right fun had => ?_)
        exact realize_isLowPredFm hM hW hdω (ord_trans hω₂.1 hdω a had)
      have heq : val Fam d = binUnion hM (sing hM d) Sd := ax_ext hM _ _ hSd'
      rw [heq]
      exact countable_binUnion hM (countable_sing hM d) hSd_c
  obtain ⟨S, hS⟩ := sep_Fm hM
    (embedFm isLowPredFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 5 → Fin 5))
    ![W, ω₁, t, b] t (fun a => isLowPredFm.Realize Empty.elim ![W, ω₁, t, b, a])
    (fun a => by
      rw [realize_embedFm]
      have harg : (fun j : Fin 5 => (Fin.snoc ![W, ω₁, t, b] a : Fin 5 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 5 → Fin 5) j)) =
          ![W, ω₁, t, b, a] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact Iff.of_eq (congrArg (isLowPredFm.Realize Empty.elim) harg))
  have hS_iff : ∀ a : M, Mem a S ↔ Mem a t ∧ ∀ v : M, wmem hM (A := ω₁) v (val (val W t) a) → v = b ∨ Mem v b :=
    fun a => (hS a).trans (and_congr_right fun hat => realize_isLowPredFm hM hW htω (ord_trans hω₂.1 htω a hat))
  refine ⟨S, hS_iff, countable_of_sub hM ?_ hU_cnt⟩
  intro a ha
  obtain ⟨hat, hlow⟩ := (hS_iff a).mp ha
  obtain ⟨d, hd, _⟩ := pivot_exists_unique hM hω₁ hω₂ hKi htω hat
  have hkd_le : Mem (val (val K t) d) (succ hM b) :=
    (mem_succ_iff hM b _).mpr ((hlow _ (final_mem_1170 hM hW hW_step hω₂ hKi htω hat hd)).elim Or.inr Or.inl)
  have hdI : Mem d I := (hI d).mpr ⟨hd.1, hkd_le⟩
  refine (hUall a).mpr ⟨d, hdI, (hFv d hdI a).mpr ?_⟩
  rcases hd.2.1 with rfl | had
  · exact Or.inl rfl
  · refine Or.inr ⟨had, (realize_isLowPredFm hM hW (ord_trans hω₂.1 htω d hd.1) (ord_trans hω₂.1 htω a hat)).mpr ?_⟩
    exact fun v hv => hlow v (prev_mem_1170 hM hW hW_step hω₂ hKi htω hat hd hv)

/-! ### Part 2b: Repeated letter above any prescribed bound -/

/-- Formula for: ∀ v ∈ ω₁, (b = v ∨ v ∈ b) → ∃ B, (∀ a, a ∈ B ↔ a ∈ S ∧ wmem v (val (val W t) a)) ∧ Countable B.
    Parameters: (W, ω₁, t, b, S). -/
noncomputable def isHighCntFm : L.BoundedFormula Empty 5 :=
  (allIn (varT 1) fun v =>
    impF (orF (eqF (varT 3) (varT v)) (memF (varT 3) (varT v)))
      (exF fun B => andF
        (allF fun a => iffF (memF (varT a) (varT B))
          (andF (memF (varT a) (varT 4))
            (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : Fin 4 → Fin 9))
                               (embedFm isWmemFm (![⟨5, by omega⟩, ⟨8, by omega⟩] : Fin 2 → Fin 9)))))
        (embedFm isCountableFm (![⟨6, by omega⟩] : Fin 1 → Fin 7)))) 5

lemma realize_isHighCntFm (hM : M ⊨ ZFC) {ω₁ ω₂ W t b S : M}
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (ht : Mem t ω₂) (hSsub : Sub S ω₂) :
    isHighCntFm.Realize Empty.elim ![W, ω₁, t, b, S] ↔
      ∀ v : M, Mem v ω₁ → (b = v ∨ Mem b v) →
        ∃ B : M, (∀ a : M, Mem a B ↔ Mem a S ∧ wmem hM (A := ω₁) v (val (val W t) a)) ∧
          Countable_M B := by
  have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp (val_mem_cod hW ht)).2
  simp only [isHighCntFm, allIn, exF, Nat.reduceAdd,
    realize_allF, realize_impF, realize_memF, realize_orF, realize_eqF,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_iffF, realize_embedFm,
    realize_varT_lt (show (1:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
    realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
    realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
    snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
    snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
    snoc_eq]
  have h1 : (![W, ω₁, t, b, S] : Fin 5 → M) ⟨1, by omega⟩ = ω₁ := rfl
  have h3 : (![W, ω₁, t, b, S] : Fin 5 → M) ⟨3, by omega⟩ = b := rfl
  have h4 : (![W, ω₁, t, b, S] : Fin 5 → M) ⟨4, by omega⟩ = S := rfl
  simp only [h1, h3, h4]
  refine forall_congr' fun v => imp_congr_right fun _ => imp_congr_right fun _ =>
    exists_congr fun B => ?_
  have hct : (fun j : Fin 1 => (Fin.snoc (Fin.snoc ![W, ω₁, t, b, S] v) B : Fin 7 → M)
      ((![⟨6, by omega⟩] : Fin 1 → Fin 7) j)) = ![B] := by
    funext j; fin_cases j; simp [snoc_eq]
  refine and_congr (forall_congr' fun a => iff_congr Iff.rfl (and_congr_right fun haS => ?_))
    ((Iff.of_eq (congrArg (isCountableFm.Realize Empty.elim) hct)).trans (realize_isCountableFm B))
  have haω := hSsub a haS
  have hw := val_mem_cod hwt_f haω
  have harg1 : ∀ w : M,
      (fun j : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, t, b, S] v) B) a) w : Fin 9 → M)
        ((![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : Fin 4 → Fin 9) j)) =
      ![W, t, a, w] := by
    intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
  have harg2 : ∀ w : M,
      (fun j : Fin 2 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, t, b, S] v) B) a) w : Fin 9 → M)
        ((![⟨5, by omega⟩, ⟨8, by omega⟩] : Fin 2 → Fin 9) j)) =
      ![v, w] := by
    intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
  constructor
  · rintro ⟨w, hval, hwm⟩
    have hweq : w = val (val W t) a :=
      (val2_iff_eq hW ht haω).mp ((realize_val2EqFm W t a w).mp (by rwa [harg1 w] at hval))
    subst hweq
    exact (realize_isWmemFm hM hw).mp (by rwa [harg2 _] at hwm)
  · intro hv
    refine ⟨val (val W t) a, ?_, ?_⟩
    · rw [harg1]; exact (realize_val2EqFm W t a _).mpr ((val2_iff_eq hW ht haω).mpr rfl)
    · rw [harg2]; exact (realize_isWmemFm hM hw).mpr hv

theorem small_of_high_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d)) :
    ∀ t b S : M, Mem t ω₂ → Mem b ω₁ → Sub S ω₂ →
      (∀ a : M, Mem a S → Mem a t) →
      (∀ v : M, Mem v ω₁ → (b = v ∨ Mem b v) →
        ∃ B : M, (∀ a : M, Mem a B ↔ Mem a S ∧ wmem hM (A := ω₁) v (val (val W t) a)) ∧
          Countable_M B) →
      Small hM ω₂ S := by
  let isSmallRowFm : Fm :=
    allIn (varT 1) fun b => allIn (powT (varT 2)) fun S =>
      impF (subsetF (varT S) (varT 3))
        (impF (embedFm isHighCntFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6))
              (embedFm isSmallFm (![⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 6)))
  let Q (t : M) : Prop :=
    ∀ b S : M, Mem b ω₁ → Sub S ω₂ → (∀ a : M, Mem a S → Mem a t) →
      (∀ v : M, Mem v ω₁ → (b = v ∨ Mem b v) →
        ∃ B : M, (∀ a : M, Mem a B ↔ Mem a S ∧ wmem hM (A := ω₁) v (val (val W t) a)) ∧
          Countable_M B) →
      Small hM ω₂ S
  have hQ : ∀ t : M, Mem t ω₂ → ((isSmallRowFm 4).Realize Empty.elim (Fin.snoc ![W, ω₁, ω₂] t) ↔ Q t) := by
    intro t ht
    simp only [isSmallRowFm, allIn, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, realize_powT, realize_embedFm,
      realize_subsetF_var (show (5:ℕ) < 6 by omega) (show (3:ℕ) < 6 by omega),
      realize_varT_lt (show (1:ℕ) < 5 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_eq, ax_pow hM, Q]
    have h1 : (Fin.snoc ![W, ω₁, ω₂] t : Fin 4 → M) ⟨1, by omega⟩ = ω₁ := rfl
    have h2 : (Fin.snoc ![W, ω₁, ω₂] t : Fin 4 → M) ⟨2, by omega⟩ = ω₂ := rfl
    have h3 : (Fin.snoc ![W, ω₁, ω₂] t : Fin 4 → M) ⟨3, by omega⟩ = t := rfl
    simp only [h1, h2, h3]
    constructor
    · intro h b S hb hSsub hSt hh
      have harg1 : (fun j : Fin 5 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, ω₂] t) b) S : Fin 6 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6) j)) =
          ![W, ω₁, t, b, S] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      have harg2 : (fun j : Fin 2 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, ω₂] t) b) S : Fin 6 → M)
          ((![⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 6) j)) = ![ω₂, S] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact (realize_isSmallFm hM ω₂ S).mp (by
        rw [← harg2]
        exact h b hb S hSsub hSt (by rw [harg1]; exact (realize_isHighCntFm hM hW ht hSsub).mpr hh))
    · intro h b hb S hSsub hSt hh
      have harg1 : (fun j : Fin 5 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, ω₂] t) b) S : Fin 6 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6) j)) =
          ![W, ω₁, t, b, S] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      have harg2 : (fun j : Fin 2 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, ω₂] t) b) S : Fin 6 → M)
          ((![⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 6) j)) = ![ω₂, S] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      rw [harg2]
      exact (realize_isSmallFm hM ω₂ S).mpr (h b S hb hSsub hSt ((realize_isHighCntFm hM hW ht hSsub).mp (by rwa [harg1] at hh)))
  by_contra hno; push Not at hno
  obtain ⟨Bad, hBad⟩ := sep_Fm hM (notF isSmallRowFm) ![W, ω₁, ω₂] ω₂
    (fun t => ¬ (isSmallRowFm 4).Realize Empty.elim (Fin.snoc ![W, ω₁, ω₂] t))
    (fun t => realize_notF _ _)
  have hBne : Bad ≠ emp := by
    obtain ⟨t₀, b₀, S₀, ht₀, hb₀, hS₀, hSt₀, hh₀, hns₀⟩ := hno
    exact fun h => ax_emptyset hM t₀ (h ▸ (hBad t₀).mpr ⟨ht₀,
      fun hr => hns₀ ((hQ t₀ ht₀).mp hr b₀ S₀ hb₀ hS₀ hSt₀ hh₀)⟩)
  obtain ⟨t, htB, hmin⟩ := ord_min hM hω₂.1 (fun z hz => ((hBad z).mp hz).1) hBne
  obtain ⟨htω, htN⟩ := (hBad t).mp htB
  have hprev : ∀ d : M, Mem d t → Q d := fun d hdt => by
    have hdω := ord_trans hω₂.1 htω d hdt
    by_contra hnd
    exact hmin d ((hBad d).mpr ⟨hdω, fun hr => hnd ((hQ d hdω).mp hr)⟩) hdt
  refine htN ((hQ t htω).mpr fun b S hb hSsub hSt hh => ?_)
  have hkt := hKi t htω
  -- Define H = {a ∈ S | ∃ d, IsPivot (K) t a d ∧ b ≤ key_t d} via sep_Fm with kt := val K t!
  have hkt_piv : ∀ a d : M, Mem a t →
      ((Mem d t ∧ (a = d ∨ Mem a d) ∧ ∀ d' : M, Mem d' t → (a = d' ∨ Mem a d') →
          val (val K t) d = val (val K t) d' ∨ Mem (val (val K t) d) (val (val K t) d')) ↔ IsPivot K t a d) :=
    fun _ _ _ => Iff.rfl
  let isHighPivotFm : Fm :=
    exIn (varT 0) fun d =>
      andF (orF (eqF (varT 3) (varT d)) (memF (varT 3) (varT d)))
        (andF (allIn (varT 0) fun d' => impF (orF (eqF (varT 3) (varT d')) (memF (varT 3) (varT d')))
                (exF fun kd => exF fun kd' => andF (app (varT 1) (varT d) (varT kd))
                  (andF (app (varT 1) (varT d') (varT kd'))
                    (orF (eqF (varT kd) (varT kd')) (memF (varT kd) (varT kd'))))))
              (exF fun kd => andF (app (varT 1) (varT d) (varT kd))
                (orF (eqF (varT 2) (varT kd)) (memF (varT 2) (varT kd)))))
  let isHP (a : M) : Prop :=
    ∃ d : M, Mem d t ∧ (a = d ∨ Mem a d) ∧
      (∀ d' : M, Mem d' t → (a = d' ∨ Mem a d') →
        val (val K t) d = val (val K t) d' ∨ Mem (val (val K t) d) (val (val K t) d')) ∧
      (b = val (val K t) d ∨ Mem b (val (val K t) d))
  obtain ⟨H, hH⟩ := sep_Fm hM isHighPivotFm ![t, val K t, b] S isHP (fun a => by
    simp only [isHighPivotFm, exIn, allIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      BoundedFormula.realize_ex, realize_exF, realize_andF, realize_orF, realize_eqF, realize_memF,
      realize_allF, realize_impF, realize_app,
      realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (0:ℕ) < 6 by omega),
      realize_varT_lt (show (1:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
      realize_varT_lt (show (1:ℕ) < 8 by omega),
      realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (2:ℕ) < 7 by omega),
      realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
      realize_varT_lt (show (5:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_eq, isHP]
    refine exists_congr fun d => and_congr_right fun hdt => and_congr_right fun _ => and_congr ?_ ?_
    · refine forall_congr' fun d' => imp_congr_right fun hd't => imp_congr_right fun _ => ?_
      constructor
      · rintro ⟨kd, kd', h1, h2, hle⟩
        rwa [val_eq_of_app hkt.1 hdt h1, val_eq_of_app hkt.1 hd't h2]
      · intro hle
        exact ⟨val (val K t) d, val (val K t) d', app_val_of_funcOn hkt.1 hdt,
          app_val_of_funcOn hkt.1 hd't, hle⟩
    · constructor
      · rintro ⟨kd, h1, hle⟩; rwa [val_eq_of_app hkt.1 hdt h1]
      · intro hle; exact ⟨val (val K t) d, app_val_of_funcOn hkt.1 hdt, hle⟩)
  -- Show Thin H!
  have hH_thin : Thin hM ω₂ H := ⟨fun a ha => hSsub a ((hH a).mp ha).1, fun a haH => by
    obtain ⟨haS, da, hda_t, hda_ge, hda_min, hda_b⟩ := (hH a).mp haH
    have hda : IsPivot K t a da := ⟨hda_t, hda_ge, hda_min⟩
    let m := val (val K t) da
    have hm1 : Mem m ω₁ := val_mem_cod hkt.1 hda_t
    let fibUFm : Fm :=
      allF fun r => iffF (memF (varT r) (varT 5))
        (andF (memF (varT r) (varT 3))
          (andF (orF (eqF (varT 2) (varT 4)) (memF (varT 2) (varT 4)))
                (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] : Fin 4 → Fin 8))
                                   (embedFm isWmemFm (![⟨4, by omega⟩, ⟨7, by omega⟩] : Fin 2 → Fin 8)))))
    let isUv (v U : M) : Prop :=
      ∀ r : M, Mem r U ↔ Mem r S ∧ (b = v ∨ Mem b v) ∧ wmem hM (A := ω₁) v (val (val W t) r)
    obtain ⟨FamU, hFamU, hFvU⟩ := mk_fun_of_graph hM (succ hM m) (pow ω₂) fibUFm ![W, t, b, S] isUv
      (fun v U => by
        simp only [fibUFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_allF, realize_iffF, realize_memF, realize_andF,
          realize_orF, realize_eqF, BoundedFormula.realize_ex, realize_exF, realize_embedFm,
          realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
          realize_varT_lt (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_eq, isUv]
        have h2 : (Fin.snoc (Fin.snoc ![W, t, b, S] v) U : Fin 6 → M) ⟨2, by omega⟩ = b := rfl
        have h3 : (Fin.snoc (Fin.snoc ![W, t, b, S] v) U : Fin 6 → M) ⟨3, by omega⟩ = S := rfl
        have h4 : (Fin.snoc (Fin.snoc ![W, t, b, S] v) U : Fin 6 → M) ⟨4, by omega⟩ = v := by
          rw [snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq]
        try simp only [h2, h3, h4]
        refine forall_congr' fun r => iff_congr Iff.rfl (and_congr_right fun hrS => and_congr_right fun _ => ?_)
        have hrω := hSsub r hrS
        have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp (val_mem_cod hW htω)).2
        have hw := val_mem_cod hwt_f hrω
        have harg1 : ∀ w : M,
            (fun j : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, t, b, S] v) U) r) w : Fin 8 → M)
              ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] : Fin 4 → Fin 8) j)) = ![W, t, r, w] := by
          intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
        have harg2 : ∀ w : M,
            (fun j : Fin 2 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, t, b, S] v) U) r) w : Fin 8 → M)
              ((![⟨4, by omega⟩, ⟨7, by omega⟩] : Fin 2 → Fin 8) j)) = ![v, w] := by
          intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
        constructor
        · rintro ⟨w, hval, hwm⟩
          have hweq : w = val (val W t) r :=
            (val2_iff_eq hW htω hrω).mp ((realize_val2EqFm W t r w).mp (by rwa [harg1 w] at hval))
          subst hweq
          exact (realize_isWmemFm hM hw).mp (by rwa [harg2 _] at hwm)
        · intro hv
          exact ⟨val (val W t) r,
            by rw [harg1]; exact (realize_val2EqFm W t r _).mpr ((val2_iff_eq hW htω hrω).mpr rfl),
            by rw [harg2]; exact (realize_isWmemFm hM hw).mpr hv⟩)
      (fun v _ => by
        let pFm : Fm :=
          andF (orF (eqF (varT 2) (varT 4)) (memF (varT 2) (varT 4)))
               (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7))
                                  (embedFm isWmemFm (![⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7)))
        obtain ⟨U, hU⟩ := sep_Fm hM pFm ![W, t, b, S, v] S
          (fun r => (pFm 6).Realize Empty.elim (Fin.snoc ![W, t, b, S, v] r)) (fun _ => Iff.rfl)
        have hU' : isUv v U := fun r => (hU r).trans (and_congr_right fun hrS => by
          have hrω := hSsub r hrS
          have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp (val_mem_cod hW htω)).2
          have hw := val_mem_cod hwt_f hrω
          simp only [pFm, exF, Nat.reduceAdd, realize_andF, realize_orF, realize_eqF,
            realize_memF, BoundedFormula.realize_ex, realize_exF, realize_embedFm,
            realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
            snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
            snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
            snoc_eq]
          have hb2 : (![W, t, b, S, v] : Fin 5 → M) ⟨2, by omega⟩ = b := rfl
          have hv4 : (![W, t, b, S, v] : Fin 5 → M) ⟨4, by omega⟩ = v := rfl
          rw [hb2, hv4]
          refine and_congr_right fun _ => ?_
          have harg1 : ∀ w : M,
              (fun j : Fin 4 => (Fin.snoc (Fin.snoc ![W, t, b, S, v] r) w : Fin 7 → M)
                ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7) j)) = ![W, t, r, w] := by
            intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
          have harg2 : ∀ w : M,
              (fun j : Fin 2 => (Fin.snoc (Fin.snoc ![W, t, b, S, v] r) w : Fin 7 → M)
                ((![⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7) j)) = ![v, w] := by
            intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
          constructor
          · rintro ⟨w, hval, hwm⟩
            have hweq : w = val (val W t) r :=
              (val2_iff_eq hW htω hrω).mp ((realize_val2EqFm W t r w).mp (by rwa [harg1 w] at hval))
            subst hweq
            exact (realize_isWmemFm hM hw).mp (by rwa [harg2 _] at hwm)
          · intro hv
            exact ⟨val (val W t) r,
              by rw [harg1]; exact (realize_val2EqFm W t r _).mpr ((val2_iff_eq hW htω hrω).mpr rfl),
              by rw [harg2]; exact (realize_isWmemFm hM hw).mpr hv⟩)
        exact ⟨U, hU', fun U' hU'' => ax_ext hM U' U fun r => (hU'' r).trans (hU' r).symm⟩)
      (fun _ U _ hU => (ax_pow hM ω₂ U).mpr fun r hr => hSsub r ((hU r).mp hr).1)
    have hFamU_f := ((mem_funSpace_iff hM (succ hM m) (pow ω₂) FamU).mp hFamU).2
    obtain ⟨Uall, hUall⟩ := iUnion_fun_exists hM (succ hM m) (pow ω₂) FamU hFamU_f
    have hUall_cnt : Countable_M Uall :=
      countable_iUnion hM (countable_Iic_ω₁ hM hω₁ hm1) hFamU_f hUall fun v hv => by
        have hv1 : Mem v ω₁ := by
          rcases (mem_succ_iff hM m v).mp hv with h | rfl
          · exact ord_trans hω₁.1 hm1 v h
          · exact hm1
        by_cases hbv : b = v ∨ Mem b v
        · obtain ⟨B, hB, hBc⟩ := hh v hv1 hbv
          have heq : val FamU v = B := ax_ext hM _ _ fun r => by
            rw [hFvU v hv r, hB r]; exact and_congr_right fun _ => ⟨And.right, fun hr => ⟨hbv, hr⟩⟩
          rwa [heq]
        · have heq : val FamU v = emp := ax_ext hM _ _ fun r => by
            rw [hFvU v hv r]; exact ⟨fun ⟨_, hb', _⟩ => (hbv hb').elim, fun h => (ax_emptyset hM r h).elim⟩
          rw [heq]; exact countable_emp hM
    refine countable_of_sub hM ?_ hUall_cnt
    intro r hr
    obtain ⟨hrH, hra⟩ := (mem_binInter_iff hM H a r).mp hr
    obtain ⟨hrS, dr, hdr_t, hdr_ge, hdr_min, hdr_b⟩ := (hH r).mp hrH
    have hdr : IsPivot K t r dr := ⟨hdr_t, hdr_ge, hdr_min⟩
    have hmono := pivot_mono hM hω₂ hKi htω (Or.inr hra) hdr hda
    have hv_mem : Mem (val (val K t) dr) (succ hM m) :=
      (mem_succ_iff hM m _).mpr (hmono.elim (Or.inr) (Or.inl))
    exact (hUall r).mpr ⟨val (val K t) dr, hv_mem, (hFvU _ hv_mem r).mpr
      ⟨hrS, hdr_b, final_mem_1170 hM hW hW_step hω₂ hKi htω (hSt r hrS) hdr⟩⟩⟩
  -- Low pivots I = {d ∈ t | val (val K t) d ≤ b} (countable).
  obtain ⟨I, hI⟩ := preimage_exists hM (val K t) t ω₁ (succ hM b) hkt.1
  have hI_cnt : Countable_M I := by
    have hIsub : Sub I t := fun d hd => ((hI d).mp hd).1
    obtain ⟨fI, hfIm, hfv⟩ := restrict_exists hM (val K t) t ω₁ I hkt.1 hIsub
    have hfI := ((mem_funSpace_iff hM I ω₁ fI).mp hfIm).2
    have hfI_to : InjOn_M fI I (succ hM b) :=
      ⟨fun d hd => ⟨val fI d, by rw [hfv d hd]; exact ((hI d).mp hd).2,
        app_val_of_funcOn hfI hd, fun y hy => (val_eq_of_app hfI hd hy).symm⟩,
       fun d₁ h1 d₂ h2 y _ h1y h2y => by
        have e1 : y = val (val K t) d₁ := (val_eq_of_app hfI h1 h1y).symm.trans (hfv d₁ h1)
        have e2 : y = val (val K t) d₂ := (val_eq_of_app hfI h2 h2y).symm.trans (hfv d₂ h2)
        exact hkt.2 d₁ (hIsub d₁ h1) d₂ (hIsub d₂ h2) (val (val K t) d₁) (val_mem_cod hkt.1 (hIsub d₁ h1))
          (app_val_of_funcOn hkt.1 (hIsub d₁ h1))
          ((e1.symm.trans e2) ▸ app_val_of_funcOn hkt.1 (hIsub d₂ h2))⟩
    exact countable_of_inj hM ⟨fI, hfI_to⟩ (countable_Iic_ω₁ hM hω₁ hb)
  -- Build D_d = {a ∈ S | a ∈ d ∧ ∀ v, wmem v (W d a) → wmem v (W t a)} ∪ {d} for d ∈ I.
  let subWPredFm : Fm :=
    allIn (varT 1) fun v =>
      impF (exF fun wd => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7))
                              (embedFm isWmemFm (![⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7)))
           (exF fun wt => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7))
                               (embedFm isWmemFm (![⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7)))
  let isSubW (d a : M) : Prop :=
    ∀ v : M, wmem hM (A := ω₁) v (val (val W d) a) → wmem hM (A := ω₁) v (val (val W t) a)
  have hreal_subW : ∀ d a : M, Mem d ω₂ → Mem a ω₂ →
      ((subWPredFm 5).Realize Empty.elim ![W, ω₁, t, d, a] ↔ isSubW d a) := by
    intro d a hdω haω
    have hwd_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W d)).mp (val_mem_cod hW hdω)).2
    have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp (val_mem_cod hW htω)).2
    have hwd := val_mem_cod hwd_f haω
    have hwt := val_mem_cod hwt_f haω
    simp only [subWPredFm, allIn, exF, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, BoundedFormula.realize_ex, realize_exF, realize_andF, realize_embedFm,
      realize_varT_lt (show (1:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_eq, isSubW]
    have h1 : (![W, ω₁, t, d, a] : Fin 5 → M) ⟨1, by omega⟩ = ω₁ := rfl
    rw [h1]
    have ha1 : ∀ v w : M,
        (fun j : Fin 4 => (Fin.snoc (Fin.snoc ![W, ω₁, t, d, a] v) w : Fin 7 → M)
          ((![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7) j)) = ![W, d, a, w] := by
      intro v w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    have ha2 : ∀ v w : M,
        (fun j : Fin 4 => (Fin.snoc (Fin.snoc ![W, ω₁, t, d, a] v) w : Fin 7 → M)
          ((![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7) j)) = ![W, t, a, w] := by
      intro v w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    have haw : ∀ v w : M,
        (fun j : Fin 2 => (Fin.snoc (Fin.snoc ![W, ω₁, t, d, a] v) w : Fin 7 → M)
          ((![⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 2 → Fin 7) j)) = ![v, w] := by
      intro v w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    refine forall_congr' fun v => ?_
    constructor
    · intro h hv
      have hv1 := wmem_val_cod hM hwd hv
      obtain ⟨wt, hwtv, hwtw⟩ := h hv1 ⟨val (val W d) a,
        by rw [ha1]; exact (realize_val2EqFm W d a _).mpr ((val2_iff_eq hW hdω haω).mpr rfl),
        by rw [haw]; exact (realize_isWmemFm hM hwd).mpr hv⟩
      have heq : wt = val (val W t) a :=
        (val2_iff_eq hW htω haω).mp ((realize_val2EqFm W t a wt).mp (by rwa [ha2] at hwtv))
      subst heq
      exact (realize_isWmemFm hM hwt).mp (by rwa [haw] at hwtw)
    · rintro h _ ⟨wd, hwdv, hwdw⟩
      have heq : wd = val (val W d) a :=
        (val2_iff_eq hW hdω haω).mp ((realize_val2EqFm W d a wd).mp (by rwa [ha1] at hwdv))
      subst heq
      have hvt := h ((realize_isWmemFm hM hwd).mp (by rwa [haw] at hwdw))
      exact ⟨val (val W t) a,
        by rw [ha2]; exact (realize_val2EqFm W t a _).mpr ((val2_iff_eq hW htω haω).mpr rfl),
        by rw [haw]; exact (realize_isWmemFm hM hwt).mpr hvt⟩
  let fibDFm : Fm :=
    allF fun a => iffF (memF (varT a) (varT 5))
      (orF (eqF (varT a) (varT 4))
           (andF (memF (varT a) (varT 3))
             (andF (memF (varT a) (varT 4))
                   (embedFm (subWPredFm 5) (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 5 → Fin 7)))))
  let isDd (d U : M) : Prop :=
    ∀ a : M, Mem a U ↔ a = d ∨ (Mem a S ∧ Mem a d ∧ (subWPredFm 5).Realize Empty.elim ![W, ω₁, t, d, a])
  obtain ⟨FamD, hFamD, hFvD⟩ := mk_fun_of_graph hM I (pow ω₂) fibDFm ![W, ω₁, t, S] isDd
    (fun d U => by
      simp only [fibDFm, realize_allF, realize_iffF, realize_memF, realize_orF,
        realize_eqF, realize_andF, realize_embedFm,
        realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq, isDd]
      have h3 : (Fin.snoc (Fin.snoc ![W, ω₁, t, S] d) U : Fin 6 → M) ⟨3, by omega⟩ = S := rfl
      have h4 : (Fin.snoc (Fin.snoc ![W, ω₁, t, S] d) U : Fin 6 → M) ⟨4, by omega⟩ = d := by
        rw [snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq]
      try simp only [h3, h4]
      refine forall_congr' fun a => iff_congr Iff.rfl (or_congr Iff.rfl
        (and_congr_right fun _ => and_congr_right fun _ => ?_))
      have harg : (fun j : Fin 5 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, ω₁, t, S] d) U) a : Fin 7 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 5 → Fin 7) j)) =
          ![W, ω₁, t, d, a] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact Iff.of_eq (congrArg ((subWPredFm 5).Realize Empty.elim) harg))
    (fun d _ => by
      obtain ⟨D, hD⟩ := sep_Fm hM
        (andF (memF (varT 5) (varT 4))
              (embedFm (subWPredFm 5) (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6)))
        ![W, ω₁, t, S, d] S
        (fun a => Mem a d ∧ (subWPredFm 5).Realize Empty.elim ![W, ω₁, t, d, a])
        (fun a => by
          simp only [realize_andF, realize_memF, realize_embedFm,
            realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
            snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq]
          have hd4 : (![W, ω₁, t, S, d] : Fin 5 → M) ⟨4, by omega⟩ = d := rfl
          rw [hd4]
          refine and_congr_right fun _ => ?_
          have harg : (fun j : Fin 5 => (Fin.snoc ![W, ω₁, t, S, d] a : Fin 6 → M)
              ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : Fin 5 → Fin 6) j)) =
              ![W, ω₁, t, d, a] := by
            funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
          exact Iff.of_eq (congrArg ((subWPredFm 5).Realize Empty.elim) harg))
      refine ⟨binUnion hM (sing hM d) D, fun a => by rw [mem_binUnion_iff, mem_sing_iff, hD],
        fun U' hU' => ax_ext hM U' _ fun a => (hU' a).trans (by rw [mem_binUnion_iff, mem_sing_iff, hD])⟩)
    (fun d U hd hU => (ax_pow hM ω₂ U).mpr fun a ha => by
      have hdt := ((hI d).mp hd).1
      rcases (hU a).mp ha with rfl | ⟨haS, _, _⟩
      · exact ord_trans hω₂.1 htω a hdt
      · exact hSsub a haS)
  have hFamD_f := ((mem_funSpace_iff hM I (pow ω₂) FamD).mp hFamD).2
  have hR_small : Small hM ω₂ (sdiff hM S H) := by
    refine smallCover hM hI_cnt hFamD_f (fun d hd => ?_) (fun a ha => ?_)
    · have hdt := ((hI d).mp hd).1
      have hdω := ord_trans hω₂.1 htω d hdt
      let dFm : Fm :=
        andF (memF (varT 4) (varT 3))
             (embedFm (subWPredFm 5) (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 5 → Fin 5))
      have hdFm_iff : ∀ a : M, Mem a S →
          ((dFm 5).Realize Empty.elim (Fin.snoc ![W, ω₁, t, d] a) ↔ Mem a d ∧ isSubW d a) := fun a haS => by
        simp only [dFm, realize_andF, realize_memF, realize_embedFm,
          realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega), snoc_eq]
        have hd3 : (![W, ω₁, t, d] : Fin 4 → M) ⟨3, by omega⟩ = d := rfl
        rw [hd3]
        refine and_congr_right fun _ => ?_
        have harg : (fun j : Fin 5 => (Fin.snoc ![W, ω₁, t, d] a : Fin 5 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 5 → Fin 5) j)) =
            ![W, ω₁, t, d, a] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
        rw [harg]; exact hreal_subW d a hdω (hSsub a haS)
      obtain ⟨D, hD0⟩ := sep_Fm hM dFm ![W, ω₁, t, d] S
        (fun a => (dFm 5).Realize Empty.elim (Fin.snoc ![W, ω₁, t, d] a)) (fun _ => Iff.rfl)
      have hD : ∀ a : M, Mem a D ↔ Mem a S ∧ Mem a d ∧ isSubW d a := fun a =>
        (hD0 a).trans (and_congr_right fun haS => hdFm_iff a haS)
      have hD_small : Small hM ω₂ D := hprev d hdt b D hb
        (fun a ha => hSsub a ((hD a).mp ha).1)
        (fun a ha => ((hD a).mp ha).2.1)
        (fun v hv hbv => by
          obtain ⟨B, hB, hBc⟩ := hh v hv hbv
          let wFm : Fm :=
            exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5))
                              (embedFm isWmemFm (![⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 2 → Fin 5))
          obtain ⟨B', hB'0⟩ := sep_Fm hM wFm ![W, d, v] D
            (fun a => (wFm 4).Realize Empty.elim (Fin.snoc ![W, d, v] a)) (fun _ => Iff.rfl)
          have hB' : ∀ a : M, Mem a B' ↔ Mem a D ∧ wmem hM (A := ω₁) v (val (val W d) a) := fun a =>
            (hB'0 a).trans (and_congr_right fun haD => by
              have haω := hSsub a ((hD a).mp haD).1
              have hwd_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W d)).mp (val_mem_cod hW hdω)).2
              have hwd := val_mem_cod hwd_f haω
              simp only [wFm, exF, Nat.reduceAdd, BoundedFormula.realize_ex, realize_exF, realize_andF, realize_embedFm]
              have h1 : ∀ w : M, (fun j : Fin 4 => (Fin.snoc (Fin.snoc ![W, d, v] a) w : Fin 5 → M)
                  ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5) j)) = ![W, d, a, w] := by
                intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
              have h2 : ∀ w : M, (fun j : Fin 2 => (Fin.snoc (Fin.snoc ![W, d, v] a) w : Fin 5 → M)
                  ((![⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 2 → Fin 5) j)) = ![v, w] := by
                intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
              constructor
              · rintro ⟨w, hval, hwm⟩
                have heq : w = val (val W d) a :=
                  (val2_iff_eq hW hdω haω).mp ((realize_val2EqFm W d a w).mp (by rwa [h1 w] at hval))
                subst heq
                exact (realize_isWmemFm hM hwd).mp (by rwa [h2 _] at hwm)
              · intro hvd
                exact ⟨val (val W d) a,
                  by rw [h1]; exact (realize_val2EqFm W d a _).mpr ((val2_iff_eq hW hdω haω).mpr rfl),
                  by rw [h2]; exact (realize_isWmemFm hM hwd).mpr hvd⟩)
          refine ⟨B', hB', countable_of_sub hM (fun a ha => ?_) hBc⟩
          obtain ⟨haD, hvd⟩ := (hB' a).mp ha
          obtain ⟨haS, _, hsub⟩ := (hD a).mp haD
          exact (hB a).mpr ⟨haS, hsub v hvd⟩)
      have heq : val FamD d = binUnion hM (sing hM d) D := ax_ext hM _ _ fun a => by
        rw [hFvD d hd a, mem_binUnion_iff, mem_sing_iff, hD]
        refine or_congr Iff.rfl (and_congr_right fun haS => and_congr_right fun _ =>
          hreal_subW d a hdω (hSsub a haS))
      rw [heq]
      exact smallUnion hM (countableSmall hM (fun z hz => by rw [mem_sing_iff] at hz; exact hz ▸ hdω) (countable_sing hM d)) hD_small
    · obtain ⟨haS, haNH⟩ := (mem_sdiff_iff hM S H a).mp ha
      have hat := hSt a haS
      obtain ⟨d, hd, _⟩ := pivot_exists_unique hM hω₁ hω₂ hKi htω hat
      have hkd_le : Mem (val (val K t) d) (succ hM b) := by
        rw [mem_succ_iff]
        rcases ord_trichotomy_all hM (ord_mem_isOrd hM hω₁.1 (val_mem_cod hkt.1 hd.1)) (ord_mem_isOrd hM hω₁.1 hb) with he | hlt | hgt
        · exact Or.inr he
        · exact Or.inl hlt
        · exact (haNH ((hH a).mpr ⟨haS, d, hd.1, hd.2.1, hd.2.2, Or.inr hgt⟩)).elim
      have hdI : Mem d I := (hI d).mpr ⟨hd.1, hkd_le⟩
      refine ⟨d, hdI, (hFvD d hdI a).mpr ?_⟩
      rcases hd.2.1 with rfl | had
      · exact Or.inl rfl
      · exact Or.inr ⟨haS, had, (hreal_subW d a (ord_trans hω₂.1 htω d hd.1) (hSsub a haS)).mpr
          fun v hv => prev_mem_1170 hM hW hW_step hω₂ hKi htω hat hd hv⟩
  have hS_eq : S = binUnion hM H (sdiff hM S H) := ax_ext hM S _ fun a => by
    rw [mem_binUnion_iff, mem_sdiff_iff]
    by_cases haH : Mem a H
    · exact ⟨fun _ => Or.inl haH, fun _ => ((hH a).mp haH).1⟩
    · exact ⟨fun haS => Or.inr ⟨haS, haH⟩, fun h => h.elim (fun h1 => (haH h1).elim) And.left⟩
  rw [hS_eq]
  exact smallUnion hM (thinSmall hM hH_thin) hR_small

theorem large_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W t S b : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (ht : Mem t ω₂) (hSsub : Sub S ω₂) (hS : ¬ Small hM ω₂ S)
    (hSt : ∀ a : M, Mem a S → Mem a t) (hb : Mem b ω₁) :
    ∃ v : M, Mem v ω₁ ∧ (b = v ∨ Mem b v) ∧
      ∃ B : M, (∀ a : M, Mem a B ↔ Mem a S ∧ wmem hM (A := ω₁) v (val (val W t) a)) ∧
        ¬ Countable_M B := by
  by_contra hno; push Not at hno
  refine hS (small_of_high_1170 hM hω₁ hω₂ hKi hW hW_step t b S ht hb hSsub hSt fun v hv hbv => ?_)
  let wFm : Fm :=
    exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5))
                      (embedFm isWmemFm (![⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 2 → Fin 5))
  obtain ⟨B, hB⟩ := sep_Fm hM wFm ![W, t, v] S (fun a => (wFm 4).Realize Empty.elim (Fin.snoc ![W, t, v] a))
    (fun _ => Iff.rfl)
  have hB' : ∀ a : M, Mem a B ↔ Mem a S ∧ wmem hM (A := ω₁) v (val (val W t) a) := fun a =>
    (hB a).trans (and_congr_right fun haS => by
      have haω := hSsub a haS
      have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp (val_mem_cod hW ht)).2
      have hw := val_mem_cod hwt_f haω
      simp only [wFm, exF, Nat.reduceAdd, BoundedFormula.realize_ex, realize_exF, realize_andF, realize_embedFm]
      have h1 : ∀ w : M, (fun j : Fin 4 => (Fin.snoc (Fin.snoc ![W, t, v] a) w : Fin 5 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5) j)) = ![W, t, a, w] := by
        intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      have h2 : ∀ w : M, (fun j : Fin 2 => (Fin.snoc (Fin.snoc ![W, t, v] a) w : Fin 5 → M)
          ((![⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 2 → Fin 5) j)) = ![v, w] := by
        intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      constructor
      · rintro ⟨w, hval, hwm⟩
        have heq : w = val (val W t) a :=
          (val2_iff_eq hW ht haω).mp ((realize_val2EqFm W t a w).mp (by rwa [h1 w] at hval))
        subst heq
        exact (realize_isWmemFm hM hw).mp (by rwa [h2 _] at hwm)
      · intro hv'
        exact ⟨val (val W t) a,
          by rw [h1]; exact (realize_val2EqFm W t a _).mpr ((val2_iff_eq hW ht haω).mpr rfl),
          by rw [h2]; exact (realize_isWmemFm hM hw).mpr hv'⟩)
  exact ⟨B, hB', hno v hv hbv B hB'⟩

end Words1170B

end Erdos1170V2
