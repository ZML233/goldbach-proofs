import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Words1170B

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Finite words below the second uncountable cardinal inside an arbitrary model M of ZFC.
Part 3: interval comparison, simultaneous comparison, joint decomposition, and words1170_exists.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Words1170C
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Interval agreement and comparability -/

def Agree_M (hM : M ⊨ ZFC) (ω₁ ω₂ W s t a r : M) : Prop :=
  ∃ u v : M, Mem u (wordsSet hM ω₁) ∧ Mem v (wordsSet hM ω₁) ∧
    ∀ z : M, Mem z ω₂ → (a = z ∨ Mem a z) → (z = r ∨ Mem z r) →
      ∃ p : M, Mem p (wordsSet hM ω₁) ∧
        val (val W s) z = appendWord hM (A := ω₁) p u ∧
        val (val W t) z = appendWord hM (A := ω₁) p v

def Comparable_M (hM : M ⊨ ZFC) (ω₁ ω₂ W s t : M) : Prop :=
  ∃ E : M, Sub E ω₂ ∧ Countable_M E ∧
    ∀ a : M, Mem a ω₂ → (a = s ∨ Mem a s) → (a = t ∨ Mem a t) →
      ∃ r : M, Mem r E ∧ (a = r ∨ Mem a r) ∧ (r = s ∨ Mem r s) ∧ (r = t ∨ Mem r t) ∧
        Agree_M hM ω₁ ω₂ W s t a r

lemma comparable_symm (hM : M ⊨ ZFC) {ω₁ ω₂ W s t : M}
    (h : Comparable_M hM ω₁ ω₂ W s t) : Comparable_M hM ω₁ ω₂ W t s := by
  obtain ⟨E, hEsub, hEc, hE⟩ := h
  refine ⟨E, hEsub, hEc, fun a ha hat has => ?_⟩
  obtain ⟨r, hr, har, hrs, hrt, u, v, hu, hv, huv⟩ := hE a ha has hat
  exact ⟨r, hr, har, hrt, hrs, v, u, hv, hu, fun z hz haz hzr => by
    obtain ⟨p, hp, h1, h2⟩ := huv z hz haz hzr
    exact ⟨p, hp, h2, h1⟩⟩

lemma comparable_self (hM : M ⊨ ZFC) {ω₁ ω₂ W s : M}
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁))) (hs : Mem s ω₂) :
    Comparable_M hM ω₁ ω₂ W s s := by
  have hws_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W s)).mp (val_mem_cod hW hs)).2
  refine ⟨sing hM s, fun z hz => by rw [mem_sing_iff] at hz; exact hz ▸ hs,
    countable_sing hM s, fun a _ has _ =>
    ⟨s, (mem_sing_iff hM s s).mpr rfl, has, Or.inl rfl, Or.inl rfl,
     empWord, empWord, empWord_mem hM ω₁, empWord_mem hM ω₁, fun z hz _ _ =>
      ⟨val (val W s) z, val_mem_cod hws_f hz,
       (append_nil hM (val_mem_cod hws_f hz)).symm,
       (append_nil hM (val_mem_cod hws_f hz)).symm⟩⟩⟩

/-- Formula for Agree_M (params: W, words, addG, ω₂, s, t, a, r). -/
noncomputable def isAgreeFm : L.BoundedFormula Empty 8 :=
  (exIn (varT 1) fun u => exIn (varT 1) fun v =>
    allIn (varT 3) fun z =>
      impF (andF (orF (eqF (varT 6) (varT z)) (memF (varT 6) (varT z)))
                 (orF (eqF (varT z) (varT 7)) (memF (varT z) (varT 7))))
        (exIn (varT 1) fun p => exF fun ws => exF fun wt =>
          andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨4, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 14))
          (andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨5, by omega⟩, ⟨10, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14))
          (andF (embedFm isAppendFm (![⟨2, by omega⟩, ⟨11, by omega⟩, ⟨8, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 14))
                (embedFm isAppendFm (![⟨2, by omega⟩, ⟨11, by omega⟩, ⟨9, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14)))))) 8

lemma realize_isAgreeFm (hM : M ⊨ ZFC) {ω₁ ω₂ W addG s t a r : M}
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hs : Mem s ω₂) (ht : Mem t ω₂) :
    isAgreeFm.Realize Empty.elim ![W, wordsSet hM ω₁, addG, ω₂, s, t, a, r] ↔
      Agree_M hM ω₁ ω₂ W s t a r := by
  let words := wordsSet hM ω₁
  let xs : Fin 8 → M := ![W, words, addG, ω₂, s, t, a, r]
  have hws_f := ((mem_funSpace_iff hM ω₂ words (val W s)).mp (val_mem_cod hW hs)).2
  have hwt_f := ((mem_funSpace_iff hM ω₂ words (val W t)).mp (val_mem_cod hW ht)).2
  simp only [isAgreeFm, exIn, allIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_memF, realize_allF,
    realize_impF, realize_orF, realize_eqF, realize_embedFm,
    realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (1:ℕ) < 10 by omega),
    realize_varT_lt (show (1:ℕ) < 12 by omega), realize_varT_lt (show (3:ℕ) < 11 by omega),
    realize_varT_lt (show (6:ℕ) < 11 by omega), realize_varT_lt (show (7:ℕ) < 11 by omega),
    realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
    realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (11:ℕ) < 12 by omega),
    snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
    snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
    snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
    snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
    snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
    snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
    snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
    snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
    snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
    snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
    snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
    snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
    snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
    snoc_eq, Agree_M]
  have hx1 : xs ⟨1, by omega⟩ = words := rfl
  have hx3 : xs ⟨3, by omega⟩ = ω₂ := rfl
  have hx6 : xs ⟨6, by omega⟩ = a := rfl
  have hx7 : xs ⟨7, by omega⟩ = r := rfl
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ => ⟨u, v, hu, hv, fun z hz haz hzr => ?_⟩,
          fun ⟨u, v, hu, hv, huv⟩ => ⟨u, hu, v, hv, fun z hz ⟨haz, hzr⟩ => ?_⟩⟩
  · obtain ⟨p, hp, ws, wt, h1, h2, h3, h4⟩ := huv z hz ⟨haz, hzr⟩
    let ys : Fin 14 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs u) v) z) p) ws) wt
    have e1 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨4, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 14) j)) = ![W, s, z, ws] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have e2 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨5, by omega⟩, ⟨10, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) j)) = ![W, t, z, wt] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have e3 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨11, by omega⟩, ⟨8, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 14) j)) = ![addG, p, u, ws] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have e4 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨11, by omega⟩, ⟨9, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) j)) = ![addG, p, v, wt] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have hws_eq : ws = val (val W s) z := (val2_iff_eq hW hs hz).mp ((realize_val2EqFm W s z ws).mp (by rwa [e1] at h1))
    have hwt_eq : wt = val (val W t) z := (val2_iff_eq hW ht hz).mp ((realize_val2EqFm W t z wt).mp (by rwa [e2] at h2))
    subst hws_eq; subst hwt_eq
    exact ⟨p, hp,
      (realize_isAppendFm hM hadd haddF hp hu (val_mem_cod hws_f hz)).mp (by rwa [e3] at h3),
      (realize_isAppendFm hM hadd haddF hp hv (val_mem_cod hwt_f hz)).mp (by rwa [e4] at h4)⟩
  · obtain ⟨p, hp, h1, h2⟩ := huv z hz haz hzr
    let ys : Fin 14 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs u) v) z) p) (val (val W s) z)) (val (val W t) z)
    have e1 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨4, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 14) j)) = ![W, s, z, val (val W s) z] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have e2 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨5, by omega⟩, ⟨10, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) j)) = ![W, t, z, val (val W t) z] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have e3 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨11, by omega⟩, ⟨8, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 14) j)) = ![addG, p, u, val (val W s) z] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    have e4 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨11, by omega⟩, ⟨9, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) j)) = ![addG, p, v, val (val W t) z] := by
      funext j; fin_cases j <;> simp [ys, xs, snoc_lt, snoc_eq]
    refine ⟨p, hp, val (val W s) z, val (val W t) z, ?_, ?_, ?_, ?_⟩
    · change val2EqFm.Realize _ (fun j => ys _); rw [e1]; exact (realize_val2EqFm W s z _).mpr ((val2_iff_eq hW hs hz).mpr rfl)
    · change val2EqFm.Realize _ (fun j => ys _); rw [e2]; exact (realize_val2EqFm W t z _).mpr ((val2_iff_eq hW ht hz).mpr rfl)
    · change isAppendFm.Realize _ (fun j => ys _); rw [e3]; exact (realize_isAppendFm hM hadd haddF hp hu (val_mem_cod hws_f hz)).mpr h1
    · change isAppendFm.Realize _ (fun j => ys _); rw [e4]; exact (realize_isAppendFm hM hadd haddF hp hv (val_mem_cod hwt_f hz)).mpr h2

/-- Formula for Comparable witness E (params: W, words, addG, ω₂, s, t, E). -/
noncomputable def isCompWitnessFm : L.BoundedFormula Empty 7 :=
  (andF (subsetF (varT 6) (varT 3))
  (andF (embedFm isCountableFm (![⟨6, by omega⟩] : Fin 1 → Fin 7))
        (allIn (varT 3) fun a =>
          impF (andF (orF (eqF (varT a) (varT 4)) (memF (varT a) (varT 4)))
                     (orF (eqF (varT a) (varT 5)) (memF (varT a) (varT 5))))
            (exIn (varT 6) fun r =>
              andF (orF (eqF (varT a) (varT r)) (memF (varT a) (varT r)))
              (andF (orF (eqF (varT r) (varT 4)) (memF (varT r) (varT 4)))
              (andF (orF (eqF (varT r) (varT 5)) (memF (varT r) (varT 5)))
                    (embedFm isAgreeFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : Fin 8 → Fin 9)))))))) 7

lemma realize_isCompWitnessFm (hM : M ⊨ ZFC) {ω₁ ω₂ W addG s t E : M}
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hs : Mem s ω₂) (ht : Mem t ω₂) :
    isCompWitnessFm.Realize Empty.elim ![W, wordsSet hM ω₁, addG, ω₂, s, t, E] ↔
      (Sub E ω₂ ∧ Countable_M E ∧
        ∀ a : M, Mem a ω₂ → (a = s ∨ Mem a s) → (a = t ∨ Mem a t) →
          ∃ r : M, Mem r E ∧ (a = r ∨ Mem a r) ∧ (r = s ∨ Mem r s) ∧ (r = t ∨ Mem r t) ∧
            Agree_M hM ω₁ ω₂ W s t a r) := by
  let xs : Fin 7 → M := ![W, wordsSet hM ω₁, addG, ω₂, s, t, E]
  simp only [isCompWitnessFm, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_andF,
    realize_subsetF_var (show (6:ℕ) < 7 by omega) (show (3:ℕ) < 7 by omega),
    realize_embedFm, realize_allF, realize_impF, realize_memF, realize_exF,
    realize_orF, realize_eqF,
    realize_varT_lt (show (3:ℕ) < 8 by omega),
    realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 9 by omega),
    realize_varT_lt (show (5:ℕ) < 8 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
    realize_varT_lt (show (6:ℕ) < 9 by omega),
    realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
    realize_varT_lt (show (8:ℕ) < 9 by omega),
    snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
    snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
    snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
    snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
    snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
    snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
    snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
    snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
    snoc_eq]
  have hct : (fun j : Fin 1 => xs ((![⟨6, by omega⟩] : Fin 1 → Fin 7) j)) = ![E] := by
    funext j; fin_cases j; rfl
  refine and_congr Iff.rfl (and_congr
    ((Iff.of_eq (congrArg (isCountableFm.Realize Empty.elim) hct)).trans (realize_isCountableFm E))
    (forall_congr' fun a => ?_))
  have harg : ∀ r : M, (fun j : Fin 8 => (Fin.snoc (Fin.snoc xs a) r : Fin 9 → M)
      ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : Fin 8 → Fin 9) j)) =
      ![W, wordsSet hM ω₁, addG, ω₂, s, t, a, r] := by
    intro r; funext j; fin_cases j <;> simp [xs, snoc_lt, snoc_eq]
  refine ⟨fun h ha has hat => ?_, fun h ha ⟨has, hat⟩ => ?_⟩
  · obtain ⟨r, hr, h1, h2, h3, hag⟩ := h ha ⟨has, hat⟩
    exact ⟨r, hr, h1, h2, h3, (realize_isAgreeFm hM hadd haddF hW hs ht).mp (by rwa [harg r] at hag)⟩
  · obtain ⟨r, hr, h1, h2, h3, hag⟩ := h ha has hat
    exact ⟨r, hr, h1, h2, h3, by rw [harg r]; exact (realize_isAgreeFm hM hadd haddF hW hs ht).mpr hag⟩

theorem compare_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W addG : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om) :
    ∀ s t : M, Mem s ω₂ → Mem t ω₂ → (s = t ∨ Mem s t) → Comparable_M hM ω₁ ω₂ W s t := by
  let words := wordsSet hM ω₁
  let isCompRowFm : Fm :=
    allIn (varT 3) fun s =>
      impF (orF (eqF (varT s) (varT 4)) (memF (varT s) (varT 4)))
        (exF fun E => embedFm isCompWitnessFm
          (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 7 → Fin 7))
  let Q (t : M) : Prop :=
    ∀ s : M, Mem s ω₂ → (s = t ∨ Mem s t) → Comparable_M hM ω₁ ω₂ W s t
  have hQ : ∀ t : M, Mem t ω₂ →
      ((isCompRowFm 5).Realize Empty.elim (Fin.snoc ![W, words, addG, ω₂] t) ↔ Q t) := by
    intro t ht
    simp only [isCompRowFm, allIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, realize_orF, realize_eqF,
      BoundedFormula.realize_ex, realize_exF, realize_embedFm,
      realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_eq, Q]
    have h3 : (Fin.snoc ![W, words, addG, ω₂] t : Fin 5 → M) ⟨3, by omega⟩ = ω₂ := rfl
    have h4 : (Fin.snoc ![W, words, addG, ω₂] t : Fin 5 → M) ⟨4, by omega⟩ = t := rfl
    simp only [h3, h4]
    refine forall_congr' fun s => imp_congr_right fun hs => imp_congr_right fun _ => exists_congr fun E => ?_
    have harg : (fun j : Fin 7 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, words, addG, ω₂] t) s) E : Fin 7 → M)
        ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] : Fin 7 → Fin 7) j)) =
        ![W, words, addG, ω₂, s, t, E] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    exact (Iff.of_eq (congrArg (isCompWitnessFm.Realize Empty.elim) harg)).trans
      (realize_isCompWitnessFm hM hadd haddF hW hs ht)
  by_contra hno; push Not at hno
  obtain ⟨Bad, hBad⟩ := sep_Fm hM (notF isCompRowFm) ![W, words, addG, ω₂] ω₂
    (fun t => ¬ (isCompRowFm 5).Realize Empty.elim (Fin.snoc ![W, words, addG, ω₂] t))
    (fun t => realize_notF _ _)
  have hBne : Bad ≠ emp := by
    obtain ⟨s₀, t₀, hs₀, ht₀, hst₀, hnc₀⟩ := hno
    exact fun h => ax_emptyset hM t₀ (h ▸ (hBad t₀).mpr ⟨ht₀,
      fun hr => hnc₀ ((hQ t₀ ht₀).mp hr s₀ hs₀ hst₀)⟩)
  obtain ⟨t, htB, hmin⟩ := ord_min hM hω₂.1 (fun z hz => ((hBad z).mp hz).1) hBne
  obtain ⟨htω, htN⟩ := (hBad t).mp htB
  have hprev : ∀ d : M, Mem d t → Q d := fun d hdt => by
    have hdω := ord_trans hω₂.1 htω d hdt
    by_contra hnd
    exact hmin d ((hBad d).mpr ⟨hdω, fun hr => hnd ((hQ d hdω).mp hr)⟩) hdt
  refine htN ((hQ t htω).mpr fun s hs hst => ?_)
  rcases hst with rfl | hst
  · exact comparable_self hM hW hs
  -- s ∈ t: let D = {d ∈ t | key_t d ≤ key_t s} (countable).
  have hkt := hKi t htω
  have hks1 : Mem (val (val K t) s) ω₁ := val_mem_cod hkt.1 hst
  obtain ⟨D, hD⟩ := preimage_exists hM (val K t) t ω₁ (succ hM (val (val K t) s)) hkt.1
  have hDsub : Sub D t := fun d hd => ((hD d).mp hd).1
  have hD_cnt : Countable_M D := by
    obtain ⟨fD, hfDm, hfv⟩ := restrict_exists hM (val K t) t ω₁ D hkt.1 hDsub
    have hfD := ((mem_funSpace_iff hM D ω₁ fD).mp hfDm).2
    have hfD_to : InjOn_M fD D (succ hM (val (val K t) s)) :=
      ⟨fun d hd => ⟨val fD d, by rw [hfv d hd]; exact ((hD d).mp hd).2,
        app_val_of_funcOn hfD hd, fun y hy => (val_eq_of_app hfD hd hy).symm⟩,
       fun d₁ h1 d₂ h2 y _ h1y h2y => by
        have e1 : y = val (val K t) d₁ := (val_eq_of_app hfD h1 h1y).symm.trans (hfv d₁ h1)
        have e2 : y = val (val K t) d₂ := (val_eq_of_app hfD h2 h2y).symm.trans (hfv d₂ h2)
        exact hkt.2 d₁ (hDsub d₁ h1) d₂ (hDsub d₂ h2) (val (val K t) d₁) (val_mem_cod hkt.1 (hDsub d₁ h1))
          (app_val_of_funcOn hkt.1 (hDsub d₁ h1))
          ((e1.symm.trans e2) ▸ app_val_of_funcOn hkt.1 (hDsub d₂ h2))⟩
    exact countable_of_inj hM ⟨fD, hfD_to⟩ (countable_Iic_ω₁ hM hω₁ hks1)
  have hcomp_d : ∀ d : M, Mem d D → Comparable_M hM ω₁ ω₂ W s d := fun d hdD => by
    have hdt := hDsub d hdD
    rcases ord_trichotomy (ord_mem_isOrd hM hω₂.1 htω) hst hdt with rfl | hsd | hds
    · exact comparable_self hM hW hs
    · exact hprev d hdt s hs (Or.inr hsd)
    · exact comparable_symm hM (hprev s hst d (ord_trans hω₂.1 htω d hdt) (Or.inr hds))
  -- Choose witness E_d ⊆ ω₂ for each d ∈ D.
  let cFm : L.BoundedFormula Empty 7 :=
    embedAt isCompWitnessFm
      (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 7 → Fin 7)
  obtain ⟨Efun, hEfun, hEval⟩ := choose_witness_fun hM D (pow ω₂) cFm ![W, words, addG, ω₂, s]
    (fun d E => isCompWitnessFm.Realize Empty.elim ![W, words, addG, ω₂, s, d, E])
    (fun d E => by
      rw [realize_embedAt]
      have harg : (fun j : Fin 7 =>
          (Fin.snoc (Fin.snoc ![W, words, addG, ω₂, s] d) E : Fin 7 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 7 → Fin 7) j)) =
          ![W, words, addG, ω₂, s, d, E] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact Iff.of_eq (congrArg (isCompWitnessFm.Realize Empty.elim) harg))
    (fun d hdD => by
      obtain ⟨E, hEsub, hEc, hE⟩ := hcomp_d d hdD
      have hdω := ord_trans hω₂.1 htω d (hDsub d hdD)
      exact ⟨E, (ax_pow hM ω₂ E).mpr hEsub,
        (realize_isCompWitnessFm hM hadd haddF hW hs hdω).mpr ⟨hEsub, hEc, hE⟩⟩)
  obtain ⟨Eall, hEall⟩ := iUnion_fun_exists hM D (pow ω₂) Efun hEfun
  have hEall_sub : Sub Eall ω₂ := fun r hr => by
    obtain ⟨d, hdD, hrd⟩ := (hEall r).mp hr
    exact (ax_pow hM ω₂ (val Efun d)).mp (val_mem_cod hEfun hdD) r hrd
  have hEall_cnt : Countable_M Eall :=
    countable_iUnion hM hD_cnt hEfun hEall fun d hdD => by
      have hdω := ord_trans hω₂.1 htω d (hDsub d hdD)
      exact ((realize_isCompWitnessFm hM hadd haddF hW hs hdω).mp (hEval d hdD)).2.1
  refine ⟨Eall, hEall_sub, hEall_cnt, fun a haω has _ => ?_⟩
  have ht_ord := ord_mem_isOrd hM hω₂.1 htω
  have hat : Mem a t := by
    rcases has with rfl | has
    · exact hst
    · exact ord_trans ht_ord hst a has
  obtain ⟨d, hd, _⟩ := pivot_exists_unique hM hω₁ hω₂ hKi htω hat
  have hdD : Mem d D := (hD d).mpr ⟨hd.1,
    (mem_succ_iff hM _ _).mpr ((hd.2.2 s hst has).elim Or.inr Or.inl)⟩
  have hdω := ord_trans hω₂.1 htω d hd.1
  have hEd := ((realize_isCompWitnessFm hM hadd haddF hW hs hdω).mp (hEval d hdD)).2.2
  obtain ⟨r, hrEd, har, hrs, hrd, u, v, hu, hv, huv⟩ := hEd a haω has hd.2.1
  have hrt : r = t ∨ Mem r t := Or.inr (by
    rcases hrs with rfl | hlt
    · exact hst
    · exact ord_trans ht_ord hst r hlt)
  have hkd1 : Mem (val (val K t) d) ω₁ := val_mem_cod hkt.1 hd.1
  refine ⟨r, (hEall r).mpr ⟨d, hdD, hrEd⟩, har, hrs, hrt,
    u, snocWord hM (A := ω₁) v (val (val K t) d), hu, snocWord_mem hM hv hkd1,
    fun z hzω haz hzr => ?_⟩
  obtain ⟨p, hp, hzs, hzd⟩ := huv z hzω haz hzr
  have hzt : Mem z t := by
    rcases hzr with rfl | hlt
    · rcases hrt with rfl | hlt'
      · rcases hrs with rfl | h1
        · exact (not_mem_self hM z hst).elim
        · exact (not_mem_two_cycle hM s z ⟨hst, h1⟩).elim
      · exact hlt'
    · rcases hrt with rfl | hlt'
      · exact hlt
      · exact ord_trans ht_ord hlt' z hlt
  obtain ⟨dz, hdz, _⟩ := pivot_exists_unique hM hω₁ hω₂ hKi htω hzt
  have hz_le_d : z = d ∨ Mem z d := by
    rcases hzr with rfl | h1
    · exact hrd
    · rcases hrd with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (ord_trans (ord_mem_isOrd hM ht_ord hd.1) h2 z h1)
  have hdz_eq : dz = d := pivot_stable hM hω₂ hKi htω haz hz_le_d hd hdz
  subst hdz_eq
  refine ⟨p, hp, hzs, ?_⟩
  rw [hW_step t z dz htω hzt hdz, hzd,
    snocWord_eq_append_sing hM (appendWord_mem hM hp hv) hkd1,
    append_assoc hM hp hv (snocWord_mem hM (empWord_mem hM ω₁) hkd1),
    ← snocWord_eq_append_sing hM hv hkd1]

/-! ### Simultaneous comparison and joint decomposition -/

theorem simultaneous_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W addG T S : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om)
    (hT : FuncOn T (prod hM om om) ω₂)
    (ht_min : ∀ p : M, Mem p (prod hM om om) →
      val T (pair emp emp) = val T p ∨ Mem (val T (pair emp emp)) (val T p))
    (hSsub : Sub S ω₂) (hS : ¬ Small hM ω₂ S)
    (hSlt : ∀ a : M, Mem a S → Mem a (val T (pair emp emp))) :
    ∃ A : M, Sub A S ∧ ¬ Small hM ω₂ A ∧
      ∀ p : M, Mem p (prod hM om om) →
        ∃ u v : M, Mem u (wordsSet hM ω₁) ∧ Mem v (wordsSet hM ω₁) ∧
          ∀ a : M, Mem a A →
            ∃ q : M, Mem q (wordsSet hM ω₁) ∧
              val (val W (val T (pair emp emp))) a = appendWord hM (A := ω₁) q u ∧
              val (val W (val T p)) a = appendWord hM (A := ω₁) q v := by
  let words := wordsSet hM ω₁
  let G := prod hM om om
  let t0 := val T (pair emp emp)
  have ht0 : Mem t0 ω₂ := val_mem_cod hT ((pair_mem_prod_iff hM om om emp emp).mpr ⟨om_zero hM, om_zero hM⟩)
  -- Choose countable witness E_p ⊆ ω₂ for Comparable t0 (T p), for each p ∈ G.
  let cPFm : L.BoundedFormula Empty 8 :=
    (exF fun tp => andF (app (varT 5) (varT 6) (varT tp))
      (embedFm isCompWitnessFm
        (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩] : Fin 7 → Fin 9))) 8
  obtain ⟨Efun, hEfun, hEval⟩ := choose_witness_fun hM G (pow ω₂) cPFm ![W, words, addG, ω₂, t0, T]
    (fun p E => ∃ tp : M, App T p tp ∧ isCompWitnessFm.Realize Empty.elim ![W, words, addG, ω₂, t0, tp, E])
    (fun p E => by
      simp only [cPFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_exF, realize_andF, realize_app, realize_embedFm,
        realize_varT_lt (show (5:ℕ) < 9 by omega), realize_varT_lt (show (6:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_eq]
      refine exists_congr fun tp => and_congr_right fun _ => ?_
      have harg : (fun j : Fin 7 =>
          (Fin.snoc (Fin.snoc (Fin.snoc ![W, words, addG, ω₂, t0, T] p) E) tp : Fin 9 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩] : Fin 7 → Fin 9) j)) =
          ![W, words, addG, ω₂, t0, tp, E] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      exact Iff.of_eq (congrArg (isCompWitnessFm.Realize Empty.elim) harg))
    (fun p hp => by
      have htp := val_mem_cod hT hp
      obtain ⟨E, hEsub, hEc, hE⟩ := compare_1170 hM hω₁ hω₂ hKi hW hW_step hadd haddF t0 (val T p) ht0 htp (ht_min p hp)
      exact ⟨E, (ax_pow hM ω₂ E).mpr hEsub, val T p, app_val_of_funcOn hT hp,
        (realize_isCompWitnessFm hM hadd haddF hW ht0 htp).mpr ⟨hEsub, hEc, hE⟩⟩)
  have hEp : ∀ p : M, Mem p G →
      Sub (val Efun p) ω₂ ∧ Countable_M (val Efun p) ∧
      ∀ a : M, Mem a ω₂ → (a = t0 ∨ Mem a t0) → (a = val T p ∨ Mem a (val T p)) →
        ∃ r : M, Mem r (val Efun p) ∧ (a = r ∨ Mem a r) ∧ (r = t0 ∨ Mem r t0) ∧ (r = val T p ∨ Mem r (val T p)) ∧
          Agree_M hM ω₁ ω₂ W t0 (val T p) a r := fun p hp => by
    obtain ⟨tp, htp, hw⟩ := hEval p hp
    have heq : tp = val T p := (val_eq_of_app hT hp htp).symm; subst heq
    exact (realize_isCompWitnessFm hM hadd haddF hW ht0 (val_mem_cod hT hp)).mp hw
  obtain ⟨U, hU⟩ := iUnion_fun_exists hM G (pow ω₂) Efun hEfun
  have hUsub : Sub U ω₂ := fun r hr => by
    obtain ⟨p, hp, hrp⟩ := (hU r).mp hr; exact (hEp p hp).1 r hrp
  have hUcnt : Countable_M U :=
    countable_iUnion hM (countable_prod hM (countable_om hM) (countable_om hM)) hEfun hU
      fun p hp => (hEp p hp).2.1
  -- PickLarge on U with P a r := a ≤ r ∧ ∀ p ∈ G, Agree t0 (T p) a r.
  let P (a r : M) : Prop :=
    (a = r ∨ Mem a r) ∧ ∀ p : M, Mem p G → Agree_M hM ω₁ ω₂ W t0 (val T p) a r
  let pFm : L.BoundedFormula Empty 8 :=
    (andF (orF (eqF (varT 6) (varT 7)) (memF (varT 6) (varT 7)))
      (allIn (varT 5) fun p => exF fun tp =>
        andF (app (varT 4) (varT p) (varT tp))
          (embedFm isAgreeFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨9, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] : Fin 8 → Fin 10)))) 8
  -- Wait: pickLarge takes φ : L.BoundedFormula Empty 3 with params ![S, a, r]!
  -- So just form the fiber sets directly via sep_Fm with all params and apply smallCover!
  have hcov : ∀ a : M, Mem a S → ∃ r : M, Mem r U ∧ P a r := fun a haS => by
    have haω := hSsub a haS
    have hat0 : Mem a t0 := hSlt a haS
    let S' := sdiff hM U a
    have hS'sub : Sub S' ω₂ := fun x hx => hUsub x ((mem_sdiff_iff hM U a x).mp hx).1
    have hS'ne : S' ≠ emp := by
      have hp0 : Mem (pair emp emp) G := (pair_mem_prod_iff hM om om emp emp).mpr ⟨om_zero hM, om_zero hM⟩
      obtain ⟨r0, hr0, har0, _, _, _⟩ := (hEp _ hp0).2.2 a haω (Or.inr hat0) (Or.inr hat0)
      have hna : ¬ Mem r0 a := by
        rcases har0 with rfl | hlt
        · exact not_mem_self hM a
        · exact fun h => not_mem_two_cycle hM a r0 ⟨hlt, h⟩
      exact fun h => ax_emptyset hM r0 (h ▸ (mem_sdiff_iff hM U a r0).mpr ⟨(hU r0).mpr ⟨_, hp0, hr0⟩, hna⟩)
    obtain ⟨r, hrS', hrmin⟩ := ord_min hM hω₂.1 hS'sub hS'ne
    obtain ⟨hrU, hnra⟩ := (mem_sdiff_iff hM U a r).mp hrS'
    have har : a = r ∨ Mem a r := by
      rcases ord_trichotomy hω₂.1 haω (hUsub r hrU) with rfl | hlt | hgt
      · exact Or.inl rfl
      · exact Or.inr hlt
      · exact (hnra hgt).elim
    refine ⟨r, hrU, har, fun p hp => ?_⟩
    have hatp : a = val T p ∨ Mem a (val T p) := by
      rcases ht_min p hp with he | hlt
      · exact Or.inr (he ▸ hat0)
      · exact Or.inr (ord_trans (ord_mem_isOrd hM hω₂.1 (val_mem_cod hT hp)) hlt a hat0)
    obtain ⟨q, hqEp, haq, _, _, u, v, hu, hv, huv⟩ := (hEp p hp).2.2 a haω (Or.inr hat0) hatp
    have hqU : Mem q U := (hU q).mpr ⟨p, hp, hqEp⟩
    have hqS' : Mem q S' := (mem_sdiff_iff hM U a q).mpr ⟨hqU, by
      rcases haq with rfl | hlt
      · exact not_mem_self hM a
      · exact fun h => not_mem_two_cycle hM a q ⟨hlt, h⟩⟩
    have hrq : r = q ∨ Mem r q := by
      rcases ord_trichotomy hω₂.1 (hUsub r hrU) (hUsub q hqU) with rfl | hlt | hgt
      · exact Or.inl rfl
      · exact Or.inr hlt
      · exact (hrmin q hqS' hgt).elim
    refine ⟨u, v, hu, hv, fun z hzω haz hzr => huv z hzω haz ?_⟩
    rcases hzr with rfl | h1
    · exact hrq
    · rcases hrq with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (ord_trans (ord_mem_isOrd hM hω₂.1 (hUsub q hqU)) h2 z h1)
  -- Build Fam : U → pow ω₂ with Fam(r) = {a ∈ S | P a r} and apply smallCover!
  let aPredFm : Fm :=
    andF (orF (eqF (varT 7) (varT 8)) (memF (varT 7) (varT 8)))
      (allIn (varT 6) fun p => exF fun tp =>
        andF (app (varT 5) (varT p) (varT tp))
          (embedFm isAgreeFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨10, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : Fin 8 → Fin 11)))
  have hreal_aP : ∀ a r : M,
      ((aPredFm 9).Realize Empty.elim ![W, words, addG, ω₂, t0, T, G, a, r] ↔ P a r) := by
    intro a r
    let xs : Fin 9 → M := ![W, words, addG, ω₂, t0, T, G, a, r]
    simp only [aPredFm, allIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_orF, realize_eqF, realize_memF, realize_allF, realize_impF,
      BoundedFormula.realize_ex, realize_exF, realize_app, realize_embedFm,
      realize_varT_lt (show (5:ℕ) < 11 by omega), realize_varT_lt (show (6:ℕ) < 10 by omega),
      realize_varT_lt (show (7:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
      realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
      realize_varT_lt (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
      snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
      snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_eq, P]
    have hx5 : xs ⟨5, by omega⟩ = T := rfl
    have hx6 : xs ⟨6, by omega⟩ = G := rfl
    have hx7 : xs ⟨7, by omega⟩ = a := rfl
    have hx8 : xs ⟨8, by omega⟩ = r := rfl
    refine and_congr Iff.rfl (forall_congr' fun p => imp_congr_right fun hp => ?_)
    have harg : ∀ tp : M, (fun j : Fin 8 => (Fin.snoc (Fin.snoc xs p) tp : Fin 11 → M)
        ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨10, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : Fin 8 → Fin 11) j)) =
        ![W, words, addG, ω₂, t0, tp, a, r] := by
      intro tp; funext j; fin_cases j <;> simp [xs, snoc_lt, snoc_eq]
    constructor
    · rintro ⟨tp, htp, hag⟩
      have heq : tp = val T p := (val_eq_of_app hT hp htp).symm; subst heq
      exact (realize_isAgreeFm hM hadd haddF hW ht0 (val_mem_cod hT hp)).mp (by rwa [harg _] at hag)
    · intro hag
      refine ⟨val T p, app_val_of_funcOn hT hp, ?_⟩
      change isAgreeFm.Realize _ _; rw [harg _]
      exact (realize_isAgreeFm hM hadd haddF hW ht0 (val_mem_cod hT hp)).mpr hag
  have hex_large : ∃ r : M, Mem r U ∧ ∃ A : M, (∀ a : M, Mem a A ↔ Mem a S ∧ P a r) ∧ ¬ Small hM ω₂ A := by
    by_contra hno; push Not at hno
    let fibAFm : Fm :=
      allF fun a => iffF (memF (varT a) (varT 9))
        (andF (memF (varT a) (varT 7))
          (embedFm (aPredFm 9)
            (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨10, by omega⟩, ⟨8, by omega⟩] : Fin 9 → Fin 11)))
    obtain ⟨Fam, hFam, hFv⟩ := mk_fun_of_graph hM U (pow ω₂) fibAFm ![W, words, addG, ω₂, t0, T, G, S]
      (fun r A => ∀ a : M, Mem a A ↔ Mem a S ∧ P a r)
      (fun r A => by
        simp only [fibAFm, realize_allF, realize_iffF, realize_memF, realize_andF, realize_embedFm,
          realize_varT_lt (show (7:ℕ) < 11 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
          realize_varT_lt (show (10:ℕ) < 11 by omega),
          snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
          snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
          snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
          snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega), snoc_eq]
        refine forall_congr' fun a => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
        have harg : (fun j : Fin 9 =>
            (Fin.snoc (Fin.snoc (Fin.snoc ![W, words, addG, ω₂, t0, T, G, S] r) A) a : Fin 11 → M)
              ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨10, by omega⟩, ⟨8, by omega⟩] : Fin 9 → Fin 11) j)) =
            ![W, words, addG, ω₂, t0, T, G, a, r] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
        exact (Iff.of_eq (congrArg ((aPredFm 9).Realize Empty.elim) harg)).trans (hreal_aP a r))
      (fun r _ => by
        obtain ⟨A, hA⟩ := sep_Fm hM
          (embedFm (aPredFm 9)
            (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩] : Fin 9 → Fin 9))
          ![W, words, addG, ω₂, t0, T, G, r] S (fun a => P a r)
          (fun a => by
            rw [realize_embedFm]
            have harg : (fun j : Fin 9 => (Fin.snoc ![W, words, addG, ω₂, t0, T, G, r] a : Fin 9 → M)
                ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩] : Fin 9 → Fin 9) j)) =
                ![W, words, addG, ω₂, t0, T, G, a, r] := by
              funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
            exact (Iff.of_eq (congrArg ((aPredFm 9).Realize Empty.elim) harg)).trans (hreal_aP a r))
        exact ⟨A, hA, fun A' hA' => ax_ext hM A' A fun a => (hA' a).trans (hA a).symm⟩)
      (fun _ A _ hA => (ax_pow hM ω₂ A).mpr fun a ha => hSsub a ((hA a).mp ha).1)
    exact hS (smallCover hM hUcnt ((mem_funSpace_iff hM U (pow ω₂) Fam).mp hFam).2
      (fun r hr => hno r hr (val Fam r) (hFv r hr))
      (fun a ha => by obtain ⟨r, hr, har⟩ := hcov a ha; exact ⟨r, hr, (hFv r hr a).mpr ⟨ha, har⟩⟩))
  obtain ⟨r, _, A, hA, hAns⟩ := hex_large
  have hAsub : Sub A S := fun a ha => ((hA a).mp ha).1
  have hAne : A ≠ emp := by
    obtain ⟨x, hx⟩ := largeNonempty hM hAns
    exact fun h => ax_emptyset hM x (h ▸ hx)
  obtain ⟨a0, ha0A, ha0min⟩ := ord_min hM hω₂.1 (fun x hx => hSsub x (hAsub x hx)) hAne
  obtain ⟨_, _, ha0ag⟩ := (hA a0).mp ha0A
  refine ⟨A, hAsub, hAns, fun p hp => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := ha0ag p hp
  refine ⟨u, v, hu, hv, fun a haA => ?_⟩
  obtain ⟨_, har, _⟩ := (hA a).mp haA
  have ha0a : a0 = a ∨ Mem a0 a := by
    rcases ord_trichotomy hω₂.1 (hSsub a0 (hAsub a0 ha0A)) (hSsub a (hAsub a haA)) with rfl | hlt | hgt
    · exact Or.inl rfl
    · exact Or.inr hlt
    · exact (ha0min a haA hgt).elim
  exact huv a (hSsub a (hAsub a haA)) ha0a har

set_option maxHeartbeats 800000 in
theorem joint_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ K W addG T S : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om)
    (hT : FuncOn T (prod hM om om) ω₂)
    (ht_min : ∀ p : M, Mem p (prod hM om om) →
      val T (pair emp emp) = val T p ∨ Mem (val T (pair emp emp)) (val T p))
    (hSsub : Sub S ω₂) (hS : ¬ Small hM ω₂ S)
    (hSlt : ∀ a : M, Mem a S → Mem a (val T (pair emp emp))) :
    ∃ A : M, Sub A S ∧ ¬ Small hM ω₂ A ∧
      ∃ (P R : M → M),
        (∀ a : M, Mem a A → Mem (P a) (wordsSet hM ω₁)) ∧
        (∀ p : M, Mem p (prod hM om om) → Mem (R p) (wordsSet hM ω₁)) ∧
        (∀ a : M, Mem a A → ∀ p : M, Mem p (prod hM om om) →
          val (val W (val T p)) a = appendWord hM (A := ω₁) (P a) (R p)) := by
  let words := wordsSet hM ω₁
  let G := prod hM om om
  let t0 := val T (pair emp emp)
  have ht0 : Mem t0 ω₂ := val_mem_cod hT ((pair_mem_prod_iff hM om om emp emp).mpr ⟨om_zero hM, om_zero hM⟩)
  have hwt0_f := ((mem_funSpace_iff hM ω₂ words (val W t0)).mp (val_mem_cod hW ht0)).2
  obtain ⟨B, hBS, hBns, hsim⟩ :=
    simultaneous_1170 hM hω₁ hω₂ hKi hW hW_step hadd haddF hT ht_min hSsub hS hSlt
  -- PickLarge on B with n ∈ om: wlen (W t0 a) = n.
  let lenFm : L.BoundedFormula Empty 3 :=
    (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] : Fin 4 → Fin 6))
      (exF fun f => eqF (varT w) (pairT (varT 4) (varT f)))) 3
  -- Better: pass ![W, t0] and use mk_fun_of_graph + smallCover directly (only 12 lines)!
  let fibNFm : Fm :=
    allF fun a => iffF (memF (varT a) (varT 4))
      (andF (memF (varT a) (varT 2))
        (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7))
          (exF fun f => eqF (varT 6) (pairT (varT 3) (varT f)))))
  have hreal_len : ∀ a n : M, Mem a ω₂ →
      (((exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5))
          (exF fun f => eqF (varT 4) (pairT (varT 3) (varT f)))) 4).Realize Empty.elim ![W, t0, a, n] ↔
        wlen hM (A := ω₁) (val (val W t0) a) = n) := by
    intro a n haω
    have hwi := isWord_of_mem hM (val_mem_cod hwt0_f haω)
    simp only [exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      BoundedFormula.realize_ex, realize_exF, realize_andF, realize_embedFm,
      realize_eqF, realize_pairT,
      realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_eq]
    have harg : ∀ w : M, (fun j : Fin 4 => (Fin.snoc ![W, t0, a, n] w : Fin 5 → M)
        ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5) j)) = ![W, t0, a, w] := by
      intro w; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    constructor
    · rintro ⟨w, hv, f, he⟩
      have hweq : w = val (val W t0) a := (val2_iff_eq hW ht0 haω).mp ((realize_val2EqFm W t0 a w).mp (by rwa [harg w] at hv))
      subst hweq
      exact ((ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans he)).1
    · rintro rfl
      exact ⟨val (val W t0) a,
        by change val2EqFm.Realize _ _; rw [harg _]; exact (realize_val2EqFm W t0 a _).mpr ((val2_iff_eq hW ht0 haω).mpr rfl),
        wfn hM (A := ω₁) (val (val W t0) a), hwi.2.2⟩
  have hBsub : Sub B ω₂ := fun a ha => hSsub a (hBS a ha)
  have hex_n : ∃ n : M, Mem n om ∧ ∃ A : M, (∀ a : M, Mem a A ↔ Mem a B ∧ wlen hM (A := ω₁) (val (val W t0) a) = n) ∧ ¬ Small hM ω₂ A := by
    by_contra hno; push Not at hno
    let lPredFm : Fm :=
      exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 4 → Fin 5))
        (exF fun f => eqF (varT 4) (pairT (varT 3) (varT f)))
    obtain ⟨Fam, hFam, hFv⟩ := mk_fun_of_graph hM om (pow ω₂)
      (allF fun a => iffF (memF (varT a) (varT 4))
        (andF (memF (varT a) (varT 2))
          (embedFm (lPredFm 4) (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩] : Fin 4 → Fin 6))))
      ![W, t0, B] (fun n A => ∀ a : M, Mem a A ↔ Mem a B ∧ wlen hM (A := ω₁) (val (val W t0) a) = n)
      (fun n A => by
        simp only [realize_allF, realize_iffF, realize_memF, realize_andF, realize_embedFm,
          realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
          realize_varT_lt (show (5:ℕ) < 6 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq]
        refine forall_congr' fun a => iff_congr Iff.rfl (and_congr_right fun haB => ?_)
        have harg : (fun j : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc ![W, t0, B] n) A) a : Fin 6 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩] : Fin 4 → Fin 6) j)) = ![W, t0, a, n] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
        exact (Iff.of_eq (congrArg ((lPredFm 4).Realize Empty.elim) harg)).trans (hreal_len a n (hBsub a haB)))
      (fun n _ => by
        obtain ⟨A, hA0⟩ := sep_Fm hM
          (embedFm (lPredFm 4) (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩] : Fin 4 → Fin 5))
          ![W, t0, B, n] B (fun a => (lPredFm 4).Realize Empty.elim ![W, t0, a, n])
          (fun a => by
            rw [realize_embedFm]
            have harg : (fun j : Fin 4 => (Fin.snoc ![W, t0, B, n] a : Fin 5 → M)
                ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩] : Fin 4 → Fin 5) j)) = ![W, t0, a, n] := by
              funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
            exact Iff.of_eq (congrArg ((lPredFm 4).Realize Empty.elim) harg))
        have hA : ∀ a : M, Mem a A ↔ Mem a B ∧ wlen hM (A := ω₁) (val (val W t0) a) = n :=
          fun a => (hA0 a).trans (and_congr_right fun haB => hreal_len a n (hBsub a haB))
        exact ⟨A, hA, fun A' hA' => ax_ext hM A' A fun a => (hA' a).trans (hA a).symm⟩)
      (fun _ A _ hA => (ax_pow hM ω₂ A).mpr fun a ha => hBsub a ((hA a).mp ha).1)
    exact hBns (smallCover hM (countable_om hM) ((mem_funSpace_iff hM om (pow ω₂) Fam).mp hFam).2
      (fun n hn => hno n hn (val Fam n) (hFv n hn))
      (fun a haB => ⟨wlen hM (A := ω₁) (val (val W t0) a),
        (isWord_of_mem hM (val_mem_cod hwt0_f (hBsub a haB))).1,
        (hFv _ (isWord_of_mem hM (val_mem_cod hwt0_f (hBsub a haB))).1 a).mpr ⟨haB, rfl⟩⟩))
  obtain ⟨n, hn_om, A, hA, hAns⟩ := hex_n
  have hAS : Sub A S := fun a ha => hBS a ((hA a).mp ha).1
  have hAsub : Sub A ω₂ := fun a ha => hSsub a (hAS a ha)
  obtain ⟨a_ref, ha_ref⟩ := largeNonempty hM hAns
  -- Choose (u_p, v_p) ∈ prod words words for every p ∈ G via choose_witness_fun.
  let uvPredFm : L.BoundedFormula Empty 8 :=
    (exIn (varT 1) fun u => exIn (varT 1) fun v =>
      andF (eqF (varT 7) (pairT (varT u) (varT v)))
      (andF (exF fun tp => andF (app (varT 4) (varT 6) (varT tp))
              (allIn (varT 5) fun a => exIn (varT 1) fun q =>
                exF fun wx => exF fun wy =>
                  andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15))
                  (andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15))
                  (andF (embedFm isAppendFm (![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨8, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15))
                        (embedFm isAppendFm (![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨9, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15))))))
            (notF (notF (eqF (varT 0) (varT 0)))))) 8
  -- Cleaner: drop the dummy conjunct and extract uv_M : G → prod words words directly!
  let uvFm : L.BoundedFormula Empty 8 :=
    (exIn (varT 1) fun u => exIn (varT 1) fun v =>
      andF (eqF (varT 7) (pairT (varT u) (varT v)))
           (exF fun tp => andF (app (varT 4) (varT 6) (varT tp))
             (allIn (varT 5) fun a => exIn (varT 1) fun q =>
               exF fun wx => exF fun wy =>
                 andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15))
                 (andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15))
                 (andF (embedFm isAppendFm (![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨8, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15))
                       (embedFm isAppendFm (![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨9, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15))))))) 8
  have huv_iff : ∀ p uv : M,
      uvFm.Realize Empty.elim (Fin.snoc (Fin.snoc ![W, words, addG, t0, T, A] p) uv) ↔
      ∃ u v : M, Mem u words ∧ Mem v words ∧ uv = pair u v ∧
        ∃ tp : M, App T p tp ∧
          ∀ a : M, Mem a A → ∃ q : M, Mem q words ∧ ∃ wx wy : M,
            val2EqFm.Realize Empty.elim ![W, t0, a, wx] ∧
            val2EqFm.Realize Empty.elim ![W, tp, a, wy] ∧
            isAppendFm.Realize Empty.elim ![addG, q, u, wx] ∧
            isAppendFm.Realize Empty.elim ![addG, q, v, wy] := fun p uv => by
    simp only [uvFm, exIn, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      BoundedFormula.realize_ex, realize_exF, realize_andF, realize_memF, realize_eqF,
      realize_pairT, realize_app, realize_allF, realize_impF, realize_embedFm,
      realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (1:ℕ) < 10 by omega),
      realize_varT_lt (show (1:ℕ) < 13 by omega), realize_varT_lt (show (4:ℕ) < 11 by omega),
      realize_varT_lt (show (5:ℕ) < 12 by omega), realize_varT_lt (show (6:ℕ) < 11 by omega),
      realize_varT_lt (show (7:ℕ) < 10 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
      realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
      realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (11:ℕ) < 12 by omega),
      realize_varT_lt (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
      snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
      snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
      snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
      snoc_lt _ _ (show (1:ℕ) < 13 by omega) (show (1:ℕ) < 12 by omega),
      snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
      snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
      snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
      snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
      snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_eq]
    constructor
    · rintro ⟨u, hu, v, hv, heq, tp, htp, huv⟩
      refine ⟨u, v, hu, hv, heq, tp, htp, fun a haA => ?_⟩
      obtain ⟨q, hq, wx, wy, h1, h2, h3, h4⟩ := huv a haA
      let ys : Fin 15 → M :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, words, addG, t0, T, A] p) uv) u) v) tp) a) q) wx) wy
      have hy0 : ys ⟨0, by omega⟩ = W := by simp only [ys, snoc_lt _ _ (show (0:ℕ) < 15 by omega) (show (0:ℕ) < 14 by omega), snoc_lt _ _ (show (0:ℕ) < 14 by omega) (show (0:ℕ) < 13 by omega), snoc_lt _ _ (show (0:ℕ) < 13 by omega) (show (0:ℕ) < 12 by omega), snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega), snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega), snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega), snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega), snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega), snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega)]; rfl
      have hy2 : ys ⟨2, by omega⟩ = addG := by simp only [ys, snoc_lt _ _ (show (2:ℕ) < 15 by omega) (show (2:ℕ) < 14 by omega), snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega), snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega), snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega), snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega), snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega), snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega), snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega), snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega)]; rfl
      have hy3 : ys ⟨3, by omega⟩ = t0 := by simp only [ys, snoc_lt _ _ (show (3:ℕ) < 15 by omega) (show (3:ℕ) < 14 by omega), snoc_lt _ _ (show (3:ℕ) < 14 by omega) (show (3:ℕ) < 13 by omega), snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega), snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega), snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega), snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega), snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega), snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega), snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega)]; rfl
      have hy8 : ys ⟨8, by omega⟩ = u := by simp only [ys, snoc_lt _ _ (show (8:ℕ) < 15 by omega) (show (8:ℕ) < 14 by omega), snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega), snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega), snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega), snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega), snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega), snoc_eq]
      have hy9 : ys ⟨9, by omega⟩ = v := by simp only [ys, snoc_lt _ _ (show (9:ℕ) < 15 by omega) (show (9:ℕ) < 14 by omega), snoc_lt _ _ (show (9:ℕ) < 14 by omega) (show (9:ℕ) < 13 by omega), snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega), snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega), snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega), snoc_eq]
      have hy10 : ys ⟨10, by omega⟩ = tp := by simp only [ys, snoc_lt _ _ (show (10:ℕ) < 15 by omega) (show (10:ℕ) < 14 by omega), snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega), snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega), snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega), snoc_eq]
      have hy11 : ys ⟨11, by omega⟩ = a := by simp only [ys, snoc_lt _ _ (show (11:ℕ) < 15 by omega) (show (11:ℕ) < 14 by omega), snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega), snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega), snoc_eq]
      have hy12 : ys ⟨12, by omega⟩ = q := by simp only [ys, snoc_lt _ _ (show (12:ℕ) < 15 by omega) (show (12:ℕ) < 14 by omega), snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega), snoc_eq]
      have hy13 : ys ⟨13, by omega⟩ = wx := by simp only [ys, snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega), snoc_eq]
      have hy14 : ys ⟨14, by omega⟩ = wy := by simp only [ys, snoc_eq]
      have e1 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15) j)) = ![W, t0, a, wx] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy0, hy3, hy11, hy13]
      have e2 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15) j)) = ![W, tp, a, wy] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy0, hy10, hy11, hy14]
      have e3 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨8, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15) j)) = ![addG, q, u, wx] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy2, hy12, hy8, hy13]
      have e4 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨9, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15) j)) = ![addG, q, v, wy] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy2, hy12, hy9, hy14]
      exact ⟨q, hq, wx, wy, e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4⟩
    · rintro ⟨u, v, hu, hv, heq, tp, htp, huv⟩
      refine ⟨u, hu, v, hv, heq, tp, htp, fun a haA => ?_⟩
      obtain ⟨q, hq, wx, wy, h1, h2, h3, h4⟩ := huv a haA
      let ys : Fin 15 → M :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![W, words, addG, t0, T, A] p) uv) u) v) tp) a) q) wx) wy
      have hy0 : ys ⟨0, by omega⟩ = W := by simp only [ys, snoc_lt _ _ (show (0:ℕ) < 15 by omega) (show (0:ℕ) < 14 by omega), snoc_lt _ _ (show (0:ℕ) < 14 by omega) (show (0:ℕ) < 13 by omega), snoc_lt _ _ (show (0:ℕ) < 13 by omega) (show (0:ℕ) < 12 by omega), snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega), snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega), snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega), snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega), snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega), snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega)]; rfl
      have hy2 : ys ⟨2, by omega⟩ = addG := by simp only [ys, snoc_lt _ _ (show (2:ℕ) < 15 by omega) (show (2:ℕ) < 14 by omega), snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega), snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega), snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega), snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega), snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega), snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega), snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega), snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega)]; rfl
      have hy3 : ys ⟨3, by omega⟩ = t0 := by simp only [ys, snoc_lt _ _ (show (3:ℕ) < 15 by omega) (show (3:ℕ) < 14 by omega), snoc_lt _ _ (show (3:ℕ) < 14 by omega) (show (3:ℕ) < 13 by omega), snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega), snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega), snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega), snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega), snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega), snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega), snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega)]; rfl
      have hy8 : ys ⟨8, by omega⟩ = u := by simp only [ys, snoc_lt _ _ (show (8:ℕ) < 15 by omega) (show (8:ℕ) < 14 by omega), snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega), snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega), snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega), snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega), snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega), snoc_eq]
      have hy9 : ys ⟨9, by omega⟩ = v := by simp only [ys, snoc_lt _ _ (show (9:ℕ) < 15 by omega) (show (9:ℕ) < 14 by omega), snoc_lt _ _ (show (9:ℕ) < 14 by omega) (show (9:ℕ) < 13 by omega), snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega), snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega), snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega), snoc_eq]
      have hy10 : ys ⟨10, by omega⟩ = tp := by simp only [ys, snoc_lt _ _ (show (10:ℕ) < 15 by omega) (show (10:ℕ) < 14 by omega), snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega), snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega), snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega), snoc_eq]
      have hy11 : ys ⟨11, by omega⟩ = a := by simp only [ys, snoc_lt _ _ (show (11:ℕ) < 15 by omega) (show (11:ℕ) < 14 by omega), snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega), snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega), snoc_eq]
      have hy12 : ys ⟨12, by omega⟩ = q := by simp only [ys, snoc_lt _ _ (show (12:ℕ) < 15 by omega) (show (12:ℕ) < 14 by omega), snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega), snoc_eq]
      have hy13 : ys ⟨13, by omega⟩ = wx := by simp only [ys, snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega), snoc_eq]
      have hy14 : ys ⟨14, by omega⟩ = wy := by simp only [ys, snoc_eq]
      have e1 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15) j)) = ![W, t0, a, wx] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy0, hy3, hy11, hy13]
      have e2 : (fun j : Fin 4 => ys ((![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15) j)) = ![W, tp, a, wy] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy0, hy10, hy11, hy14]
      have e3 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨8, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 15) j)) = ![addG, q, u, wx] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy2, hy12, hy8, hy13]
      have e4 : (fun j : Fin 4 => ys ((![⟨2, by omega⟩, ⟨12, by omega⟩, ⟨9, by omega⟩, ⟨14, by omega⟩] : Fin 4 → Fin 15) j)) = ![addG, q, v, wy] := by
        funext j; fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exacts [hy2, hy12, hy9, hy14]
      exact ⟨q, hq, wx, wy,
        (e1.symm : ![W, t0, a, wx] = _) ▸ h1,
        (e2.symm : ![W, tp, a, wy] = _) ▸ h2,
        (e3.symm : ![addG, q, u, wx] = _) ▸ h3,
        (e4.symm : ![addG, q, v, wy] = _) ▸ h4⟩
  obtain ⟨uvFun, huvFun, huvVal⟩ := choose_witness_fun hM G (prod hM words words) uvFm
    ![W, words, addG, t0, T, A]
    (fun p uv => uvFm.Realize Empty.elim (Fin.snoc (Fin.snoc ![W, words, addG, t0, T, A] p) uv))
    (fun _ _ => Iff.rfl)
    (fun p hp => by
      obtain ⟨u, v, hu, hv, huv⟩ := hsim p hp
      have htp := val_mem_cod hT hp
      have hwt_f := ((mem_funSpace_iff hM ω₂ words (val W (val T p))).mp (val_mem_cod hW htp)).2
      refine ⟨pair u v, (pair_mem_prod_iff hM words words u v).mpr ⟨hu, hv⟩, (huv_iff p (pair u v)).mpr
        ⟨u, v, hu, hv, rfl, val T p, app_val_of_funcOn hT hp, fun a haA => ?_⟩⟩
      obtain ⟨q, hq, h1, h2⟩ := huv a ((hA a).mp haA).1
      have haω := hAsub a haA
      exact ⟨q, hq, val (val W t0) a, val (val W (val T p)) a,
        (realize_val2EqFm W t0 a _).mpr ((val2_iff_eq hW ht0 haω).mpr rfl),
        (realize_val2EqFm W (val T p) a _).mpr ((val2_iff_eq hW htp haω).mpr rfl),
        (realize_isAppendFm hM hadd haddF hq hu (val_mem_cod hwt0_f haω)).mpr h1,
        (realize_isAppendFm hM hadd haddF hq hv (val_mem_cod hwt_f haω)).mpr h2⟩)
  have huv_extract : ∀ p : M, Mem p G →
      ∃ u v : M, val uvFun p = pair u v ∧ Mem u words ∧ Mem v words ∧
        ∀ a : M, Mem a A → ∃ q : M, Mem q words ∧
          val (val W t0) a = appendWord hM (A := ω₁) q u ∧
          val (val W (val T p)) a = appendWord hM (A := ω₁) q v := fun p hp => by
    obtain ⟨u, v, hu, hv, heq, tp, htp, huv⟩ := (huv_iff p (val uvFun p)).mp (huvVal p hp)
    have htpeq : tp = val T p := (val_eq_of_app hT hp htp).symm; subst htpeq
    have htp_m := val_mem_cod hT hp
    have hwt_f := ((mem_funSpace_iff hM ω₂ words (val W (val T p))).mp (val_mem_cod hW htp_m)).2
    refine ⟨u, v, heq, hu, hv, fun a haA => ?_⟩
    obtain ⟨q, hq, wx, wy, h1, h2, h3, h4⟩ := huv a haA
    have haω := hAsub a haA
    have hwx : wx = val (val W t0) a := (val2_iff_eq hW ht0 haω).mp ((realize_val2EqFm W t0 a wx).mp h1)
    have hwy : wy = val (val W (val T p)) a := (val2_iff_eq hW htp_m haω).mp ((realize_val2EqFm W (val T p) a wy).mp h2)
    subst hwx; subst hwy
    exact ⟨q, hq,
      (realize_isAppendFm hM hadd haddF hq hu (val_mem_cod hwt0_f haω)).mp h3,
      (realize_isAppendFm hM hadd haddF hq hv (val_mem_cod hwt_f haω)).mp h4⟩
  classical
  let u (p : M) : M := if hp : Mem p G then (huv_extract p hp).choose else empWord
  let v (p : M) : M := if hp : Mem p G then (huv_extract p hp).choose_spec.choose else empWord
  have huv_spec : ∀ p : M, Mem p G →
      val uvFun p = pair (u p) (v p) ∧ Mem (u p) words ∧ Mem (v p) words ∧
      ∀ a : M, Mem a A → ∃ q : M, Mem q words ∧
        val (val W t0) a = appendWord hM (A := ω₁) q (u p) ∧
        val (val W (val T p)) a = appendWord hM (A := ω₁) q (v p) := fun p hp => by
    have hs := (huv_extract p hp).choose_spec.choose_spec
    have hu_eq : u p = (huv_extract p hp).choose := dif_pos hp
    have hv_eq : v p = (huv_extract p hp).choose_spec.choose := dif_pos hp
    rw [hu_eq, hv_eq]; exact hs
  let k (p : M) : M := omSub hM n (wlen hM (A := ω₁) (u p))
  have hk_spec : ∀ p : M, Mem p G → Mem (k p) om ∧
      ∀ a : M, Mem a A → ∃ q : M, Mem q words ∧
        val (val W t0) a = appendWord hM (A := ω₁) q (u p) ∧
        val (val W (val T p)) a = appendWord hM (A := ω₁) q (v p) ∧
        wlen hM (A := ω₁) q = k p := fun p hp => by
    obtain ⟨_, hu_w, _, hq_ex⟩ := huv_spec p hp
    obtain ⟨q₀, hq₀_w, hx₀, _⟩ := hq_ex a_ref ha_ref
    have hn_eq : omAdd hM (wlen hM (A := ω₁) q₀) (wlen hM (A := ω₁) (u p)) = n := by
      rw [← wlen_append hM hq₀_w hu_w, ← hx₀]; exact ((hA a_ref).mp ha_ref).2
    have hq₀_om := (isWord_of_mem hM hq₀_w).1
    have hu_om := (isWord_of_mem hM hu_w).1
    have hu_le : wlen hM (A := ω₁) (u p) = n ∨ Mem (wlen hM (A := ω₁) (u p)) n := by
      rw [← hn_eq, omAdd_comm hM hq₀_om hu_om]
      exact (ord_sub_iff hM (ord_mem_isOrd hM (om_isOrd hM) hu_om)
        (ord_mem_isOrd hM (om_isOrd hM) (omAdd_mem hM hu_om hq₀_om))).mp (omAdd_le_left hM hu_om hq₀_om)
    refine ⟨omSub_mem hM hn_om hu_om hu_le, fun a haA => ?_⟩
    obtain ⟨q, hq_w, hx, hy⟩ := hq_ex a haA
    have hq_om := (isWord_of_mem hM hq_w).1
    have hn_q : omAdd hM (wlen hM (A := ω₁) q) (wlen hM (A := ω₁) (u p)) = n := by
      rw [← wlen_append hM hq_w hu_w, ← hx]; exact ((hA a).mp haA).2
    have hq_len : wlen hM (A := ω₁) q = k p := by
      apply omAdd_left_cancel hM hu_om hq_om (omSub_mem hM hn_om hu_om hu_le)
      rw [omAdd_comm hM hu_om hq_om, hn_q, omAdd_sub_cancel hM hn_om hu_om hu_le]
    exact ⟨q, hq_w, hx, hy, hq_len⟩
  -- Build C = {r ∈ om | ∃ p ∈ G, omAdd r (wlen (u p)) = n} via sep_Fm and pick minimum l!
  let cFm : Fm :=
    exIn (varT 0) fun p => exF fun uu => exF fun vv => exF fun lu => exF fun fu =>
      andF (app (varT 1) (varT p) (pairT (varT uu) (varT vv)))
      (andF (eqF (varT uu) (pairT (varT lu) (varT fu)))
            (app (varT 2) (pairT (varT 9) (varT lu)) (varT 3)))
  -- Parameter vector: ![G, uvFun, addG, n], variable r at 4, p at 5, uu at 6, vv at 7, lu at 8, fu at 9? Wait: varT 3 is n!
  let cFm2 : Fm :=
    exIn (varT 0) fun p => exF fun uu => exF fun vv => exF fun lu => exF fun fu =>
      andF (app (varT 1) (varT p) (pairT (varT uu) (varT vv)))
      (andF (eqF (varT uu) (pairT (varT lu) (varT fu)))
            (app (varT 2) (pairT (varT 4) (varT lu)) (varT 3)))
  obtain ⟨C, hC0⟩ := sep_Fm hM cFm2 ![G, uvFun, addG, n] om
    (fun r => (cFm2 5).Realize Empty.elim (Fin.snoc ![G, uvFun, addG, n] r)) (fun _ => Iff.rfl)
  have hC : ∀ r : M, Mem r C ↔ Mem r om ∧ ∃ p : M, Mem p G ∧ k p = r := fun r =>
    (hC0 r).trans (and_congr_right fun hr_om => by
      simp only [cFm2, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_exF, realize_andF, realize_memF,
        realize_app, realize_pairT, realize_eqF,
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (1:ℕ) < 10 by omega),
        realize_varT_lt (show (2:ℕ) < 10 by omega), realize_varT_lt (show (3:ℕ) < 10 by omega),
        realize_varT_lt (show (4:ℕ) < 10 by omega), realize_varT_lt (show (5:ℕ) < 10 by omega),
        realize_varT_lt (show (6:ℕ) < 10 by omega), realize_varT_lt (show (7:ℕ) < 10 by omega),
        realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_eq]
      refine exists_congr fun p => and_congr_right fun hp => ?_
      obtain ⟨huvp, hu_w, _, _⟩ := huv_spec p hp
      have hui := isWord_of_mem hM hu_w
      have hkp_om := (hk_spec p hp).1
      constructor
      · rintro ⟨uu, vv, lu, fu, happ, heu, hadd_r⟩
        have hpeq := (val_eq_of_app huvFun hp happ).symm.trans huvp
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp hpeq
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hui.2.2.symm.trans heu)
        have hsum : omAdd hM r (wlen hM (A := ω₁) (u p)) = n :=
          (hadd r _ hr_om hui.1).symm.trans (val_eq_of_app haddF ((pair_mem_prod_iff hM om om r _).mpr ⟨hr_om, hui.1⟩) hadd_r)
        have hsum_k : omAdd hM (k p) (wlen hM (A := ω₁) (u p)) = n := by
          obtain ⟨q₀, hq₀_w, hx₀, _, hq₀k⟩ := (hk_spec p hp).2 a_ref ha_ref
          rw [← hq₀k, ← wlen_append hM hq₀_w hu_w, ← hx₀]; exact ((hA a_ref).mp ha_ref).2
        apply omAdd_left_cancel hM hui.1 hkp_om hr_om
        rw [omAdd_comm hM hui.1 hkp_om, hsum_k, omAdd_comm hM hui.1 hr_om, hsum]
      · rintro rfl
        have hsum_k : omAdd hM (k p) (wlen hM (A := ω₁) (u p)) = n := by
          obtain ⟨q₀, hq₀_w, hx₀, _, hq₀k⟩ := (hk_spec p hp).2 a_ref ha_ref
          rw [← hq₀k, ← wlen_append hM hq₀_w hu_w, ← hx₀]; exact ((hA a_ref).mp ha_ref).2
        refine ⟨u p, v p, wlen hM (A := ω₁) (u p), wfn hM (A := ω₁) (u p),
          huvp ▸ app_val_of_funcOn huvFun hp, hui.2.2, ?_⟩
        rw [← hsum_k, ← hadd (k p) _ hkp_om hui.1]
        exact app_val_of_funcOn haddF ((pair_mem_prod_iff hM om om (k p) _).mpr ⟨hkp_om, hui.1⟩))
  have hCne : C ≠ emp := by
    have hp0 : Mem (pair emp emp) G := (pair_mem_prod_iff hM om om emp emp).mpr ⟨om_zero hM, om_zero hM⟩
    intro h
    have hmem : Mem (k (pair emp emp)) C := (hC (k (pair emp emp))).mpr ⟨(hk_spec (pair emp emp) hp0).1, pair emp emp, hp0, rfl⟩
    exact ax_emptyset hM (k (pair emp emp)) (h ▸ hmem)
  obtain ⟨l, hlC, hlmin⟩ := ord_min hM (om_isOrd hM) (fun z hz => ((hC z).mp hz).1) hCne
  have hC_ex : ∃ l : M, Mem l om ∧ (∃ p : M, Mem p G ∧ k p = l) ∧
      ∀ p : M, Mem p G → l = k p ∨ Mem l (k p) := by
    obtain ⟨hl_om, hlp⟩ := (hC l).mp hlC
    refine ⟨l, hl_om, hlp, fun p hp => ?_⟩
    have hkpC : Mem (k p) C := (hC _).mpr ⟨(hk_spec p hp).1, p, hp, rfl⟩
    rcases ord_trichotomy (om_isOrd hM) hl_om (hk_spec p hp).1 with he | hlt | hgt
    · exact Or.inl he
    · exact Or.inr hlt
    · exact (hlmin _ hkpC hgt).elim
  obtain ⟨l, hl_om, ⟨p₀, hp₀, hl_eq⟩, hl_min⟩ := hC_ex
  obtain ⟨_, hu0_w, _, hq0_ex⟩ := huv_spec p₀ hp₀
  have hP_w : ∀ a : M, Mem a A → Mem (takeWord hM (A := ω₁) (val (val W t0) a) l) words := fun a haA => by
    obtain ⟨q, hq_w, hx, _, hql⟩ := (hk_spec p₀ hp₀).2 a haA
    have hl_sub : Sub l (wlen hM (A := ω₁) (val (val W t0) a)) := by
      rw [hx, wlen_append hM hq_w hu0_w, hql, hl_eq]
      exact omAdd_le_left hM hl_om (isWord_of_mem hM hu0_w).1
    exact takeWord_mem hM (val_mem_cod hwt0_f (hAsub a haA)) hl_om hl_sub
  refine ⟨A, hAS, hAns,
    fun a => takeWord hM (A := ω₁) (val (val W t0) a) l,
    fun p => appendWord hM (A := ω₁) (takeWord hM (A := ω₁) (u p₀) (omSub hM (k p) l)) (v p),
    hP_w,
    fun p hp => by
      obtain ⟨_, hu_w, hv_w, _⟩ := huv_spec p hp
      have hdiff_sub : Sub (omSub hM (k p) l) (wlen hM (A := ω₁) (u p₀)) := by
        obtain ⟨q, hq_w, hx, _, hql⟩ := (hk_spec p hp).2 a_ref ha_ref
        obtain ⟨q₀, hq₀_w, hx', _, hq₀l⟩ := (hk_spec p₀ hp₀).2 a_ref ha_ref
        have hkl := hl_min p hp
        have hdiff_om := omSub_mem hM (hk_spec p hp).1 hl_om hkl
        have hadd_kl := omAdd_sub_cancel hM (hk_spec p hp).1 hl_om hkl
        intro j hj
        have hj_om := ord_trans (om_isOrd hM) hdiff_om j hj
        have hlt_k : Mem (omAdd hM l j) (k p) := hadd_kl ▸ omAdd_mono_right hM hl_om hj_om hdiff_om hj
        have hlt_x : Mem (omAdd hM l j) (wlen hM (A := ω₁) (val (val W t0) a_ref)) := by
          rw [hx, wlen_append hM hq_w hu_w, hql]
          exact omAdd_le_left hM (hk_spec p hp).1 (isWord_of_mem hM hu_w).1 _ hlt_k
        rw [hx', wlen_append hM hq₀_w hu0_w, hq₀l, hl_eq] at hlt_x
        rcases ord_trichotomy (om_isOrd hM) hj_om (isWord_of_mem hM hu0_w).1 with rfl | h | h
        · exact (not_mem_self hM _ hlt_x).elim
        · exact h
        · have := omAdd_mono_right hM hl_om (isWord_of_mem hM hu0_w).1 hj_om h
          exact (not_mem_two_cycle hM _ _ ⟨hlt_x, this⟩).elim
      exact appendWord_mem hM (takeWord_mem hM hu0_w (omSub_mem hM (hk_spec p hp).1 hl_om (hl_min p hp)) hdiff_sub) hv_w,
    fun a haA p hp => by
      obtain ⟨_, hu_w, hv_w, _⟩ := huv_spec p hp
      obtain ⟨q, hq_w, hx, hy, hql⟩ := (hk_spec p hp).2 a haA
      obtain ⟨q₀, hq₀_w, hx', _, hq₀l⟩ := (hk_spec p₀ hp₀).2 a haA
      exact word_glue hM (val_mem_cod hwt0_f (hAsub a haA))
        (val_mem_cod ((mem_funSpace_iff hM ω₂ words (val W (val T p))).mp (val_mem_cod hW (val_mem_cod hT hp))).2 (hAsub a haA))
        hq_w hq₀_w hu_w hv_w hu0_w hx hy hx' hql (hq₀l.trans hl_eq) (hl_min p hp)⟩

end Words1170C

end Erdos1170V2
