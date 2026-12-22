import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCCard

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
The non-CH branch of Erdos problem 1170 inside an arbitrary model M of ZFC.
For e : omega_2 -> P(omega) injective, the lexicographic colouring on omega_2
cannot have a homogeneous copy of omega_1 (hence not of any alpha >= omega_1):
the first-difference index and initial segment produce an injection from omega_1 into
the countable set omega x Finset(omega).
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Order1170
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

def ltLex (A B : M) : Prop :=
  ∃ n : M, Mem n om ∧ Mem n B ∧ ¬ Mem n A ∧ ∀ k : M, Mem k n → (Mem k A ↔ Mem k B)

lemma ltLex_asymm (hM : M ⊨ ZFC) {A B : M} (h1 : ltLex A B) (h2 : ltLex B A) : False := by
  obtain ⟨n₁, hn₁, h1B, h1nA, hag1⟩ := h1
  obtain ⟨n₂, hn₂, h2A, h2nB, hag2⟩ := h2
  rcases ord_trichotomy (om_isOrd hM) hn₁ hn₂ with rfl | hlt | hgt
  · exact h1nA h2A
  · exact h1nA ((hag2 n₁ hlt).mp h1B)
  · exact h2nB ((hag1 n₂ hgt).mp h2A)

lemma ltLex_trans (hM : M ⊨ ZFC) {A B C : M} (h1 : ltLex A B) (h2 : ltLex B C) : ltLex A C := by
  obtain ⟨n₁, hn₁, h1B, h1nA, hag1⟩ := h1
  obtain ⟨n₂, hn₂, h2C, h2nB, hag2⟩ := h2
  rcases ord_trichotomy (om_isOrd hM) hn₁ hn₂ with rfl | hlt | hgt
  · exact (h2nB h1B).elim
  · exact ⟨n₁, hn₁, (hag2 n₁ hlt).mp h1B, h1nA, fun k hk =>
      (hag1 k hk).trans (hag2 k (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn₂) hlt k hk))⟩
  · exact ⟨n₂, hn₂, h2C, fun h2A => h2nB ((hag1 n₂ hgt).mp h2A), fun k hk =>
      (hag1 k (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn₁) hgt k hk)).trans (hag2 k hk)⟩

lemma ltLex_total (hM : M ⊨ ZFC) {A B : M} (hA : Sub A om) (hB : Sub B om) (hne : A ≠ B) :
    ltLex A B ∨ ltLex B A := by
  let D := binUnion hM (sdiff hM A B) (sdiff hM B A)
  have hDom : Sub D om := fun z hz => by
    rcases (mem_binUnion_iff hM _ _ z).mp hz with h | h
    · exact hA z ((mem_sdiff_iff hM A B z).mp h).1
    · exact hB z ((mem_sdiff_iff hM B A z).mp h).1
  have hDne : D ≠ emp := fun he => hne (ax_ext hM A B fun z =>
    ⟨fun hzA => by
      by_contra hnz
      exact ax_emptyset hM z (he ▸ (mem_binUnion_iff hM _ _ z).mpr
        (Or.inl ((mem_sdiff_iff hM A B z).mpr ⟨hzA, hnz⟩))),
     fun hzB => by
      by_contra hnz
      exact ax_emptyset hM z (he ▸ (mem_binUnion_iff hM _ _ z).mpr
        (Or.inr ((mem_sdiff_iff hM B A z).mpr ⟨hzB, hnz⟩)))⟩)
  obtain ⟨n, hnD, hmin⟩ := ord_min hM (om_isOrd hM) hDom hDne
  have hno : ∀ k : M, Mem k n → (Mem k A ↔ Mem k B) := fun k hk =>
    ⟨fun hkA => by
      by_contra hnk
      exact hmin k ((mem_binUnion_iff hM _ _ k).mpr
        (Or.inl ((mem_sdiff_iff hM A B k).mpr ⟨hkA, hnk⟩))) hk,
     fun hkB => by
      by_contra hnk
      exact hmin k ((mem_binUnion_iff hM _ _ k).mpr
        (Or.inr ((mem_sdiff_iff hM B A k).mpr ⟨hkB, hnk⟩))) hk⟩
  rcases (mem_binUnion_iff hM _ _ n).mp hnD with h1 | h2
  · obtain ⟨hnA, hnB⟩ := (mem_sdiff_iff hM A B n).mp h1
    exact Or.inr ⟨n, hDom n hnD, hnA, hnB, fun k hk => (hno k hk).symm⟩
  · obtain ⟨hnB, hnA⟩ := (mem_sdiff_iff hM B A n).mp h2
    exact Or.inl ⟨n, hDom n hnD, hnB, hnA, hno⟩

lemma ltLex_unique (hM : M ⊨ ZFC) {A B n₁ n₂ : M}
    (hn₁ : Mem n₁ om) (h1B : Mem n₁ B) (h1nA : ¬ Mem n₁ A)
    (hag1 : ∀ k : M, Mem k n₁ → (Mem k A ↔ Mem k B))
    (hn₂ : Mem n₂ om) (h2B : Mem n₂ B) (h2nA : ¬ Mem n₂ A)
    (hag2 : ∀ k : M, Mem k n₂ → (Mem k A ↔ Mem k B)) : n₁ = n₂ := by
  rcases ord_trichotomy (om_isOrd hM) hn₁ hn₂ with rfl | hlt | hgt
  · rfl
  · exact (h1nA ((hag2 n₁ hlt).mpr h1B)).elim
  · exact (h2nA ((hag1 n₂ hgt).mpr h2B)).elim

lemma sub_om_fin_mem_finset (hM : M ⊨ ZFC) {n S : M} (hn : Mem n om) (hSn : Sub S n) :
    Mem S (finsetSet hM om) := by
  obtain ⟨id_n, hid_n⟩ := bij_refl hM n
  have hn_fin : IsFinset hM om n := ⟨ord_trans (om_isOrd hM) hn, n, hn, id_n, hid_n⟩
  exact (mem_finsetSet_iff hM om S).mpr (finset_sub_isFinset hM hn_fin hSn).1

/-- Core non-CH contradiction: no strictly ltLex-monotone g : ω₁ → P(ω) exists. -/
private lemma no_strictMono_ω₁_pow_om (hM : M ⊨ ZFC) {ω₁ g : M} (hω₁ : IsHartogs om ω₁)
    (hg : FuncOn g ω₁ (pow om))
    (hmono : ∀ i j : M, Mem i ω₁ → Mem j ω₁ → Mem i j → ltLex (val g i) (val g j)) : False := by
  let enc (i p : M) : Prop := ∃ A B n S : M,
    App g i A ∧ App g (succ hM i) B ∧ Mem n om ∧ Mem n B ∧ ¬ Mem n A ∧
    (∀ k : M, Mem k n → (Mem k A ↔ Mem k B)) ∧
    S = binInter hM A n ∧ p = pair n S
  let encFm : Fm :=
    exF fun si => exF fun A => exF fun B => exIn omT fun n => exF fun S =>
      andF (allF fun z => iffF (memF (varT z) (varT si)) (orF (memF (varT z) (varT 1)) (eqF (varT z) (varT 1))))
        (andF (app (varT 0) (varT 1) (varT A))
          (andF (app (varT 0) (varT si) (varT B))
            (andF (memF (varT n) (varT B))
              (andF (notF (memF (varT n) (varT A)))
                (andF (allIn (varT n) fun k => iffF (memF (varT k) (varT A)) (memF (varT k) (varT B)))
                  (andF (allF fun z => iffF (memF (varT z) (varT S)) (andF (memF (varT z) (varT A)) (memF (varT z) (varT n))))
                    (eqF (varT 2) (pairT (varT n) (varT S)))))))))
  obtain ⟨q, hq, hqv⟩ := mk_fun_of_graph hM ω₁ (prod hM om (finsetSet hM om)) encFm ![g] enc
    (fun i p => by
      simp only [encFm, enc, exIn, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_exF, realize_andF, realize_allF, realize_iffF, realize_memF, realize_orF,
        realize_eqF, realize_app, realize_notF, realize_impF, realize_omT, realize_pairT,
        realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (1:ℕ) < 8 by omega),
        realize_varT_lt (show (2:ℕ) < 8 by omega), realize_varT_lt (show (3:ℕ) < 8 by omega),
        realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega),
        realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (3:ℕ) < 9 by omega),
        realize_varT_lt (show (4:ℕ) < 9 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
        realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_eq, Matrix.cons_val_zero]
      constructor
      · rintro ⟨si, A, B, n, hn, S, hsi, hA, hB, hnB, hnA, hag, hS, hp⟩
        have hsie : si = succ hM i := ax_ext hM si _ fun z => (hsi z).trans (mem_succ_iff hM i z).symm
        have hSe : S = binInter hM A n := ax_ext hM S _ fun z => (hS z).trans (mem_binInter_iff hM A n z).symm
        exact ⟨A, B, n, S, hA, hsie ▸ hB, hn, hnB, hnA, hag, hSe, hp⟩
      · rintro ⟨A, B, n, S, hA, hB, hn, hnB, hnA, hag, hS, hp⟩
        exact ⟨succ hM i, A, B, n, hn, S, fun z => mem_succ_iff hM i z, hA, hB, hnB, hnA, hag,
          fun z => by rw [hS, mem_binInter_iff], hp⟩)
    (fun i hi => by
      have hsi := ω₁_isLimit hM hω₁ hi
      obtain ⟨n, hn, hnB, hnA, hag⟩ := hmono i (succ hM i) hi hsi ((mem_succ_iff hM i i).mpr (Or.inr rfl))
      let A := val g i; let B := val g (succ hM i); let S := binInter hM A n
      refine ⟨pair n S, ⟨A, B, n, S, app_val_of_funcOn hg hi, app_val_of_funcOn hg hsi,
        hn, hnB, hnA, hag, rfl, rfl⟩, ?_⟩
      rintro p ⟨A', B', n', S', hA', hB', hn', hnB', hnA', hag', hS', rfl⟩
      have hAe : A' = A := (val_eq_of_app hg hi hA').symm
      have hBe : B' = B := (val_eq_of_app hg hsi hB').symm
      subst hAe; subst hBe
      have hne : n' = n := ltLex_unique hM hn' hnB' hnA' hag' hn hnB hnA hag
      subst hne; subst hS'; rfl)
    (fun _ p _ ⟨_, _, n, S, _, _, hn, _, _, _, hS, hp⟩ =>
      hp ▸ (pair_mem_prod_iff hM om (finsetSet hM om) n S).mpr
        ⟨hn, sub_om_fin_mem_finset hM hn (hS ▸ fun z hz => ((mem_binInter_iff hM _ n z).mp hz).2)⟩)
  have hqf := ((mem_funSpace_iff hM _ _ q).mp hq).2
  have hq_inj : InjOn_M q ω₁ (prod hM om (finsetSet hM om)) :=
    ⟨hqf, fun i hi j hj p _ hip hjp => by
      obtain ⟨Ai, Bi, ni, Si, hAi, hBi, hni, hniB, hniA, hagi, hSi, hpi⟩ := hqv i hi
      obtain ⟨Aj, Bj, nj, Sj, hAj, hBj, hnj, hnjB, hnjA, hagj, hSj, hpj⟩ := hqv j hj
      have hpe := hpi.symm.trans (((val_eq_of_app hqf hi hip).trans (val_eq_of_app hqf hj hjp).symm).trans hpj)
      obtain ⟨rfl, hSe⟩ := (ax_pair_inj hM ni Si nj Sj).mp hpe
      have hAie : Ai = val g i := (val_eq_of_app hg hi hAi).symm
      have hBie : Bi = val g (succ hM i) := (val_eq_of_app hg (ω₁_isLimit hM hω₁ hi) hBi).symm
      have hAje : Aj = val g j := (val_eq_of_app hg hj hAj).symm
      have hBje : Bj = val g (succ hM j) := (val_eq_of_app hg (ω₁_isLimit hM hω₁ hj) hBj).symm
      subst hAie; subst hBie; subst hAje; subst hBje
      have hcontra : ∀ a b : M, Mem a ω₁ → Mem b ω₁ → Mem a b →
          Mem ni (val g (succ hM a)) → ¬ Mem ni (val g a) →
          (∀ k : M, Mem k ni → (Mem k (val g a) ↔ Mem k (val g (succ hM a)))) →
          ¬ Mem ni (val g b) →
          (binInter hM (val g a) ni = binInter hM (val g b) ni) → False := by
        intro a b ha hb hab hnaB hnaA haga hnbA hpre
        have hsa : Mem (succ hM a) ω₁ := ω₁_isLimit hM hω₁ ha
        have hsa_le_b : succ hM a = b ∨ Mem (succ hM a) b :=
          (ord_sub_iff hM (ord_mem_isOrd hM hω₁.1 hsa) (ord_mem_isOrd hM hω₁.1 hb)).mp fun z hz => by
            rcases (mem_succ_iff hM a z).mp hz with h | rfl
            · exact ord_trans (ord_mem_isOrd hM hω₁.1 hb) hab z h
            · exact hab
        rcases hsa_le_b with rfl | hlt
        · exact hnbA hnaB
        · obtain ⟨m, hm, hmB, hmnA, hagm⟩ := hmono (succ hM a) b hsa hb hlt
          rcases ord_trichotomy (om_isOrd hM) hm hni with rfl | hmlt | hmgt
          · exact hmnA hnaB
          · have hm_eq_a : Mem m (val g a) ↔ Mem m (val g b) := by
              have h1 : Mem m (binInter hM (val g a) ni) ↔ Mem m (binInter hM (val g b) ni) := by rw [hpre]
              rw [mem_binInter_iff, mem_binInter_iff] at h1
              exact ⟨fun h => (h1.mp ⟨h, hmlt⟩).1, fun h => (h1.mpr ⟨h, hmlt⟩).1⟩
            exact hmnA ((haga m hmlt).mp (hm_eq_a.mpr hmB))
          · exact hnbA ((hagm ni hmgt).mp hnaB)
      rcases ord_trichotomy hω₁.1 hi hj with rfl | hij | hji
      · rfl
      · exact (hcontra i j hi hj hij hniB hniA hagi hnjA (hSi.symm.trans (hSe.trans hSj))).elim
      · exact (hcontra j i hj hi hji hnjB hnjA hagj hniA (hSj.symm.trans (hSe.symm.trans hSi))).elim⟩
  exact hω₁.2.1 (countable_of_inj hM ⟨q, hq_inj⟩
    (countable_prod hM (countable_om hM) (countable_finset_of_countable hM (countable_om hM))))

/-- Core non-CH proof: given e : ω₂ ↪ P(ω), ω₁ itself is not homogeneous for the lex colouring. -/
theorem nonCH_negative1170 (hM : M ⊨ ZFC) {ω₁ ω₂ e : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (he : InjOn_M e ω₂ (pow om)) :
    ∃ δ : M, Mem δ ω₂ ∧ ∃ R : M, ¬ Homog true R δ ω₂ ∧ ¬ Homog false R δ ω₂ := by
  let RFm : Fm := andF (memF (varT 1) (varT 2))
    (exF fun A => exF fun B =>
      andF (app (varT 0) (varT 1) (varT A))
        (andF (app (varT 0) (varT 2) (varT B))
          (exIn omT fun n =>
            andF (memF (varT n) (varT B))
              (andF (notF (memF (varT n) (varT A)))
                (allIn (varT n) fun k => iffF (memF (varT k) (varT A)) (memF (varT k) (varT B)))))))
  obtain ⟨R, hR⟩ := sep_prod_exists hM ω₂ ω₂ RFm ![e]
    (fun x y => Mem x y ∧ ∃ A B : M, App e x A ∧ App e y B ∧ ltLex A B)
    (fun x y => by
      simp only [RFm, ltLex, exIn, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_andF, realize_memF, realize_exF, realize_app, realize_omT,
        realize_notF, realize_allF, realize_impF, realize_iffF,
        realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
        realize_varT_lt (show (1:ℕ) < 5 by omega), realize_varT_lt (show (2:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq, Matrix.cons_val_zero]
      exact Iff.rfl)
  have hR_iff : ∀ x y : M, Mem x ω₂ → Mem y ω₂ →
      (Mem (pair x y) R ↔ Mem x y ∧ ltLex (val e x) (val e y)) := fun x y hx hy => by
    rw [hR]; constructor
    · rintro ⟨a, b, _, _, heq, hlt, A, B, hA, hB, hl⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM x y a b).mp heq
      rw [val_eq_of_app he.1 hx hA, val_eq_of_app he.1 hy hB]; exact ⟨hlt, hl⟩
    · rintro ⟨hlt, hl⟩
      exact ⟨x, y, hx, hy, rfl, hlt, val e x, val e y, app_val_of_funcOn he.1 hx, app_val_of_funcOn he.1 hy, hl⟩
  refine ⟨ω₁, ω₁_lt_ω₂ hM hω₁ hω₂, R, ?_, ?_⟩
  · rintro ⟨f, hf, hh⟩
    obtain ⟨g, hg, hgv⟩ := comp_exists hM hf he.1
    have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
    refine no_strictMono_ω₁_pow_om hM hω₁ hgf fun i j hi hj hij => ?_
    have h1 := hh j hj i hij (val f i) (val_mem_cod hf hi) (val f j) (val_mem_cod hf hj)
      (app_val_of_funcOn hf hi) (app_val_of_funcOn hf hj)
    rw [hgv i hi, hgv j hj]
    exact ((hR_iff _ _ (val_mem_cod hf hi) (val_mem_cod hf hj)).mp h1.2).2
  · rintro ⟨f, hf, hh⟩
    -- Complement map: i ↦ om \ val e (val f i) is strictly ltLex-increasing!
    obtain ⟨g0, hg0, hg0v⟩ := comp_exists hM hf he.1
    have hg0f := ((mem_funSpace_iff hM _ _ g0).mp hg0).2
    let compFm : Fm := exF fun A => andF (app (varT 0) (varT 1) (varT A))
      (allF fun k => iffF (memF (varT k) (varT 2)) (andF (memF (varT k) omT) (notF (memF (varT k) (varT A)))))
    obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM ω₁ (pow om) compFm ![g0]
      (fun i B => ∃ A : M, App g0 i A ∧ B = sdiff hM om A)
      (fun i B => by
        simp [compFm, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega,
          show (2:ℕ) < 4 by omega, show (3:ℕ) < 4 by omega,
          show (2:ℕ) < 5 by omega, show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega), snoc_eq]
        exact exists_congr fun A => and_congr_right fun _ =>
          ⟨fun h => ax_ext hM B (sdiff hM om A) fun k => (h k).trans (mem_sdiff_iff hM om A k).symm,
           fun h k => by rw [h, mem_sdiff_iff]⟩)
      (fun i hi => ⟨sdiff hM om (val g0 i), ⟨val g0 i, app_val_of_funcOn hg0f hi, rfl⟩,
        fun B ⟨A, hA, hB⟩ => hB ▸ congrArg (sdiff hM om) (val_eq_of_app hg0f hi hA).symm⟩)
      (fun _ B _ ⟨_, _, hB⟩ => (ax_pow hM om B).mpr fun k hk => ((mem_sdiff_iff hM om _ k).mp (hB ▸ hk)).1)
    have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
    have hgv_eq : ∀ i : M, Mem i ω₁ → val g i = sdiff hM om (val e (val f i)) := fun i hi => by
      obtain ⟨A, hA, hB⟩ := hgv i hi
      rw [hB, ← val_eq_of_app hg0f hi hA, hg0v i hi]
    refine no_strictMono_ω₁_pow_om hM hω₁ hgf fun i j hi hj hij => ?_
    have h1 := hh j hj i hij (val f i) (val_mem_cod hf hi) (val f j) (val_mem_cod hf hj)
      (app_val_of_funcOn hf hi) (app_val_of_funcOn hf hj)
    have hnot : ¬ ltLex (val e (val f i)) (val e (val f j)) := fun hl =>
      h1.2 ((hR_iff _ _ (val_mem_cod hf hi) (val_mem_cod hf hj)).mpr ⟨h1.1, hl⟩)
    have hne : val e (val f i) ≠ val e (val f j) := fun h => by
      have hfij : val f i = val f j :=
        he.2 (val f i) (val_mem_cod hf hi) (val f j) (val_mem_cod hf hj)
          (val e (val f i)) (val_mem_cod he.1 (val_mem_cod hf hi))
          (app_val_of_funcOn he.1 (val_mem_cod hf hi))
          (h ▸ app_val_of_funcOn he.1 (val_mem_cod hf hj))
      exact not_mem_self hM (val f i) (hfij ▸ h1.1)
    have hgt : ltLex (val e (val f j)) (val e (val f i)) :=
      (ltLex_total hM ((ax_pow hM om _).mp (val_mem_cod he.1 (val_mem_cod hf hi)))
        ((ax_pow hM om _).mp (val_mem_cod he.1 (val_mem_cod hf hj))) hne).resolve_left hnot
    obtain ⟨n, hn, hnA, hnB, hag⟩ := hgt
    rw [hgv_eq i hi, hgv_eq j hj]
    exact ⟨n, hn, (mem_sdiff_iff hM om _ n).mpr ⟨hn, hnB⟩,
      fun h => ((mem_sdiff_iff hM om _ n).mp h).2 hnA,
      fun k hk => by
        rw [mem_sdiff_iff, mem_sdiff_iff]
        exact and_congr_right fun _ => not_congr (hag k hk).symm⟩

end Order1170

end Erdos1170V2
