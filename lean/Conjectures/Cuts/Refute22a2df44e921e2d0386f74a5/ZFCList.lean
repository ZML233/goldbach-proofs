import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCHartogs

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Finite words, finite subsets, cardinality, parity, and countability of words
and finite subsets inside an arbitrary model M of ZFC.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Lists
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

lemma realize_subProd_var (hM : M ⊨ ZFC) {k fi di ci : ℕ}
    (hf : fi < k) (hd : di < k) (hc : ci < k) (xs : Fin k → M) :
    ((allIn (varT fi) fun z => exIn (varT di) fun i => exIn (varT ci) fun a =>
        eqF (varT z) (pairT (varT i) (varT a))) k).Realize Empty.elim xs ↔
      Sub (xs ⟨fi, hf⟩) (prod hM (xs ⟨di, hd⟩) (xs ⟨ci, hc⟩)) := by
  unfold allIn exIn Sub
  simp only [realize_allF, realize_impF, realize_memF, realize_exF, realize_andF,
    realize_eqF, realize_pairT,
    realize_varT_lt hf, realize_varT_lt hd, realize_varT_lt hc,
    realize_varT_lt (show fi < k + 1 by omega), realize_varT_lt (show di < k + 1 by omega),
    realize_varT_lt (show di < k + 2 by omega), realize_varT_lt (show k < k + 1 by omega),
    realize_varT_lt (show ci < k + 1 by omega), realize_varT_lt (show ci < k + 2 by omega),
    realize_varT_lt (show ci < k + 3 by omega), realize_varT_lt (show k < k + 2 by omega),
    realize_varT_lt (show k + 1 < k + 2 by omega),
    realize_varT_lt (show k < k + 3 by omega), realize_varT_lt (show k + 1 < k + 3 by omega),
    realize_varT_lt (show k + 2 < k + 3 by omega),
    snoc_lt _ _ (show fi < k + 1 by omega) hf,
    snoc_lt _ _ (show di < k + 1 by omega) hd,
    snoc_lt _ _ (show di < k + 2 by omega) (show di < k + 1 by omega),
    snoc_lt _ _ (show ci < k + 1 by omega) hc,
    snoc_lt _ _ (show ci < k + 2 by omega) (show ci < k + 1 by omega),
    snoc_lt _ _ (show ci < k + 3 by omega) (show ci < k + 2 by omega),
    snoc_lt _ _ (show k < k + 2 by omega) (show k < k + 1 by omega),
    snoc_lt _ _ (show k < k + 3 by omega) (show k < k + 2 by omega),
    snoc_lt _ _ (show k + 1 < k + 3 by omega) (show k + 1 < k + 2 by omega),
    snoc_eq, mem_prod_iff hM]
  exact forall_congr' fun z => imp_congr_right fun _ =>
    ⟨fun ⟨i, hi, a, ha, he⟩ => ⟨i, a, hi, ha, he⟩,
     fun ⟨i, a, hi, ha, he⟩ => ⟨i, hi, a, ha, he⟩⟩

/-! ### Finite words: represented as pair n f with n in om and f in funSpace n A -/

def IsWord (hM : M ⊨ ZFC) (A w n f : M) : Prop :=
  Mem n om ∧ Mem f (funSpace hM n A) ∧ w = pair n f

lemma word_eq_pair {hM : M ⊨ ZFC} {A w n f : M} (hw : IsWord hM A w n f) : w = pair n f := hw.2.2

lemma word_ext (hM : M ⊨ ZFC) {A w₁ n₁ f₁ w₂ n₂ f₂ : M}
    (h1 : IsWord hM A w₁ n₁ f₁) (h2 : IsWord hM A w₂ n₂ f₂)
    (hn : n₁ = n₂) (hv : ∀ i : M, Mem i n₁ → val f₁ i = val f₂ i) : w₁ = w₂ := by
  subst hn
  rw [h1.2.2, h2.2.2, fun_ext_graph hM h1.2.1 h2.2.1 hv]

lemma isWord_unique (hM : M ⊨ ZFC) {A w n₁ f₁ n₂ f₂ : M}
    (h1 : IsWord hM A w n₁ f₁) (h2 : IsWord hM A w n₂ f₂) : n₁ = n₂ ∧ f₁ = f₂ :=
  (ax_pair_inj hM n₁ f₁ n₂ f₂).mp (h1.2.2.symm.trans h2.2.2)

lemma isWord_emp (hM : M ⊨ ZFC) (A : M) : IsWord hM A (pair emp emp) emp emp :=
  ⟨om_zero hM, (mem_funSpace_iff hM emp A emp).mpr
    ⟨emp_sub hM _, fun i hi => (ax_emptyset hM i hi).elim⟩, rfl⟩

/-- Clean wordsSet_exists with exact parameter ordering (A at varT 0, n at varT 1, f at varT 2). -/
lemma wordsSet_exists (hM : M ⊨ ZFC) (A : M) :
    ∃ W : M, ∀ w : M, Mem w W ↔ ∃ n f : M, IsWord hM A w n f := by
  let isFunFm : Fm :=
    andF
      (allIn (varT 2) fun z => exIn (varT 1) fun i => exIn (varT 0) fun a =>
        eqF (varT z) (pairT (varT i) (varT a)))
      (functionOn (varT 2) (varT 1) (varT 0))
  obtain ⟨W, hW⟩ := sep_prod_exists hM om (pow (prod hM om A)) isFunFm ![A]
    (fun n f => Mem f (funSpace hM n A))
    (fun n f => by
      unfold isFunFm
      rw [realize_andF,
        realize_subProd_var hM (show (2:ℕ) < 3 by omega) (show (1:ℕ) < 3 by omega) (show (0:ℕ) < 3 by omega),
        realize_functionOn_var (show (2:ℕ) < 3 by omega) (show (1:ℕ) < 3 by omega) (show (0:ℕ) < 3 by omega)]
      simp only [snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_eq, Matrix.cons_val_zero, mem_funSpace_iff hM]
      exact Iff.rfl)
  refine ⟨W, fun w => ?_⟩
  rw [hW]
  constructor
  · rintro ⟨n, f, hn, _, rfl, hf⟩; exact ⟨n, f, hn, hf, rfl⟩
  · rintro ⟨n, f, hn, hf, rfl⟩
    refine ⟨n, f, hn, (ax_pow hM _ f).mpr fun z hz => ?_, rfl, hf⟩
    obtain ⟨i, a, hi, ha, rfl⟩ := (mem_prod_iff hM n A z).mp (((mem_funSpace_iff hM n A f).mp hf).1 z hz)
    exact (pair_mem_prod_iff hM om A i a).mpr ⟨ord_trans (om_isOrd hM) hn i hi, ha⟩

noncomputable def wordsSet (hM : M ⊨ ZFC) (A : M) : M := (wordsSet_exists hM A).choose
lemma mem_wordsSet_iff (hM : M ⊨ ZFC) (A w : M) :
    Mem w (wordsSet hM A) ↔ ∃ n f : M, IsWord hM A w n f :=
  (wordsSet_exists hM A).choose_spec w

noncomputable def wlen (hM : M ⊨ ZFC) {A : M} (w : M) : M :=
  letI := Classical.propDecidable
  if h : ∃ n f : M, IsWord hM A w n f then h.choose else emp

noncomputable def wfn (hM : M ⊨ ZFC) {A : M} (w : M) : M :=
  letI := Classical.propDecidable
  if h : ∃ n f : M, IsWord hM A w n f then h.choose_spec.choose else emp

lemma wlen_spec (hM : M ⊨ ZFC) {A w n f : M} (hw : IsWord hM A w n f) : wlen hM (A := A) w = n := by
  letI := Classical.propDecidable
  have h : ∃ n' f' : M, IsWord hM A w n' f' := ⟨n, f, hw⟩
  unfold wlen; rw [dif_pos h]
  exact (isWord_unique hM h.choose_spec.choose_spec hw).1

lemma wfn_spec (hM : M ⊨ ZFC) {A w n f : M} (hw : IsWord hM A w n f) : wfn hM (A := A) w = f := by
  letI := Classical.propDecidable
  have h : ∃ n' f' : M, IsWord hM A w n' f' := ⟨n, f, hw⟩
  unfold wfn; rw [dif_pos h]
  exact (isWord_unique hM h.choose_spec.choose_spec hw).2

lemma isWord_of_mem (hM : M ⊨ ZFC) {A w : M} (hw : Mem w (wordsSet hM A)) :
    IsWord hM A w (wlen hM (A := A) w) (wfn hM (A := A) w) := by
  obtain ⟨n, f, h⟩ := (mem_wordsSet_iff hM A w).mp hw
  rwa [wlen_spec hM h, wfn_spec hM h]

lemma word_eq_of_mem (hM : M ⊨ ZFC) {A w₁ w₂ : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A))
    (hlen : wlen hM (A := A) w₁ = wlen hM (A := A) w₂)
    (hv : ∀ i : M, Mem i (wlen hM (A := A) w₁) →
      val (wfn hM (A := A) w₁) i = val (wfn hM (A := A) w₂) i) : w₁ = w₂ :=
  word_ext hM (isWord_of_mem hM h1) (isWord_of_mem hM h2) hlen hv

def wmem (hM : M ⊨ ZFC) {A : M} (a w : M) : Prop :=
  ∃ i : M, Mem i (wlen hM (A := A) w) ∧ val (wfn hM (A := A) w) i = a

/-! ### Word operations: nil, snoc, append, take, drop, glue -/

def empWord : M := pair emp emp

lemma empWord_mem (hM : M ⊨ ZFC) (A : M) : Mem (empWord : M) (wordsSet hM A) :=
  (mem_wordsSet_iff hM A _).mpr ⟨emp, emp, isWord_emp hM A⟩

lemma wlen_emp (hM : M ⊨ ZFC) (A : M) : wlen hM (A := A) empWord = emp :=
  wlen_spec hM (isWord_emp hM A)

lemma wmem_emp (hM : M ⊨ ZFC) (A a : M) : ¬ wmem hM (A := A) a empWord := by
  rintro ⟨i, hi, _⟩; rw [wlen_emp hM A] at hi; exact ax_emptyset hM i hi

noncomputable def snocWord (hM : M ⊨ ZFC) {A : M} (w a : M) : M :=
  let n := wlen hM (A := A) w
  let f := wfn hM (A := A) w
  pair (succ hM n) (binUnion hM f (sing hM (pair n a)))

lemma snocWord_isWord (hM : M ⊨ ZFC) {A w a : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A) :
    IsWord hM A (snocWord hM (A := A) w a) (succ hM (wlen hM (A := A) w))
      (binUnion hM (wfn hM (A := A) w) (sing hM (pair (wlen hM (A := A) w) a))) := by
  obtain ⟨hn, hf, _⟩ := isWord_of_mem hM hw
  obtain ⟨hfs, hff⟩ := (mem_funSpace_iff hM _ A _).mp hf
  refine ⟨om_succ_mem hM hn, (mem_funSpace_iff hM _ A _).mpr ⟨?_, ?_⟩, rfl⟩
  · intro z hz
    rcases (mem_binUnion_iff hM _ _ z).mp hz with h1 | h2
    · obtain ⟨i, b, hi, hb, rfl⟩ := (mem_prod_iff hM _ A z).mp (hfs z h1)
      exact (pair_mem_prod_iff hM _ A i b).mpr ⟨(mem_succ_iff hM _ i).mpr (Or.inl hi), hb⟩
    · rw [mem_sing_iff] at h2; subst h2
      exact (pair_mem_prod_iff hM _ A _ a).mpr ⟨(mem_succ_iff hM _ _).mpr (Or.inr rfl), ha⟩
  · intro i hi
    rcases (mem_succ_iff hM _ i).mp hi with hlt | rfl
    · obtain ⟨b, hb, hbi, hbu⟩ := hff i hlt
      refine ⟨b, hb, (mem_binUnion_iff hM _ _ _).mpr (Or.inl hbi), fun y hy => ?_⟩
      rcases (mem_binUnion_iff hM _ _ _).mp hy with h1 | h2
      · exact hbu y h1
      · rw [mem_sing_iff] at h2
        exact (not_mem_self hM _ (((ax_pair_inj hM _ _ _ _).mp h2).1 ▸ hlt)).elim
    · refine ⟨a, ha, (mem_binUnion_iff hM _ _ _).mpr (Or.inr ((mem_sing_iff hM _ _).mpr rfl)), fun y hy => ?_⟩
      rcases (mem_binUnion_iff hM _ _ _).mp hy with h1 | h2
      · obtain ⟨j, _, hj, _, he⟩ := (mem_prod_iff hM _ A _).mp (hfs _ h1)
        exact (not_mem_self hM _ (((ax_pair_inj hM _ _ _ _).mp he).1 ▸ hj)).elim
      · rw [mem_sing_iff] at h2
        exact ((ax_pair_inj hM _ _ _ _).mp h2).2

lemma snocWord_mem (hM : M ⊨ ZFC) {A w a : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A) :
    Mem (snocWord hM (A := A) w a) (wordsSet hM A) :=
  (mem_wordsSet_iff hM A _).mpr ⟨_, _, snocWord_isWord hM hw ha⟩

lemma wlen_snoc (hM : M ⊨ ZFC) {A w a : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A) :
    wlen hM (A := A) (snocWord hM (A := A) w a) = succ hM (wlen hM (A := A) w) :=
  wlen_spec hM (snocWord_isWord hM hw ha)

lemma wfn_snoc_lt (hM : M ⊨ ZFC) {A w a i : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A)
    (hi : Mem i (wlen hM (A := A) w)) :
    val (wfn hM (A := A) (snocWord hM (A := A) w a)) i = val (wfn hM (A := A) w) i := by
  have hsw := snocWord_isWord hM hw ha
  have hff := ((mem_funSpace_iff hM _ A _).mp (isWord_of_mem hM hw).2.1).2
  have hsf := ((mem_funSpace_iff hM _ A _).mp hsw.2.1).2
  rw [wfn_spec hM hsw]
  exact val_eq_of_app hsf ((mem_succ_iff hM _ i).mpr (Or.inl hi))
    ((mem_binUnion_iff hM _ _ _).mpr (Or.inl (app_val_of_funcOn hff hi)))

lemma wfn_snoc_last (hM : M ⊨ ZFC) {A w a : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A) :
    val (wfn hM (A := A) (snocWord hM (A := A) w a)) (wlen hM (A := A) w) = a := by
  have hsw := snocWord_isWord hM hw ha
  have hsf := ((mem_funSpace_iff hM _ A _).mp hsw.2.1).2
  rw [wfn_spec hM hsw]
  exact val_eq_of_app hsf ((mem_succ_iff hM _ _).mpr (Or.inr rfl))
    ((mem_binUnion_iff hM _ _ _).mpr (Or.inr ((mem_sing_iff hM _ _).mpr rfl)))

lemma appendWord_exists (hM : M ⊨ ZFC) {A w₁ w₂ : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A)) :
    ∃ w : M, Mem w (wordsSet hM A) ∧
      wlen hM (A := A) w = omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂) ∧
      (∀ i : M, Mem i (wlen hM (A := A) w₁) →
        val (wfn hM (A := A) w) i = val (wfn hM (A := A) w₁) i) ∧
      (∀ j : M, Mem j (wlen hM (A := A) w₂) →
        val (wfn hM (A := A) w) (omAdd hM (wlen hM (A := A) w₁) j) = val (wfn hM (A := A) w₂) j) := by
  let n₁ := wlen hM (A := A) w₁; let f₁ := wfn hM (A := A) w₁
  let n₂ := wlen hM (A := A) w₂; let f₂ := wfn hM (A := A) w₂
  obtain ⟨hn1, hf1, _⟩ := isWord_of_mem hM h1
  obtain ⟨hn2, hf2, _⟩ := isWord_of_mem hM h2
  have hf1_f := ((mem_funSpace_iff hM n₁ A f₁).mp hf1).2
  have hf2_f := ((mem_funSpace_iff hM n₂ A f₂).mp hf2).2
  let n := omAdd hM n₁ n₂
  have hn : Mem n om := omAdd_mem hM hn1 hn2
  obtain ⟨add1, hadd1, hadd1_v⟩ := omAdd_fun_param hM n₁ hn1
  have hadd1_f := ((mem_funSpace_iff hM om om add1).mp hadd1).2
  let φ : Fm :=
    orF (andF (memF (varT 4) (varT 0)) (app (varT 1) (varT 4) (varT 5)))
        (andF (notF (memF (varT 4) (varT 0)))
          (exIn omT fun j => andF (app (varT 3) (varT j) (varT 4)) (app (varT 2) (varT j) (varT 5))))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM n A φ ![n₁, f₁, f₂, add1]
    (fun i y => (Mem i n₁ ∧ App f₁ i y) ∨
      (¬ Mem i n₁ ∧ ∃ j : M, Mem j om ∧ App add1 j i ∧ App f₂ j y))
    (fun i y => by
      simp only [φ, exIn, realize_orF, realize_andF, realize_notF, realize_memF, realize_app,
        realize_exF, realize_omT,
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h2 : ![n₁, f₁, f₂, add1] (2 : Fin 4) = f₂ := rfl
      have h3 : ![n₁, f₁, f₂, add1] (3 : Fin 4) = add1 := rfl
      exact Iff.rfl)
    (fun i hi => by
      have hi_om := ord_trans (om_isOrd hM) hn i hi
      by_cases hlt : Mem i n₁
      · refine ⟨val f₁ i, Or.inl ⟨hlt, app_val_of_funcOn hf1_f hlt⟩, ?_⟩
        rintro y (⟨_, hy⟩ | ⟨hnl, _⟩)
        · exact (val_eq_of_app hf1_f hlt hy).symm
        · exact (hnl hlt).elim
      · have hle := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hn1)
          (ord_mem_isOrd hM (om_isOrd hM) hi_om) hlt
        let j := omSub hM i n₁
        have hj_om := omSub_mem hM hi_om hn1 hle
        have hadd_eq : omAdd hM n₁ j = i := omAdd_sub_cancel hM hi_om hn1 hle
        have hj_n2 : Mem j n₂ := by
          rcases ord_trichotomy (om_isOrd hM) hj_om hn2 with hje | h | h
          · rw [show j = n₂ from hje] at hadd_eq; rw [← hadd_eq] at hi; exact (not_mem_self hM n hi).elim
          · exact h
          · exact (not_mem_self hM n (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn) hi n
              (hadd_eq ▸ omAdd_mono_right hM hn1 hn2 hj_om h))).elim
        refine ⟨val f₂ j, Or.inr ⟨hlt, j, hj_om, (hadd1_v j hj_om ▸ hadd_eq) ▸ app_val_of_funcOn hadd1_f hj_om,
          app_val_of_funcOn hf2_f hj_n2⟩, ?_⟩
        rintro y (⟨h, _⟩ | ⟨_, j', hj'_om, hji', hy⟩)
        · exact (hlt h).elim
        · have hje : j' = j := omAdd_left_cancel hM hn1 hj'_om hj_om
            ((hadd1_v j' hj'_om).symm.trans ((val_eq_of_app hadd1_f hj'_om hji').trans hadd_eq.symm))
          exact (val_eq_of_app hf2_f hj_n2 (hje ▸ hy)).symm)
    (fun i y hi hc => by
      rcases hc with ⟨hlt, hy⟩ | ⟨_, j, hj_om, hji, hy⟩
      · exact val_eq_of_app hf1_f hlt hy ▸ val_mem_cod hf1_f hlt
      · have hadd_eq : omAdd hM n₁ j = i := (hadd1_v j hj_om).symm.trans (val_eq_of_app hadd1_f hj_om hji)
        have hj_n2 : Mem j n₂ := by
          rcases ord_trichotomy (om_isOrd hM) hj_om hn2 with hje | h | h
          · rw [show j = n₂ from hje] at hadd_eq; rw [← hadd_eq] at hi; exact (not_mem_self hM n hi).elim
          · exact h
          · exact (not_mem_self hM n (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn) hi n
              (hadd_eq ▸ omAdd_mono_right hM hn1 hn2 hj_om h))).elim
        exact val_eq_of_app hf2_f hj_n2 hy ▸ val_mem_cod hf2_f hj_n2)
  have hgf := ((mem_funSpace_iff hM n A g).mp hg).2
  have hw : IsWord hM A (pair n g) n g := ⟨hn, hg, rfl⟩
  refine ⟨pair n g, (mem_wordsSet_iff hM A _).mpr ⟨n, g, hw⟩, wlen_spec hM hw, ?_, ?_⟩
  · intro i hi
    rw [wfn_spec hM hw]
    have hin := omAdd_le_left hM hn1 hn2 i hi
    rcases hgv i hin with ⟨_, hy⟩ | ⟨hnl, _⟩
    · exact (val_eq_of_app hf1_f hi hy).symm
    · exact (hnl hi).elim
  · intro j hj
    rw [wfn_spec hM hw]
    have hj_om := ord_trans (om_isOrd hM) hn2 j hj
    have hmem := omAdd_mono_right hM hn1 hj_om hn2 hj
    rcases hgv (omAdd hM n₁ j) hmem with ⟨hlt, _⟩ | ⟨_, j', hj'_om, hji', hy⟩
    · exact (not_mem_self hM (omAdd hM n₁ j) (omAdd_le_left hM hn1 hj_om _ hlt)).elim
    · have hje : j' = j := omAdd_left_cancel hM hn1 hj'_om hj_om
        ((hadd1_v j' hj'_om).symm.trans (val_eq_of_app hadd1_f hj'_om hji'))
      exact (val_eq_of_app hf2_f hj (hje ▸ hy)).symm

noncomputable def appendWord (hM : M ⊨ ZFC) {A : M} (w₁ w₂ : M) : M :=
  letI := Classical.propDecidable
  if h : Mem w₁ (wordsSet hM A) ∧ Mem w₂ (wordsSet hM A) then
    (appendWord_exists hM h.1 h.2).choose
  else empWord

lemma appendWord_mem (hM : M ⊨ ZFC) {A w₁ w₂ : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A)) :
    Mem (appendWord hM (A := A) w₁ w₂) (wordsSet hM A) := by
  letI := Classical.propDecidable
  unfold appendWord; rw [dif_pos ⟨h1, h2⟩]
  exact (appendWord_exists hM h1 h2).choose_spec.1

lemma wlen_append (hM : M ⊨ ZFC) {A w₁ w₂ : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A)) :
    wlen hM (A := A) (appendWord hM (A := A) w₁ w₂) = omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂) := by
  letI := Classical.propDecidable
  unfold appendWord; rw [dif_pos ⟨h1, h2⟩]
  exact (appendWord_exists hM h1 h2).choose_spec.2.1

lemma wfn_append_left (hM : M ⊨ ZFC) {A w₁ w₂ i : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A))
    (hi : Mem i (wlen hM (A := A) w₁)) :
    val (wfn hM (A := A) (appendWord hM (A := A) w₁ w₂)) i = val (wfn hM (A := A) w₁) i := by
  letI := Classical.propDecidable
  unfold appendWord; rw [dif_pos ⟨h1, h2⟩]
  exact (appendWord_exists hM h1 h2).choose_spec.2.2.1 i hi

lemma wfn_append_right (hM : M ⊨ ZFC) {A w₁ w₂ j : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A))
    (hj : Mem j (wlen hM (A := A) w₂)) :
    val (wfn hM (A := A) (appendWord hM (A := A) w₁ w₂)) (omAdd hM (wlen hM (A := A) w₁) j) =
      val (wfn hM (A := A) w₂) j := by
  letI := Classical.propDecidable
  unfold appendWord; rw [dif_pos ⟨h1, h2⟩]
  exact (appendWord_exists hM h1 h2).choose_spec.2.2.2 j hj

lemma append_nil (hM : M ⊨ ZFC) {A w : M} (hw : Mem w (wordsSet hM A)) :
    appendWord hM (A := A) w empWord = w := by
  have hn := (isWord_of_mem hM hw).1
  refine word_eq_of_mem hM (appendWord_mem hM hw (empWord_mem hM A)) hw ?_ ?_
  · rw [wlen_append hM hw (empWord_mem hM A), wlen_emp hM A, omAdd_zero hM hn]
  · intro i hi
    rw [wlen_append hM hw (empWord_mem hM A), wlen_emp hM A, omAdd_zero hM hn] at hi
    exact wfn_append_left hM hw (empWord_mem hM A) hi

lemma append_assoc (hM : M ⊨ ZFC) {A w₁ w₂ w₃ : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A)) (h3 : Mem w₃ (wordsSet hM A)) :
    appendWord hM (A := A) (appendWord hM (A := A) w₁ w₂) w₃ =
      appendWord hM (A := A) w₁ (appendWord hM (A := A) w₂ w₃) := by
  have hn1 := (isWord_of_mem hM h1).1
  have hn2 := (isWord_of_mem hM h2).1
  have hn3 := (isWord_of_mem hM h3).1
  have h12 := appendWord_mem hM h1 h2
  have h23 := appendWord_mem hM h2 h3
  have hlen : wlen hM (A := A) (appendWord hM (A := A) (appendWord hM (A := A) w₁ w₂) w₃) =
      wlen hM (A := A) (appendWord hM (A := A) w₁ (appendWord hM (A := A) w₂ w₃)) := by
    rw [wlen_append hM h12 h3, wlen_append hM h1 h2, wlen_append hM h1 h23,
      wlen_append hM h2 h3, omAdd_assoc hM hn1 hn2 hn3]
  refine word_eq_of_mem hM (appendWord_mem hM h12 h3) (appendWord_mem hM h1 h23) hlen fun i hi => ?_
  rw [wlen_append hM h12 h3, wlen_append hM h1 h2] at hi
  have hi_om := ord_trans (om_isOrd hM) (omAdd_mem hM (omAdd_mem hM hn1 hn2) hn3) i hi
  by_cases hi1 : Mem i (wlen hM (A := A) w₁)
  · have hi12 := omAdd_le_left hM hn1 hn2 i hi1
    rw [wfn_append_left hM h12 h3 (wlen_append hM h1 h2 ▸ hi12),
      wfn_append_left hM h1 h2 hi1, wfn_append_left hM h1 h23 hi1]
  · have hle1 := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hn1)
      (ord_mem_isOrd hM (om_isOrd hM) hi_om) hi1
    let j := omSub hM i (wlen hM (A := A) w₁)
    have hj_om := omSub_mem hM hi_om hn1 hle1
    have hij : omAdd hM (wlen hM (A := A) w₁) j = i := omAdd_sub_cancel hM hi_om hn1 hle1
    by_cases hj2 : Mem j (wlen hM (A := A) w₂)
    · have hi12 := omAdd_mono_right hM hn1 hj_om hn2 hj2
      rw [hij] at hi12
      rw [wfn_append_left hM h12 h3 (wlen_append hM h1 h2 ▸ hi12), ← hij,
        wfn_append_right hM h1 h2 hj2,
        wfn_append_right hM h1 h23 (wlen_append hM h2 h3 ▸ omAdd_le_left hM hn2 hn3 j hj2),
        wfn_append_left hM h2 h3 hj2]
    · have hle2 := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hn2)
        (ord_mem_isOrd hM (om_isOrd hM) hj_om) hj2
      let k := omSub hM j (wlen hM (A := A) w₂)
      have hk_om := omSub_mem hM hj_om hn2 hle2
      have hjk : omAdd hM (wlen hM (A := A) w₂) k = j := omAdd_sub_cancel hM hj_om hn2 hle2
      have hk3 : Mem k (wlen hM (A := A) w₃) := by
        rcases ord_trichotomy (om_isOrd hM) hk_om hn3 with hke | h | h
        · have : omAdd hM (omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂)) k = i := by
            rw [omAdd_assoc hM hn1 hn2 hk_om, hjk, hij]
          have hsum' : omAdd hM (omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂)) (wlen hM (A := A) w₃) = i :=
            (show k = wlen hM (A := A) w₃ from hke) ▸ this
          rw [← hsum'] at hi
          exact (not_mem_self hM _ hi).elim
        · exact h
        · have : omAdd hM (omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂)) k = i := by
            rw [omAdd_assoc hM hn1 hn2 hk_om, hjk, hij]
          exact (not_mem_self hM _ (ord_trans (ord_mem_isOrd hM (om_isOrd hM) (omAdd_mem hM (omAdd_mem hM hn1 hn2) hn3))
            hi _ (this ▸ omAdd_mono_right hM (omAdd_mem hM hn1 hn2) hn3 hk_om h))).elim
      have heq_i : omAdd hM (omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂)) k = i := by
        rw [omAdd_assoc hM hn1 hn2 hk_om, hjk, hij]
      rw [← heq_i, ← wlen_append hM h1 h2, wfn_append_right hM h12 h3 hk3,
        wlen_append hM h1 h2, omAdd_assoc hM hn1 hn2 hk_om,
        wfn_append_right hM h1 h23 (wlen_append hM h2 h3 ▸ omAdd_mono_right hM hn2 hk_om hn3 hk3),
        wfn_append_right hM h2 h3 hk3]

lemma wmem_append_left (hM : M ⊨ ZFC) {A w₁ w₂ a : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A))
    (ha : wmem hM (A := A) a w₁) : wmem hM (A := A) a (appendWord hM (A := A) w₁ w₂) := by
  obtain ⟨i, hi, hia⟩ := ha
  refine ⟨i, wlen_append hM h1 h2 ▸ omAdd_le_left hM (isWord_of_mem hM h1).1 (isWord_of_mem hM h2).1 i hi, ?_⟩
  rw [wfn_append_left hM h1 h2 hi, hia]

lemma wmem_append_right (hM : M ⊨ ZFC) {A w₁ w₂ a : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A))
    (ha : wmem hM (A := A) a w₂) : wmem hM (A := A) a (appendWord hM (A := A) w₁ w₂) := by
  obtain ⟨j, hj, hja⟩ := ha
  have hj_om := ord_trans (om_isOrd hM) (isWord_of_mem hM h2).1 j hj
  refine ⟨omAdd hM (wlen hM (A := A) w₁) j,
    wlen_append hM h1 h2 ▸ omAdd_mono_right hM (isWord_of_mem hM h1).1 hj_om (isWord_of_mem hM h2).1 hj, ?_⟩
  rw [wfn_append_right hM h1 h2 hj, hja]

lemma wmem_snoc_self (hM : M ⊨ ZFC) {A w a : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A) :
    wmem hM (A := A) a (snocWord hM (A := A) w a) :=
  ⟨wlen hM (A := A) w, wlen_snoc hM hw ha ▸ (mem_succ_iff hM _ _).mpr (Or.inr rfl),
   wfn_snoc_last hM hw ha⟩

lemma wmem_snoc_left (hM : M ⊨ ZFC) {A w a b : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A)
    (hb : wmem hM (A := A) b w) : wmem hM (A := A) b (snocWord hM (A := A) w a) := by
  obtain ⟨i, hi, hib⟩ := hb
  refine ⟨i, wlen_snoc hM hw ha ▸ (mem_succ_iff hM _ i).mpr (Or.inl hi), ?_⟩
  rw [wfn_snoc_lt hM hw ha hi, hib]

lemma wmem_snoc_iff (hM : M ⊨ ZFC) {A w a b : M} (hw : Mem w (wordsSet hM A)) (ha : Mem a A) :
    wmem hM (A := A) b (snocWord hM (A := A) w a) ↔ wmem hM (A := A) b w ∨ b = a := by
  constructor
  · rintro ⟨i, hi, hib⟩
    rw [wlen_snoc hM hw ha] at hi
    rcases (mem_succ_iff hM _ i).mp hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, (wfn_snoc_lt hM hw ha hlt).symm.trans hib⟩
    · exact Or.inr ((wfn_snoc_last hM hw ha).symm.trans hib).symm
  · rintro (h | rfl)
    · exact wmem_snoc_left hM hw ha h
    · exact wmem_snoc_self hM hw ha

noncomputable def takeWord (hM : M ⊨ ZFC) {A : M} (w k : M) : M :=
  pair k (binInter hM (wfn hM (A := A) w) (prod hM k A))

lemma takeWord_isWord (hM : M ⊨ ZFC) {A w k : M} (hw : Mem w (wordsSet hM A))
    (hk : Mem k om) (hkl : Sub k (wlen hM (A := A) w)) :
    IsWord hM A (takeWord hM (A := A) w k) k (binInter hM (wfn hM (A := A) w) (prod hM k A)) := by
  have hwf := ((mem_funSpace_iff hM _ A _).mp (isWord_of_mem hM hw).2.1).2
  refine ⟨hk, (mem_funSpace_iff hM k A _).mpr
    ⟨fun z hz => ((mem_binInter_iff hM _ _ z).mp hz).2, fun i hi => ?_⟩, rfl⟩
  have h := hwf i (hkl i hi)
  obtain ⟨b, hb, hbi, hbu⟩ := h
  exact ⟨b, hb, (mem_binInter_iff hM _ _ _).mpr ⟨hbi, (pair_mem_prod_iff hM k A i b).mpr ⟨hi, hb⟩⟩,
    fun y hy => hbu y ((mem_binInter_iff hM _ _ _).mp hy).1⟩

lemma takeWord_mem (hM : M ⊨ ZFC) {A w k : M} (hw : Mem w (wordsSet hM A))
    (hk : Mem k om) (hkl : Sub k (wlen hM (A := A) w)) :
    Mem (takeWord hM (A := A) w k) (wordsSet hM A) :=
  (mem_wordsSet_iff hM A _).mpr ⟨_, _, takeWord_isWord hM hw hk hkl⟩

lemma wlen_take (hM : M ⊨ ZFC) {A w k : M} (hw : Mem w (wordsSet hM A))
    (hk : Mem k om) (hkl : Sub k (wlen hM (A := A) w)) :
    wlen hM (A := A) (takeWord hM (A := A) w k) = k :=
  wlen_spec hM (takeWord_isWord hM hw hk hkl)

lemma wfn_take (hM : M ⊨ ZFC) {A w k i : M} (hw : Mem w (wordsSet hM A))
    (hk : Mem k om) (hkl : Sub k (wlen hM (A := A) w)) (hi : Mem i k) :
    val (wfn hM (A := A) (takeWord hM (A := A) w k)) i = val (wfn hM (A := A) w) i := by
  have htw := takeWord_isWord hM hw hk hkl
  have hwf := ((mem_funSpace_iff hM _ A _).mp (isWord_of_mem hM hw).2.1).2
  have htf := ((mem_funSpace_iff hM k A _).mp htw.2.1).2
  rw [wfn_spec hM htw]
  exact val_eq_of_app htf hi ((mem_binInter_iff hM _ _ _).mpr
    ⟨app_val_of_funcOn hwf (hkl i hi), (pair_mem_prod_iff hM k A i _).mpr ⟨hi, val_mem_cod hwf (hkl i hi)⟩⟩)

lemma dropWord_exists (hM : M ⊨ ZFC) {A w k : M} (hw : Mem w (wordsSet hM A))
    (hk : Mem k om) (hkl : Sub k (wlen hM (A := A) w)) :
    ∃ d : M, Mem d (wordsSet hM A) ∧
      wlen hM (A := A) d = omSub hM (wlen hM (A := A) w) k ∧
      ∀ j : M, Mem j (omSub hM (wlen hM (A := A) w) k) →
        val (wfn hM (A := A) d) j = val (wfn hM (A := A) w) (omAdd hM k j) := by
  have hn := (isWord_of_mem hM hw).1
  have hwf := ((mem_funSpace_iff hM _ A _).mp (isWord_of_mem hM hw).2.1).2
  have hle : k = wlen hM (A := A) w ∨ Mem k (wlen hM (A := A) w) :=
    (ord_sub_iff hM (ord_mem_isOrd hM (om_isOrd hM) hk) (ord_mem_isOrd hM (om_isOrd hM) hn)).mp hkl
  let m := omSub hM (wlen hM (A := A) w) k
  have hm_om := omSub_mem hM hn hk hle
  have hadd_m : omAdd hM k m = wlen hM (A := A) w := omAdd_sub_cancel hM hn hk hle
  obtain ⟨addk, haddk, haddk_v⟩ := omAdd_fun_param hM k hk
  have haddk_f := ((mem_funSpace_iff hM om om addk).mp haddk).2
  let φ : Fm := exIn omT fun s => andF (app (varT 0) (varT 2) (varT s)) (app (varT 1) (varT s) (varT 3))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM m A φ ![addk, wfn hM (A := A) w]
    (fun j y => ∃ s : M, Mem s om ∧ App addk j s ∧ App (wfn hM (A := A) w) s y)
    (fun j y => by
      simp [φ, exIn,
        show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_eq])
    (fun j hj => by
      have hj_om := ord_trans (om_isOrd hM) hm_om j hj
      have hs_mem : Mem (omAdd hM k j) (wlen hM (A := A) w) := hadd_m ▸ omAdd_mono_right hM hk hj_om hm_om hj
      refine ⟨val (wfn hM (A := A) w) (omAdd hM k j),
        ⟨omAdd hM k j, omAdd_mem hM hk hj_om, haddk_v j hj_om ▸ app_val_of_funcOn haddk_f hj_om,
         app_val_of_funcOn hwf hs_mem⟩, ?_⟩
      rintro y ⟨s, _, hjs, hsy⟩
      have hse : s = omAdd hM k j := (val_eq_of_app haddk_f hj_om hjs).symm.trans (haddk_v j hj_om)
      exact (val_eq_of_app hwf hs_mem (hse ▸ hsy)).symm)
    (fun j y hj ⟨s, _, hjs, hsy⟩ => by
      have hj_om := ord_trans (om_isOrd hM) hm_om j hj
      have hse : s = omAdd hM k j := (val_eq_of_app haddk_f hj_om hjs).symm.trans (haddk_v j hj_om)
      have hs_mem : Mem (omAdd hM k j) (wlen hM (A := A) w) := hadd_m ▸ omAdd_mono_right hM hk hj_om hm_om hj
      exact (val_eq_of_app hwf hs_mem (hse ▸ hsy)).symm ▸ val_mem_cod hwf hs_mem)
  have hgf := ((mem_funSpace_iff hM m A g).mp hg).2
  have hdw : IsWord hM A (pair m g) m g := ⟨hm_om, hg, rfl⟩
  refine ⟨pair m g, (mem_wordsSet_iff hM A _).mpr ⟨m, g, hdw⟩, wlen_spec hM hdw, fun j hj => ?_⟩
  rw [wfn_spec hM hdw]
  have hj_om := ord_trans (om_isOrd hM) hm_om j hj
  obtain ⟨s, _, hjs, hsy⟩ := hgv j hj
  have hse : s = omAdd hM k j := (val_eq_of_app haddk_f hj_om hjs).symm.trans (haddk_v j hj_om)
  have hs_mem : Mem (omAdd hM k j) (wlen hM (A := A) w) := hadd_m ▸ omAdd_mono_right hM hk hj_om hm_om hj
  exact (val_eq_of_app hwf hs_mem (hse ▸ hsy)).symm

/-- Core gluing lemma (port of WordConstruction.glue from Words1170.lean):
    If x = p ++ u, y = p ++ v, x = q ++ w, len p = k, len q = l, l ≤ k,
    then y = take x l ++ (take w (k - l) ++ v). -/
theorem word_glue (hM : M ⊨ ZFC) {A x y p q u v w l k : M}
    (hx_w : Mem x (wordsSet hM A)) (hy_w : Mem y (wordsSet hM A))
    (hp_w : Mem p (wordsSet hM A)) (hq_w : Mem q (wordsSet hM A))
    (hu_w : Mem u (wordsSet hM A)) (hv_w : Mem v (wordsSet hM A)) (hw_w : Mem w (wordsSet hM A))
    (hx : x = appendWord hM (A := A) p u) (hy : y = appendWord hM (A := A) p v)
    (hx' : x = appendWord hM (A := A) q w)
    (hp : wlen hM (A := A) p = k) (hq : wlen hM (A := A) q = l)
    (hlk : l = k ∨ Mem l k) :
    y = appendWord hM (A := A) (takeWord hM (A := A) x l)
      (appendWord hM (A := A) (takeWord hM (A := A) w (omSub hM k l)) v) := by
  have hk_om := hp ▸ (isWord_of_mem hM hp_w).1
  have hl_om := hq ▸ (isWord_of_mem hM hq_w).1
  have hkl_sub : Sub l k := (ord_sub_iff hM (ord_mem_isOrd hM (om_isOrd hM) hl_om)
    (ord_mem_isOrd hM (om_isOrd hM) hk_om)).mpr hlk
  have hk_sub_x : Sub k (wlen hM (A := A) x) := by
    rw [hx, wlen_append hM hp_w hu_w, hp]; exact omAdd_le_left hM hk_om (isWord_of_mem hM hu_w).1
  have hl_sub_x : Sub l (wlen hM (A := A) x) := sub_trans hkl_sub hk_sub_x
  have hdiff_om := omSub_mem hM hk_om hl_om hlk
  have hadd_kl : omAdd hM l (omSub hM k l) = k := omAdd_sub_cancel hM hk_om hl_om hlk
  have hdiff_sub_w : Sub (omSub hM k l) (wlen hM (A := A) w) := by
    intro j hj
    have hj_om := ord_trans (om_isOrd hM) hdiff_om j hj
    have hlt_k : Mem (omAdd hM l j) k := hadd_kl ▸ omAdd_mono_right hM hl_om hj_om hdiff_om hj
    have hlt_x : Mem (omAdd hM l j) (wlen hM (A := A) x) := hk_sub_x _ hlt_k
    rw [hx', wlen_append hM hq_w hw_w, hq] at hlt_x
    rcases ord_trichotomy (om_isOrd hM) hj_om (isWord_of_mem hM hw_w).1 with rfl | h | h
    · exact (not_mem_self hM _ hlt_x).elim
    · exact h
    · exact (not_mem_self hM _ (ord_trans (ord_mem_isOrd hM (om_isOrd hM) (omAdd_mem hM hl_om (isWord_of_mem hM hw_w).1))
        hlt_x _ (omAdd_mono_right hM hl_om (isWord_of_mem hM hw_w).1 hj_om h))).elim
  have ht1 := takeWord_mem hM hx_w hl_om hl_sub_x
  have ht2 := takeWord_mem hM hw_w hdiff_om hdiff_sub_w
  have hrhs_in := appendWord_mem hM ht1 (appendWord_mem hM ht2 hv_w)
  have hlen : wlen hM (A := A) y =
      wlen hM (A := A) (appendWord hM (A := A) (takeWord hM (A := A) x l)
        (appendWord hM (A := A) (takeWord hM (A := A) w (omSub hM k l)) v)) := by
    rw [hy, wlen_append hM hp_w hv_w, hp, wlen_append hM ht1 (appendWord_mem hM ht2 hv_w),
      wlen_take hM hx_w hl_om hl_sub_x, wlen_append hM ht2 hv_w,
      wlen_take hM hw_w hdiff_om hdiff_sub_w, ← omAdd_assoc hM hl_om hdiff_om (isWord_of_mem hM hv_w).1,
      hadd_kl]
  refine word_eq_of_mem hM hy_w hrhs_in hlen fun i hi => ?_
  rw [hy, wlen_append hM hp_w hv_w, hp] at hi
  have hi_om := ord_trans (om_isOrd hM) (omAdd_mem hM hk_om (isWord_of_mem hM hv_w).1) i hi
  by_cases hik : Mem i k
  · rw [hy, wfn_append_left hM hp_w hv_w (hp.symm ▸ hik),
      ← wfn_append_left hM hp_w hu_w (hp.symm ▸ hik), ← hx]
    by_cases hil : Mem i l
    · rw [wfn_append_left hM ht1 (appendWord_mem hM ht2 hv_w) (by rw [wlen_take hM hx_w hl_om hl_sub_x]; exact hil),
        wfn_take hM hx_w hl_om hl_sub_x hil]
    · have hle := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hl_om)
        (ord_mem_isOrd hM (om_isOrd hM) hi_om) hil
      let j := omSub hM i l
      have hj_om := omSub_mem hM hi_om hl_om hle
      have hij : omAdd hM l j = i := omAdd_sub_cancel hM hi_om hl_om hle
      have hj_diff : Mem j (omSub hM k l) := by
        rcases ord_trichotomy (om_isOrd hM) hj_om hdiff_om with hje | h | h
        · have : omAdd hM l (omSub hM k l) = i := (show j = omSub hM k l from hje) ▸ hij
          rw [hadd_kl] at this; rw [← this] at hik; exact (not_mem_self hM k hik).elim
        · exact h
        · exact (not_mem_self hM k (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hk_om)
            (hij ▸ hik) k (hadd_kl ▸ omAdd_mono_right hM hl_om hdiff_om hj_om h))).elim
      have ht2_len : wlen hM (A := A) (takeWord hM (A := A) w (omSub hM k l)) = omSub hM k l :=
        wlen_take hM hw_w hdiff_om hdiff_sub_w
      have ht1_len : wlen hM (A := A) (takeWord hM (A := A) x l) = l :=
        wlen_take hM hx_w hl_om hl_sub_x
      have hj_t2v : Mem j (wlen hM (A := A) (appendWord hM (A := A) (takeWord hM (A := A) w (omSub hM k l)) v)) := by
        rw [wlen_append hM ht2 hv_w, ht2_len]
        exact omAdd_le_left hM hdiff_om (isWord_of_mem hM hv_w).1 j hj_diff
      have h1 := wfn_append_right hM ht1 (appendWord_mem hM ht2 hv_w) hj_t2v
      rw [ht1_len, hij] at h1
      rw [h1, wfn_append_left hM ht2 hv_w (ht2_len.symm ▸ hj_diff),
        wfn_take hM hw_w hdiff_om hdiff_sub_w hj_diff]
      have h2 := wfn_append_right hM hq_w hw_w (hdiff_sub_w j hj_diff)
      rw [hq, hij, ← hx'] at h2
      exact h2
  · have hle := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hk_om)
      (ord_mem_isOrd hM (om_isOrd hM) hi_om) hik
    let t := omSub hM i k
    have ht_om := omSub_mem hM hi_om hk_om hle
    have hit : omAdd hM k t = i := omAdd_sub_cancel hM hi_om hk_om hle
    have ht_v : Mem t (wlen hM (A := A) v) := by
      rcases ord_trichotomy (om_isOrd hM) ht_om (isWord_of_mem hM hv_w).1 with hte | h | h
      · have : omAdd hM k (wlen hM (A := A) v) = i := (show t = wlen hM (A := A) v from hte) ▸ hit
        rw [← this] at hi
        exact (not_mem_self hM _ hi).elim
      · exact h
      · exact (not_mem_self hM _ (ord_trans (ord_mem_isOrd hM (om_isOrd hM) (omAdd_mem hM hk_om (isWord_of_mem hM hv_w).1))
          hi _ (hit ▸ omAdd_mono_right hM hk_om (isWord_of_mem hM hv_w).1 ht_om h))).elim
    have ht2_len : wlen hM (A := A) (takeWord hM (A := A) w (omSub hM k l)) = omSub hM k l :=
      wlen_take hM hw_w hdiff_om hdiff_sub_w
    have ht1_len : wlen hM (A := A) (takeWord hM (A := A) x l) = l :=
      wlen_take hM hx_w hl_om hl_sub_x
    have hdt_mem : Mem (omAdd hM (omSub hM k l) t)
        (wlen hM (A := A) (appendWord hM (A := A) (takeWord hM (A := A) w (omSub hM k l)) v)) := by
      rw [wlen_append hM ht2 hv_w, ht2_len]
      exact omAdd_mono_right hM hdiff_om ht_om (isWord_of_mem hM hv_w).1 ht_v
    have h1 := wfn_append_right hM ht1 (appendWord_mem hM ht2 hv_w) hdt_mem
    rw [ht1_len, ← omAdd_assoc hM hl_om hdiff_om ht_om, hadd_kl, hit] at h1
    have h3 := wfn_append_right hM ht2 hv_w ht_v
    rw [ht2_len] at h3
    have h2 := wfn_append_right hM hp_w hv_w ht_v
    rw [hp, hit, ← hy] at h2
    exact h2.trans (h1.trans h3).symm

/-! ### Countability of finite words over a countable alphabet -/

lemma countable_funSpace_fin (hM : M ⊨ ZFC) {A : M} (hA : Countable_M A)
    {n : M} (hn : Mem n om) : Countable_M (funSpace hM n A) := by
  let isSucc (k sk : ℕ) : Fm :=
    allF fun z => iffF (memF (varT z) (varT sk)) (orF (memF (varT z) (varT k)) (eqF (varT z) (varT k)))
  let isCntFun (k : ℕ) : Fm :=
    exF fun fk => andF
      (allF fun f => iffF (memF (varT f) (varT fk))
        (andF (allIn (varT f) fun z => exIn (varT k) fun i => exIn (varT 0) fun a =>
                 eqF (varT z) (pairT (varT i) (varT a)))
              (functionOn (varT f) (varT k) (varT 0))))
      (injects (varT fk) omT)
  exact om_induct_in hM (isCntFun 1) ![A] (fun n => Countable_M (funSpace hM n A))
    (fun n _ => by
      unfold isCntFun
      rw [realize_exF]
      simp only [realize_andF, realize_allF, realize_injects_var_om (show (2:ℕ) < 3 by omega),
        realize_iffF, realize_memF, realize_omT,
        realize_subProd_var hM (show (3:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega) (show (0:ℕ) < 4 by omega),
        realize_functionOn_var (show (3:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega) (show (0:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_eq, Matrix.cons_val_zero, ← mem_funSpace_iff hM, Countable_M]
      constructor
      · rintro ⟨fk, hfk, hinj⟩
        rwa [← ax_ext hM fk (funSpace hM n A) hfk]
      · intro hinj
        exact ⟨funSpace hM n A, fun _ => Iff.rfl, hinj⟩)
    (countable_of_sub hM (fun f hf => (mem_sing_iff hM emp f).mpr <|
      ax_ext hM f emp fun z => ⟨fun hz => by
        obtain ⟨i, _, hi, _, _⟩ := (mem_prod_iff hM emp A z).mp (((mem_funSpace_iff hM emp A f).mp hf).1 z hz)
        exact (ax_emptyset hM i hi).elim, fun hz => (ax_emptyset hM z hz).elim⟩) (countable_sing hM emp))
    (fun k hk ih => by
      let φ : Fm := exF fun g => exF fun a =>
        andF (eqF (varT 3) (pairT (varT g) (varT a)))
          (andF (app (varT 2) (varT 0) (varT a))
            (allF fun z => iffF (memF (varT z) (varT g))
              (andF (memF (varT z) (varT 2))
                (exIn (varT 0) fun i => exIn (varT 1) fun b => eqF (varT z) (pairT (varT i) (varT b))))))
      obtain ⟨e, he, hev⟩ := mk_fun_of_graph hM (funSpace hM (succ hM k) A)
        (prod hM (funSpace hM k A) A) φ ![k, A]
        (fun f q => ∃ g a : M, q = pair g a ∧ App f k a ∧ g = binInter hM f (prod hM k A))
        (fun f q => by
          unfold φ
          rw [realize_exF]; refine exists_congr fun g => ?_
          rw [realize_exF]; refine exists_congr fun a => ?_
          rw [realize_andF, realize_andF]
          have hmem_int : (allF (fun z => iffF (memF (varT z) (varT 4))
              (andF (memF (varT z) (varT 2))
                (exIn (varT 0) fun i => exIn (varT 1) fun b => eqF (varT z) (pairT (varT i) (varT b))))) 6).Realize Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![k, A] f) q) g) a) ↔ g = binInter hM f (prod hM k A) := by
            unfold exIn
            simp only [realize_allF, realize_iffF, realize_memF, realize_andF,
              realize_exF, realize_eqF, realize_pairT, Nat.reduceAdd,
              realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (0:ℕ) < 9 by omega),
              realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
              realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
              realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
              realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
              realize_varT_lt (show (8:ℕ) < 9 by omega),
              snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
              snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
              snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
              snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
              snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
              snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
              snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
              snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
              snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
              snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
              snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
              snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
              snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
              snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
              snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
              snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
              snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
              snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
              snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
              snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
              snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
              snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
              snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            constructor
            · intro h; exact ax_ext hM g _ fun z => (h z).trans (by
                rw [mem_binInter_iff, mem_prod_iff]
                refine and_congr_right fun _ => ?_
                exact ⟨fun ⟨i, hi, b, hb, he⟩ => ⟨i, b, hi, hb, he⟩,
                       fun ⟨i, b, hi, hb, he⟩ => ⟨i, hi, b, hb, he⟩⟩)
            · intro he z; rw [he, mem_binInter_iff, mem_prod_iff]
              refine and_congr_right fun _ => ?_
              exact ⟨fun ⟨i, b, hi, hb, he'⟩ => ⟨i, hi, b, hb, he'⟩,
                     fun ⟨i, hi, b, hb, he'⟩ => ⟨i, b, hi, hb, he'⟩⟩
          rw [hmem_int]
          simp only [realize_eqF, realize_pairT, realize_app,
            realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
            realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
            realize_varT_lt (show (5:ℕ) < 6 by omega),
            snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
            snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
            snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
            snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
            snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
            snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
            snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
            snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
            snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
            snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
            snoc_eq, Matrix.cons_val_zero]; exact Iff.rfl)
        (fun f hf => by
          have hff := ((mem_funSpace_iff hM _ A f).mp hf).2
          have hkm : Mem k (succ hM k) := (mem_succ_iff hM k k).mpr (Or.inr rfl)
          refine ⟨pair (binInter hM f (prod hM k A)) (val f k),
            ⟨binInter hM f (prod hM k A), val f k, rfl, app_val_of_funcOn hff hkm, rfl⟩, ?_⟩
          rintro q ⟨g, a, rfl, ha, rfl⟩
          rw [val_eq_of_app hff hkm ha])
        (fun f q hf ⟨g, a, hq, ha, hg⟩ => by
          have hff := ((mem_funSpace_iff hM _ A f).mp hf).2
          have hkm : Mem k (succ hM k) := (mem_succ_iff hM k k).mpr (Or.inr rfl)
          rw [hq, hg]
          refine (pair_mem_prod_iff hM _ A _ a).mpr ⟨(mem_funSpace_iff hM k A _).mpr
            ⟨fun z hz => ((mem_binInter_iff hM _ _ z).mp hz).2, fun i hi => ?_⟩,
            val_eq_of_app hff hkm ha ▸ val_mem_cod hff hkm⟩
          obtain ⟨b, hb, hbi, hbu⟩ := hff i ((mem_succ_iff hM k i).mpr (Or.inl hi))
          exact ⟨b, hb, (mem_binInter_iff hM _ _ _).mpr ⟨hbi, (pair_mem_prod_iff hM k A i b).mpr ⟨hi, hb⟩⟩,
            fun y hy => hbu y ((mem_binInter_iff hM _ _ _).mp hy).1⟩)
      have hef := ((mem_funSpace_iff hM _ _ e).mp he).2
      have he_inj : InjOn_M e (funSpace hM (succ hM k) A) (prod hM (funSpace hM k A) A) :=
        ⟨hef, fun f1 hf1 f2 hf2 q _ h1 h2 => by
          obtain ⟨g1, a1, hq1, ha1, hg1⟩ := hev f1 hf1
          obtain ⟨g2, a2, hq2, ha2, hg2⟩ := hev f2 hf2
          have hqe := hq1.symm.trans (((val_eq_of_app hef hf1 h1).trans (val_eq_of_app hef hf2 h2).symm).trans hq2)
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM g1 a1 g2 a2).mp hqe
          have h1f := ((mem_funSpace_iff hM _ A f1).mp hf1).2
          have h2f := ((mem_funSpace_iff hM _ A f2).mp hf2).2
          refine fun_ext_graph hM hf1 hf2 fun i hi => ?_
          rcases (mem_succ_iff hM k i).mp hi with hlt | rfl
          · have hgi1 : App g1 i (val f1 i) := hg1 ▸ (mem_binInter_iff hM _ _ _).mpr
              ⟨app_val_of_funcOn h1f hi, (pair_mem_prod_iff hM k A i _).mpr ⟨hlt, val_mem_cod h1f hi⟩⟩
            have hgi2 : App g1 i (val f2 i) := hg2 ▸ (mem_binInter_iff hM _ _ _).mpr
              ⟨app_val_of_funcOn h2f hi, (pair_mem_prod_iff hM k A i _).mpr ⟨hlt, val_mem_cod h2f hi⟩⟩
            have hgf : FuncOn g1 k A := fun j hj => by
              obtain ⟨b, hb, hbj, hbu⟩ := h1f j ((mem_succ_iff hM k j).mpr (Or.inl hj))
              exact ⟨b, hb, hg1 ▸ (mem_binInter_iff hM _ _ _).mpr ⟨hbj, (pair_mem_prod_iff hM k A j b).mpr ⟨hj, hb⟩⟩,
                fun y hy => hbu y ((mem_binInter_iff hM _ _ _).mp (hg1 ▸ hy)).1⟩
            exact (val_eq_of_app hgf hlt hgi1).symm.trans (val_eq_of_app hgf hlt hgi2)
          · exact (val_eq_of_app h1f hi ha1).trans (val_eq_of_app h2f hi ha2).symm⟩
      exact countable_of_inj hM ⟨e, he_inj⟩ (countable_prod hM ih hA))
    n hn

theorem countable_words (hM : M ⊨ ZFC) {A : M} (hA : Countable_M A) :
    Countable_M (wordsSet hM A) := by
  let isSlice (n S : M) : Prop := ∀ w : M, Mem w S ↔ ∃ f : M, Mem f (funSpace hM n A) ∧ w = pair n f
  let sliceFm : Fm := allF fun w => iffF (memF (varT w) (varT 2))
    (exF fun f => andF (eqF (varT w) (pairT (varT 1) (varT f)))
      (andF (allIn (varT f) fun z => exIn (varT 1) fun i => exIn (varT 0) fun a =>
               eqF (varT z) (pairT (varT i) (varT a)))
            (functionOn (varT f) (varT 1) (varT 0))))
  obtain ⟨fam, hfam, hfam_v⟩ := mk_fun_of_graph hM om (pow (wordsSet hM A)) sliceFm ![A] isSlice
    (fun n S => by
      unfold sliceFm isSlice
      rw [realize_allF]
      refine forall_congr' fun w => ?_
      rw [realize_iffF, realize_memF, realize_exF]
      simp only [realize_andF, realize_eqF, realize_pairT,
        realize_subProd_var hM (show (4:ℕ) < 5 by omega) (show (1:ℕ) < 5 by omega) (show (0:ℕ) < 5 by omega),
        realize_functionOn_var (show (4:ℕ) < 5 by omega) (show (1:ℕ) < 5 by omega) (show (0:ℕ) < 5 by omega),
        realize_varT_lt (show (1:ℕ) < 5 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_eq, Matrix.cons_val_zero, ← mem_funSpace_iff hM]
      exact iff_congr Iff.rfl (exists_congr fun f => and_comm))
    (fun n _ => by
      refine ⟨prod hM (sing hM n) (funSpace hM n A), fun w => ?_, fun S' hS' =>
        ax_ext hM S' _ fun w => (hS' w).trans ?_⟩
      · rw [mem_prod_iff hM]
        exact ⟨fun ⟨a, f, ha, hf, he⟩ => ⟨f, hf, (mem_sing_iff hM n a).mp ha ▸ he⟩,
          fun ⟨f, hf, he⟩ => ⟨n, f, (mem_sing_iff hM n n).mpr rfl, hf, he⟩⟩
      · rw [mem_prod_iff hM]
        exact ⟨fun ⟨f, hf, he⟩ => ⟨n, f, (mem_sing_iff hM n n).mpr rfl, hf, he⟩,
          fun ⟨a, f, ha, hf, he⟩ => ⟨f, hf, (mem_sing_iff hM n a).mp ha ▸ he⟩⟩)
    (fun n S hn hS => (ax_pow hM _ S).mpr fun w hw => by
      obtain ⟨f, hf, rfl⟩ := (hS w).mp hw
      exact (mem_wordsSet_iff hM A _).mpr ⟨n, f, hn, hf, rfl⟩)
  have hfam_f := ((mem_funSpace_iff hM _ _ fam).mp hfam).2
  refine countable_iUnion hM (countable_om hM) hfam_f (fun w => ?_) (fun n hn => ?_)
  · constructor
    · intro hw
      obtain ⟨n, f, hn, hf, rfl⟩ := (mem_wordsSet_iff hM A w).mp hw
      exact ⟨n, hn, (hfam_v n hn _).mpr ⟨f, hf, rfl⟩⟩
    · rintro ⟨n, hn, hw⟩
      obtain ⟨f, hf, rfl⟩ := (hfam_v n hn _).mp hw
      exact (mem_wordsSet_iff hM A _).mpr ⟨n, f, hn, hf, rfl⟩
  · -- Inject val fam n into funSpace n A via (pair n f ↦ f).
    let φ : Fm := exF fun f => andF (eqF (varT 1) (pairT (varT 0) (varT f))) (eqF (varT 2) (varT f))
    obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (val fam n) (funSpace hM n A) φ ![n]
      (fun w f => w = pair n f)
      (fun w f => by
        simp [φ, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
          show (3:ℕ) < 4 by omega,
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_eq])
      (fun w hw => by
        obtain ⟨f, _, rfl⟩ := (hfam_v n hn w).mp hw
        exact ⟨f, rfl, fun f' hf' => ((ax_pair_inj hM n f n f').mp hf').2.symm⟩)
      (fun w f hw hf => by
        obtain ⟨f', hf', he⟩ := (hfam_v n hn w).mp hw
        exact ((ax_pair_inj hM n f n f').mp (hf.symm.trans he)).2 ▸ hf')
    have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
    have hg_inj : InjOn_M g (val fam n) (funSpace hM n A) := ⟨hgf, fun w1 h1 w2 h2 f _ hf1 hf2 => by
      have e1 := (hgv w1 h1).trans (by rw [val_eq_of_app hgf h1 hf1])
      have e2 := (hgv w2 h2).trans (by rw [val_eq_of_app hgf h2 hf2])
      exact e1.trans e2.symm⟩
    exact countable_of_inj hM ⟨g, hg_inj⟩ (countable_funSpace_fin hM hA hn)

end Lists

end Erdos1170V2
