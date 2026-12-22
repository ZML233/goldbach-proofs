import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCList

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Finite subsets, cardinality, finite maximum, finite powersets,
word-to-finset conversion, countability of finite subsets, and parity
inside an arbitrary model M of ZFC.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Finsets
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Bijection utilities -/

lemma bij_refl (hM : M ⊨ ZFC) (A : M) : ∃ f : M, BijOn_M f A A := by
  obtain ⟨f, hf, hfv⟩ := id_func_exists hM A
  have hff := ((mem_funSpace_iff hM A A f).mp hf).2
  refine ⟨f, ⟨hff, fun a ha b hb _ _ h1 h2 => ?_⟩, fun y hy => ⟨y, hy, ?_⟩⟩
  · exact ((val_eq_of_app hff ha h1).symm.trans (hfv a ha)).symm.trans
      ((val_eq_of_app hff hb h2).symm.trans (hfv b hb))
  · have := app_val_of_funcOn hff hy; rwa [hfv y hy] at this

lemma bij_trans (hM : M ⊨ ZFC) {f g A B C : M}
    (hf : BijOn_M f A B) (hg : BijOn_M g B C) : ∃ h : M, BijOn_M h A C := by
  obtain ⟨h, hh, hhv⟩ := comp_exists hM hf.1.1 hg.1.1
  have hhf := ((mem_funSpace_iff hM A C h).mp hh).2
  refine ⟨h, ⟨hhf, fun a₁ ha₁ a₂ ha₂ c hc h1 h2 => ?_⟩, fun c hc => ?_⟩
  · have e1 := (val_eq_of_app hhf ha₁ h1).symm.trans (hhv a₁ ha₁)
    have e2 := (val_eq_of_app hhf ha₂ h2).symm.trans (hhv a₂ ha₂)
    have hbg := hg.1.2 (val f a₁) (val_mem_cod hf.1.1 ha₁) (val f a₂) (val_mem_cod hf.1.1 ha₂) c hc
      (e1 ▸ app_val_of_funcOn hg.1.1 (val_mem_cod hf.1.1 ha₁))
      (e2 ▸ app_val_of_funcOn hg.1.1 (val_mem_cod hf.1.1 ha₂))
    exact hf.1.2 a₁ ha₁ a₂ ha₂ (val f a₁) (val_mem_cod hf.1.1 ha₁)
      (app_val_of_funcOn hf.1.1 ha₁) (hbg ▸ app_val_of_funcOn hf.1.1 ha₂)
  · obtain ⟨b, hb, hbc⟩ := hg.2 c hc
    obtain ⟨a, ha, hab⟩ := hf.2 b hb
    refine ⟨a, ha, ?_⟩
    have hfa : val f a = b := val_eq_of_app hf.1.1 ha hab
    have hgb : val g b = c := val_eq_of_app hg.1.1 hb hbc
    exact ((hhv a ha).trans (hfa ▸ hgb)).symm ▸ app_val_of_funcOn hhf ha

lemma bij_symm (hM : M ⊨ ZFC) {f A B : M} (hf : BijOn_M f A B) :
    ∃ g : M, BijOn_M g B A := by
  obtain ⟨g, _, hg, _, _⟩ := inv_func_on_exists hM hf
  exact ⟨g, hg⟩

/-- Restrict any FuncOn graph to A × B so it lies inside funSpace A B. -/
lemma restrict_to_funSpace (hM : M ⊨ ZFC) {f A B : M} (hf : FuncOn f A B) :
    Mem (binInter hM f (prod hM A B)) (funSpace hM A B) ∧
      (∀ x y : M, Mem x A → (App (binInter hM f (prod hM A B)) x y ↔ App f x y)) ∧
      (∀ x : M, Mem x A → val (binInter hM f (prod hM A B)) x = val f x) := by
  let f' := binInter hM f (prod hM A B)
  have hf'_fun : FuncOn f' A B := fun x hx => by
    obtain ⟨y, hy, hxy, hyu⟩ := hf x hx
    exact ⟨y, hy, (mem_binInter_iff hM _ _ _).mpr ⟨hxy, (pair_mem_prod_iff hM A B x y).mpr ⟨hx, hy⟩⟩,
      fun y' hy' => hyu y' ((mem_binInter_iff hM _ _ _).mp hy').1⟩
  refine ⟨(mem_funSpace_iff hM A B f').mpr ⟨fun z hz => ((mem_binInter_iff hM _ _ z).mp hz).2, hf'_fun⟩,
    fun x y hx => ⟨fun h => ((mem_binInter_iff hM _ _ _).mp h).1,
      fun h => (mem_binInter_iff hM _ _ _).mpr ⟨h, (pair_mem_prod_iff hM A B x y).mpr
        ⟨hx, (val_eq_of_app hf hx h) ▸ val_mem_cod hf hx⟩⟩⟩,
    fun x hx => (val_eq_of_app hf hx ((mem_binInter_iff hM _ _ _).mp (app_val_of_funcOn hf'_fun hx)).1).symm⟩

/-- Any subset I of an ordinal α collapses to an ordinal m ≤ α via wo_has_collapse. -/
lemma ord_subset_collapse (hM : M ⊨ ZFC) {α I : M} (hα : IsOrd α) (hI : Sub I α) :
    ∃ m e : M, IsOrd m ∧ (m = α ∨ Mem m α) ∧ BijOn_M e m I ∧
      (∀ i j : M, Mem i m → Mem j m → (Mem i j ↔ Mem (val e i) (val e j))) := by
  obtain ⟨E, hE⟩ := sep_prod_exists hM I I (memF (varT 0) (varT 1)) Fin.elim0
    (fun x y => Mem x y)
    (fun x y => by simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega]; rfl)
  have hE_iff : ∀ x y : M, Mem x I → Mem y I → (Mem (pair x y) E ↔ Mem x y) := fun x y hx hy => by
    rw [hE]
    exact ⟨fun ⟨a, b, _, _, he, hlt⟩ => by
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM x y a b).mp he; exact hlt,
      fun hlt => ⟨x, y, hx, hy, rfl, hlt⟩⟩
  have hwo : IsStrictWO hM I E :=
    ⟨fun z hz => by
      obtain ⟨a, b, ha, hb, rfl, _⟩ := (hE z).mp hz
      exact (pair_mem_prod_iff hM I I a b).mpr ⟨ha, hb⟩,
     fun x y hx hy => by
       rw [hE_iff x y hx hy, hE_iff y x hy hx]
       exact ord_trichotomy_all hM (ord_mem_isOrd hM hα (hI x hx)) (ord_mem_isOrd hM hα (hI y hy)),
     fun S hSI hSne => by
       obtain ⟨m, hm, hmin⟩ := ord_min hM hα (sub_trans hSI hI) hSne
       exact ⟨m, hm, fun w hw hwm => hmin w hw ((hE_iff w m (hSI w hw) (hSI m hm)).mp hwm)⟩⟩
  obtain ⟨m, e, hm_ord, he_bij, he_mono⟩ := wo_has_collapse hM hwo
  have he_lt : ∀ i j : M, Mem i m → Mem j m → (Mem i j ↔ Mem (val e i) (val e j)) :=
    fun i j hi hj => (he_mono i j hi hj).trans
      (hE_iff (val e i) (val e j) (val_mem_cod he_bij.1.1 hi) (val_mem_cod he_bij.1.1 hj))
  -- Prove ∀ i ∈ m, i ≤ val e i (hence Sub m α).
  have hle_val : ∀ i : M, Mem i m → i = val e i ∨ Mem i (val e i) := by
    obtain ⟨B, hB⟩ := sep_Fm hM
      (exF fun y => andF (app (varT 0) (varT 1) (varT y))
        (memF (varT y) (varT 1)))
      ![e] m
      (fun i => ∃ y : M, App e i y ∧ Mem y i)
      (fun i => by
        simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
    by_cases hBe : B = emp
    · intro i hi
      rcases ord_trichotomy_all hM (ord_mem_isOrd hM hm_ord hi)
          (ord_mem_isOrd hM hα (hI _ (val_mem_cod he_bij.1.1 hi))) with he | h1 | h2
      · exact Or.inl he
      · exact Or.inr h1
      · exact (ax_emptyset hM i (hBe ▸ (hB i).mpr ⟨hi, val e i, app_val_of_funcOn he_bij.1.1 hi, h2⟩)).elim
    · obtain ⟨i₀, hi₀, hmin⟩ := ord_min hM hm_ord (fun z hz => ((hB z).mp hz).1) hBe
      obtain ⟨hi₀m, y, hy, hyi₀⟩ := (hB i₀).mp hi₀
      have hym : Mem y m := ord_trans hm_ord hi₀m y hyi₀
      have hnot : ¬ Mem y B := fun h => hmin y h hyi₀
      have hy_le : y = val e y ∨ Mem y (val e y) := by
        rcases ord_trichotomy_all hM (ord_mem_isOrd hM hm_ord hym)
            (ord_mem_isOrd hM hα (hI _ (val_mem_cod he_bij.1.1 hym))) with he | h1 | h2
        · exact Or.inl he
        · exact Or.inr h1
        · exact (hnot ((hB y).mpr ⟨hym, val e y, app_val_of_funcOn he_bij.1.1 hym, h2⟩)).elim
      have hve : val e y = y ∨ Mem (val e y) y := by
        have hlt := (he_lt y i₀ hym hi₀m).mp hyi₀
        rw [val_eq_of_app he_bij.1.1 hi₀m hy] at hlt
        exact Or.inr hlt
      rcases hy_le with he | h1 <;> rcases hve with he' | h2
      · have hlt := (he_lt y i₀ hym hi₀m).mp hyi₀
        rw [val_eq_of_app he_bij.1.1 hi₀m hy] at hlt
        rw [← he] at hlt
        exact (not_mem_self hM y hlt).elim
      · rw [← he] at h2; exact (not_mem_self hM y h2).elim
      · rw [he'] at h1; exact (not_mem_self hM y h1).elim
      · exact (not_mem_two_cycle hM y (val e y) ⟨h1, h2⟩).elim
  have hm_sub : Sub m α := fun i hi => by
    rcases hle_val i hi with he | hlt
    · exact he ▸ hI _ (val_mem_cod he_bij.1.1 hi)
    · exact ord_trans hα (hI _ (val_mem_cod he_bij.1.1 hi)) i hlt
  exact ⟨m, e, hm_ord, (ord_sub_iff hM hm_ord hα).mp hm_sub, he_bij, he_lt⟩

/-! ### Finite sets inside M -/

def IsFinset (hM : M ⊨ ZFC) (A S : M) : Prop :=
  Sub S A ∧ ∃ n : M, Mem n om ∧ ∃ f : M, BijOn_M f n S

lemma isFinset_sub {hM : M ⊨ ZFC} {A S : M} (h : IsFinset hM A S) : Sub S A := h.1

lemma finset_card_unique (hM : M ⊨ ZFC) {n₁ n₂ S : M}
    (hn₁ : Mem n₁ om) (hn₂ : Mem n₂ om)
    (hf₁ : ∃ f : M, BijOn_M f n₁ S) (hf₂ : ∃ f : M, BijOn_M f n₂ S) : n₁ = n₂ := by
  obtain ⟨f₁, h1⟩ := hf₁; obtain ⟨f₂, h2⟩ := hf₂
  rcases ord_trichotomy (om_isOrd hM) hn₁ hn₂ with rfl | hlt | hgt
  · rfl
  · obtain ⟨g₁, hg₁⟩ := bij_symm hM h1
    obtain ⟨h, hh⟩ := bij_trans hM h2 hg₁
    have hsub : Sub (succ hM n₁) n₂ := fun z hz => by
      rcases (mem_succ_iff hM n₁ z).mp hz with h' | rfl
      · exact ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn₂) hlt z h'
      · exact hlt
    exact (pigeonhole_om hM hn₁ (inj_trans (injects_of_sub hM hsub).choose_spec hh.1 hM)).elim
  · obtain ⟨g₂, hg₂⟩ := bij_symm hM h2
    obtain ⟨h, hh⟩ := bij_trans hM h1 hg₂
    have hsub : Sub (succ hM n₂) n₁ := fun z hz => by
      rcases (mem_succ_iff hM n₂ z).mp hz with h' | rfl
      · exact ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn₁) hgt z h'
      · exact hgt
    exact (pigeonhole_om hM hn₂ (inj_trans (injects_of_sub hM hsub).choose_spec hh.1 hM)).elim

lemma finsetSet_exists (hM : M ⊨ ZFC) (A : M) :
    ∃ F : M, ∀ S : M, Mem S F ↔ IsFinset hM A S := by
  let φ : Fm := exIn omT fun n => exF fun f =>
    andF (functionOn (varT f) (varT n) (varT 1))
      (andF
        (allIn (varT n) fun i => allIn (varT n) fun j => allIn (varT 1) fun x =>
          impF (andF (app (varT f) (varT i) (varT x)) (app (varT f) (varT j) (varT x)))
            (eqF (varT i) (varT j)))
        (allIn (varT 1) fun y => exIn (varT n) fun i => app (varT f) (varT i) (varT y)))
  obtain ⟨F, hF⟩ := sep_Fm hM φ ![A] (pow A)
    (fun S => ∃ n : M, Mem n om ∧ ∃ f : M, BijOn_M f n S)
    (fun S => by
      simp only [φ, exIn, allIn, BijOn_M, InjOn_M, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_exF, realize_andF, realize_allF, realize_impF, realize_memF, realize_eqF,
        realize_omT, realize_app,
        realize_functionOn_var (show (3:ℕ) < 4 by omega) (show (2:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
        realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (1:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega),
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
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq, Matrix.cons_val_zero]
      refine exists_congr fun n => and_congr_right fun _ => exists_congr fun f => ?_
      simp only [and_imp, and_assoc])
  exact ⟨F, fun S => (hF S).trans (and_congr_left fun _ => ax_pow hM A S)⟩

noncomputable def finsetSet (hM : M ⊨ ZFC) (A : M) : M := (finsetSet_exists hM A).choose
lemma mem_finsetSet_iff (hM : M ⊨ ZFC) (A S : M) :
    Mem S (finsetSet hM A) ↔ IsFinset hM A S :=
  (finsetSet_exists hM A).choose_spec S

noncomputable def finset_card (hM : M ⊨ ZFC) {A : M} (S : M) : M :=
  letI := Classical.propDecidable
  if h : ∃ n : M, Mem n om ∧ ∃ f : M, BijOn_M f n S then h.choose else emp

lemma finset_card_spec (hM : M ⊨ ZFC) {A S : M} (hS : IsFinset hM A S) :
    Mem (finset_card hM (A := A) S) om ∧ ∃ f : M, BijOn_M f (finset_card hM (A := A) S) S := by
  letI := Classical.propDecidable
  unfold finset_card; rw [dif_pos hS.2]; exact hS.2.choose_spec

lemma finset_card_eq (hM : M ⊨ ZFC) {A S n : M} (hn : Mem n om)
    (hf : ∃ f : M, BijOn_M f n S) : finset_card hM (A := A) S = n := by
  letI := Classical.propDecidable
  have h : ∃ n' : M, Mem n' om ∧ ∃ f : M, BijOn_M f n' S := ⟨n, hn, hf⟩
  unfold finset_card; rw [dif_pos h]
  exact finset_card_unique hM h.choose_spec.1 hn h.choose_spec.2 hf

lemma finset_card_congr_A (hM : M ⊨ ZFC) {A B S : M} (hSA : IsFinset hM A S) :
    finset_card hM (A := A) S = finset_card hM (A := B) S := rfl

/-! ### Constructors and cardinality inequalities -/

lemma finset_emp (hM : M ⊨ ZFC) (A : M) : IsFinset hM A emp :=
  ⟨emp_sub hM A, emp, om_zero hM, emp, ⟨fun _ h => (ax_emptyset hM _ h).elim,
    fun _ h => (ax_emptyset hM _ h).elim⟩, fun _ h => (ax_emptyset hM _ h).elim⟩

lemma finset_card_emp (hM : M ⊨ ZFC) (A : M) : finset_card hM (A := A) emp = emp :=
  finset_card_eq hM (om_zero hM) ⟨emp, ⟨fun _ h => (ax_emptyset hM _ h).elim,
    fun _ h => (ax_emptyset hM _ h).elim⟩, fun _ h => (ax_emptyset hM _ h).elim⟩

lemma finset_eq_emp_of_card_emp (hM : M ⊨ ZFC) {A S : M} (hS : IsFinset hM A S)
    (hc : finset_card hM (A := A) S = emp) : S = emp := by
  obtain ⟨_, f, _, hsurj⟩ := finset_card_spec hM hS
  rw [hc] at hsurj
  exact (eq_emp_iff hM S).mpr fun y hy => by
    obtain ⟨i, hi, _⟩ := hsurj y hy; exact ax_emptyset hM i hi

lemma finset_sing (hM : M ⊨ ZFC) {A a : M} (ha : Mem a A) : IsFinset hM A (sing hM a) := by
  obtain ⟨f, hf, hfv⟩ := mk_fun_of_graph hM (one_M : M) (sing hM a) (eqF (varT 2) (varT 0)) ![a]
    (fun _ y => y = a) (fun x y => by
      simp [show (0:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega), snoc_eq])
    (fun _ _ => ⟨a, rfl, fun _ h => h⟩)
    (fun _ _ _ hy => (mem_sing_iff hM a _).mpr hy)
  have hff := ((mem_funSpace_iff hM _ _ f).mp hf).2
  refine ⟨fun z hz => (mem_sing_iff hM a z).mp hz ▸ ha, one_M,
    one_M_eq_succ_emp hM ▸ om_succ_mem hM (om_zero hM),
    f, ⟨hff, fun i hi j hj _ _ _ _ => ((mem_one_iff hM i).mp hi).trans ((mem_one_iff hM j).mp hj).symm⟩,
    fun y hy => ⟨emp, (mem_one_iff hM emp).mpr rfl,
      ((mem_sing_iff hM a y).mp hy).symm ▸ (hfv emp ((mem_one_iff hM emp).mpr rfl)).symm ▸
        app_val_of_funcOn hff ((mem_one_iff hM emp).mpr rfl)⟩⟩

lemma finset_card_sing (hM : M ⊨ ZFC) {A a : M} (ha : Mem a A) :
    finset_card hM (A := A) (sing hM a) = one_M := by
  obtain ⟨f, hf, hfv⟩ := mk_fun_of_graph hM (one_M : M) (sing hM a) (eqF (varT 2) (varT 0)) ![a]
    (fun _ y => y = a) (fun x y => by
      simp [show (0:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega), snoc_eq])
    (fun _ _ => ⟨a, rfl, fun _ h => h⟩)
    (fun _ _ _ hy => (mem_sing_iff hM a _).mpr hy)
  have hff := ((mem_funSpace_iff hM _ _ f).mp hf).2
  exact finset_card_eq hM (one_M_eq_succ_emp hM ▸ om_succ_mem hM (om_zero hM))
    ⟨f, ⟨hff, fun i hi j hj _ _ _ _ => ((mem_one_iff hM i).mp hi).trans ((mem_one_iff hM j).mp hj).symm⟩,
     fun y hy => ⟨emp, (mem_one_iff hM emp).mpr rfl,
       ((mem_sing_iff hM a y).mp hy).symm ▸ (hfv emp ((mem_one_iff hM emp).mpr rfl)).symm ▸
         app_val_of_funcOn hff ((mem_one_iff hM emp).mpr rfl)⟩⟩

lemma finset_insert (hM : M ⊨ ZFC) {A S a : M} (hS : IsFinset hM A S) (ha : Mem a A) :
    IsFinset hM A (binUnion hM S (sing hM a)) ∧
      (¬ Mem a S → finset_card hM (A := A) (binUnion hM S (sing hM a)) =
        succ hM (finset_card hM (A := A) S)) := by
  have hsub : Sub (binUnion hM S (sing hM a)) A := fun z hz =>
    ((mem_binUnion_iff hM S (sing hM a) z).mp hz).elim (hS.1 z) fun h => ((mem_sing_iff hM a z).mp h) ▸ ha
  by_cases ham : Mem a S
  · have he : binUnion hM S (sing hM a) = S := ax_ext hM _ S fun z => by
      rw [mem_binUnion_iff, mem_sing_iff]
      exact ⟨fun h => h.elim id (fun he => he ▸ ham), Or.inl⟩
    exact ⟨he.symm ▸ hS, fun h => (h ham).elim⟩
  · obtain ⟨hn, f, hf⟩ := finset_card_spec hM hS
    let n := finset_card hM (A := A) S
    let f' := binUnion hM (binInter hM f (prod hM n S)) (sing hM (pair n a))
    have hf_sub : ∀ i y : M, App f i y → Mem i n → Mem (pair i y) (binInter hM f (prod hM n S)) :=
      fun i y hiy hi => (mem_binInter_iff hM _ _ _).mpr
        ⟨hiy, (pair_mem_prod_iff hM n S i y).mpr ⟨hi, val_eq_of_app hf.1.1 hi hiy ▸ val_mem_cod hf.1.1 hi⟩⟩
    have hf'_fun : FuncOn f' (succ hM n) (binUnion hM S (sing hM a)) := fun i hi => by
      rcases (mem_succ_iff hM n i).mp hi with hlt | rfl
      · obtain ⟨y, hy, hiy, hyu⟩ := hf.1.1 i hlt
        refine ⟨y, (mem_binUnion_iff hM _ _ _).mpr (Or.inl hy),
          (mem_binUnion_iff hM _ _ _).mpr (Or.inl (hf_sub i y hiy hlt)), fun z hz => ?_⟩
        rcases (mem_binUnion_iff hM _ _ _).mp hz with h1 | h2
        · exact hyu z ((mem_binInter_iff hM _ _ _).mp h1).1
        · rw [mem_sing_iff] at h2
          exact (not_mem_self hM n (((ax_pair_inj hM i z n a).mp h2).1 ▸ hlt)).elim
      · refine ⟨a, (mem_binUnion_iff hM _ _ _).mpr (Or.inr ((mem_sing_iff hM a a).mpr rfl)),
          (mem_binUnion_iff hM _ _ _).mpr (Or.inr ((mem_sing_iff hM _ _).mpr rfl)), fun z hz => ?_⟩
        rcases (mem_binUnion_iff hM _ _ _).mp hz with h1 | h2
        · obtain ⟨j, _, hj, _, he⟩ := (mem_prod_iff hM n S _).mp ((mem_binInter_iff hM _ _ _).mp h1).2
          exact (not_mem_self hM n (((ax_pair_inj hM n z j _).mp he).1 ▸ hj)).elim
        · rw [mem_sing_iff] at h2; exact ((ax_pair_inj hM n z n a).mp h2).2
    have hf'_bij : BijOn_M f' (succ hM n) (binUnion hM S (sing hM a)) :=
      ⟨⟨hf'_fun, fun i₁ h1 i₂ h2 y hy hy1 hy2 => by
          rcases (mem_binUnion_iff hM _ _ _).mp hy1 with a1 | a2 <;>
          rcases (mem_binUnion_iff hM _ _ _).mp hy2 with b1 | b2
          · have h1m := ((mem_prod_iff hM n S _).mp ((mem_binInter_iff hM _ _ _).mp a1).2 |>
              fun ⟨j, _, hj, _, he⟩ => ((ax_pair_inj hM _ _ j _).mp he).1 ▸ hj)
            have h2m := ((mem_prod_iff hM n S _).mp ((mem_binInter_iff hM _ _ _).mp b1).2 |>
              fun ⟨j, _, hj, _, he⟩ => ((ax_pair_inj hM _ _ j _).mp he).1 ▸ hj)
            have hyS := ((mem_prod_iff hM n S _).mp ((mem_binInter_iff hM _ _ _).mp a1).2 |>
              fun ⟨_, z, _, hz, he⟩ => ((ax_pair_inj hM _ _ _ z).mp he).2 ▸ hz)
            exact hf.1.2 i₁ h1m i₂ h2m y hyS
              ((mem_binInter_iff hM _ _ _).mp a1).1 ((mem_binInter_iff hM _ _ _).mp b1).1
          · rw [mem_sing_iff] at b2
            obtain ⟨_, hya⟩ := (ax_pair_inj hM i₂ y n a).mp b2
            have hyS := ((mem_prod_iff hM n S _).mp ((mem_binInter_iff hM _ _ _).mp a1).2 |>
              fun ⟨_, z, _, hz, he⟩ => ((ax_pair_inj hM _ _ _ z).mp he).2 ▸ hz)
            exact (ham (hya ▸ hyS)).elim
          · rw [mem_sing_iff] at a2
            obtain ⟨_, hya⟩ := (ax_pair_inj hM i₁ y n a).mp a2
            have hyS := ((mem_prod_iff hM n S _).mp ((mem_binInter_iff hM _ _ _).mp b1).2 |>
              fun ⟨_, z, _, hz, he⟩ => ((ax_pair_inj hM _ _ _ z).mp he).2 ▸ hz)
            exact (ham (hya ▸ hyS)).elim
          · rw [mem_sing_iff] at a2 b2
            exact ((ax_pair_inj hM i₁ y n a).mp a2).1.trans ((ax_pair_inj hM i₂ y n a).mp b2).1.symm⟩,
       fun y hy => by
         rcases (mem_binUnion_iff hM S (sing hM a) y).mp hy with hyS | hya
         · obtain ⟨i, hi, hiy⟩ := hf.2 y hyS
           exact ⟨i, (mem_succ_iff hM n i).mpr (Or.inl hi),
             (mem_binUnion_iff hM _ _ _).mpr (Or.inl (hf_sub i y hiy hi))⟩
         · rw [mem_sing_iff] at hya; subst hya
           exact ⟨n, (mem_succ_iff hM n n).mpr (Or.inr rfl),
             (mem_binUnion_iff hM _ _ _).mpr (Or.inr ((mem_sing_iff hM _ _).mpr rfl))⟩⟩
    exact ⟨⟨hsub, succ hM n, om_succ_mem hM hn, f', hf'_bij⟩,
      fun _ => finset_card_eq hM (om_succ_mem hM hn) ⟨f', hf'_bij⟩⟩

lemma finset_remove (hM : M ⊨ ZFC) {A S a : M} (hS : IsFinset hM A S) (ha : Mem a S) :
    IsFinset hM A (sdiff hM S (sing hM a)) ∧
      finset_card hM (A := A) S = succ hM (finset_card hM (A := A) (sdiff hM S (sing hM a))) := by
  let S' := sdiff hM S (sing hM a)
  have hS'_sub : Sub S' A := fun z hz => hS.1 z ((mem_sdiff_iff hM S (sing hM a) z).mp hz).1
  obtain ⟨hn, f, hf⟩ := finset_card_spec hM hS
  let n := finset_card hM (A := A) S
  have hne : n ≠ emp := fun h => by
    obtain ⟨i, hi, _⟩ := hf.2 a ha; change Mem i n at hi; rw [h] at hi; exact ax_emptyset hM i hi
  obtain ⟨m, hm, hnm'⟩ := (om_zero_or_succ hM hn).resolve_left hne
  have hnm : n = succ hM m := hnm'
  obtain ⟨i₀, hi₀, hi₀a⟩ := hf.2 a ha
  have hi₀_eq : val f i₀ = a := val_eq_of_app hf.1.1 hi₀ hi₀a
  have hm_in : Mem m n := hnm.symm ▸ (mem_succ_iff hM m m).mpr (Or.inr rfl)
  let φ : Fm :=
    orF (andF (eqF (varT 3) (varT 1)) (app (varT 0) (varT 2) (varT 4)))
        (andF (notF (eqF (varT 3) (varT 1))) (app (varT 0) (varT 3) (varT 4)))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM m S' φ ![f, i₀, m]
    (fun i y => (i = i₀ ∧ App f m y) ∨ (i ≠ i₀ ∧ App f i y))
    (fun i y => by
      simp [φ, show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega), snoc_eq])
    (fun i hi => by
      have hi_n : Mem i n := hnm.symm ▸ (mem_succ_iff hM m i).mpr (Or.inl hi)
      by_cases he : i = i₀
      · refine ⟨val f m, Or.inl ⟨he, app_val_of_funcOn hf.1.1 hm_in⟩, ?_⟩
        rintro y (⟨_, hy⟩ | ⟨hne', _⟩)
        · exact (val_eq_of_app hf.1.1 hm_in hy).symm
        · exact (hne' he).elim
      · refine ⟨val f i, Or.inr ⟨he, app_val_of_funcOn hf.1.1 hi_n⟩, ?_⟩
        rintro y (⟨he', _⟩ | ⟨_, hy⟩)
        · exact (he he').elim
        · exact (val_eq_of_app hf.1.1 hi_n hy).symm)
    (fun i y hi hc => by
      rcases hc with ⟨he, hy⟩ | ⟨hne', hy⟩
      · have hmi : m ≠ i₀ := fun h => not_mem_self hM m (by rwa [he, ← h] at hi)
        have hye := val_eq_of_app hf.1.1 hm_in hy
        refine (mem_sdiff_iff hM S (sing hM a) y).mpr ⟨hye ▸ val_mem_cod hf.1.1 hm_in, ?_⟩
        rw [mem_sing_iff]; intro hya
        exact hmi (hf.1.2 m hm_in i₀ hi₀ a ha (hya ▸ hy) hi₀a)
      · have hi_n : Mem i n := hnm.symm ▸ (mem_succ_iff hM m i).mpr (Or.inl hi)
        have hye := val_eq_of_app hf.1.1 hi_n hy
        refine (mem_sdiff_iff hM S (sing hM a) y).mpr ⟨hye ▸ val_mem_cod hf.1.1 hi_n, ?_⟩
        rw [mem_sing_iff]; intro hya
        exact hne' (hf.1.2 i hi_n i₀ hi₀ a ha (hya ▸ hy) hi₀a))
  have hgf := ((mem_funSpace_iff hM m S' g).mp hg).2
  have hgbij : BijOn_M g m S' :=
    ⟨⟨hgf, fun i₁ h1 i₂ h2 y hy hy1 hy2 => by
        have hyS := ((mem_sdiff_iff hM S (sing hM a) y).mp hy).1
        have h1_n : Mem i₁ n := hnm.symm ▸ (mem_succ_iff hM m i₁).mpr (Or.inl h1)
        have h2_n : Mem i₂ n := hnm.symm ▸ (mem_succ_iff hM m i₂).mpr (Or.inl h2)
        have hv1 := (val_eq_of_app hgf h1 hy1).symm
        have hv2 := (val_eq_of_app hgf h2 hy2).symm
        rcases hgv i₁ h1 with ⟨rfl, ha1⟩ | ⟨_, ha1⟩ <;> rcases hgv i₂ h2 with ⟨rfl, ha2⟩ | ⟨_, ha2⟩
        · rfl
        · exact (not_mem_self hM m (hf.1.2 m hm_in i₂ h2_n y hyS (hv1 ▸ ha1) (hv2 ▸ ha2) ▸ h2)).elim
        · exact (not_mem_self hM m (hf.1.2 i₁ h1_n m hm_in y hyS (hv1 ▸ ha1) (hv2 ▸ ha2) ▸ h1)).elim
        · exact hf.1.2 i₁ h1_n i₂ h2_n y hyS (hv1 ▸ ha1) (hv2 ▸ ha2)⟩,
     fun y hy => by
       obtain ⟨hyS, hya⟩ := (mem_sdiff_iff hM S (sing hM a) y).mp hy
       rw [mem_sing_iff] at hya
       obtain ⟨i, hi, hiy⟩ := hf.2 y hyS
       have hne_i : i ≠ i₀ := fun he => hya ((val_eq_of_app hf.1.1 hi hiy).symm.trans (he ▸ hi₀_eq))
       have hi_copy : Mem i n := hi
       have hi_s : Mem i (succ hM m) := hnm ▸ hi
       rcases (mem_succ_iff hM m i).mp hi_s with hlt | rfl
       · refine ⟨i, hlt, ?_⟩
         rcases hgv i hlt with ⟨he, _⟩ | ⟨_, ha1⟩
         · exact (hne_i he).elim
         · have hvy : val g i = y := (val_eq_of_app hgf hlt (by
             have : val g i = val f i := by
               rcases hgv i hlt with ⟨he', _⟩ | ⟨_, h'⟩
               · exact (hne_i he').elim
               · exact (val_eq_of_app hf.1.1 hi_copy h').symm
             exact this ▸ app_val_of_funcOn hgf hlt)).symm |> fun _ => by
             rcases hgv i hlt with ⟨he', _⟩ | ⟨_, h'⟩
             · exact (hne_i he').elim
             · exact (val_eq_of_app hf.1.1 hi_copy h').symm.trans (val_eq_of_app hf.1.1 hi_copy hiy)
           have := app_val_of_funcOn hgf hlt; rwa [hvy] at this
       · have hne_i₀ : i₀ ≠ i := hne_i.symm
         have hi₀_s : Mem i₀ (succ hM i) := hnm ▸ hi₀
         have hi₀_m : Mem i₀ i := ((mem_succ_iff hM i i₀).mp hi₀_s).resolve_right hne_i₀
         refine ⟨i₀, hi₀_m, ?_⟩
         rcases hgv i₀ hi₀_m with ⟨_, ha1⟩ | ⟨hn', _⟩
         · have hvy : val g i₀ = y := (val_eq_of_app hf.1.1 hm_in ha1).symm.trans (val_eq_of_app hf.1.1 hm_in hiy)
           have := app_val_of_funcOn hgf hi₀_m; rwa [hvy] at this
         · exact (hn' rfl).elim⟩
  exact ⟨⟨hS'_sub, m, hm, g, hgbij⟩, hnm.trans (congrArg (succ hM) (finset_card_eq hM hm ⟨g, hgbij⟩).symm)⟩

/-- Every subset T of a finite set S is finite, with card T ≤ card S (via wo_has_collapse!). -/
lemma finset_sub_isFinset (hM : M ⊨ ZFC) {A S T : M} (hS : IsFinset hM A S) (hTS : Sub T S) :
    IsFinset hM A T ∧ (finset_card hM (A := A) T = finset_card hM (A := A) S ∨
      Mem (finset_card hM (A := A) T) (finset_card hM (A := A) S)) := by
  obtain ⟨g, hg⟩ := hS.2.choose_spec.2
  have _ := g; have _ := hg
  have hn := (finset_card_spec hM hS).1
  let n := finset_card hM (A := A) S
  let f := (finset_card_spec hM hS).2.choose
  have hf := (finset_card_spec hM hS).2.choose_spec
  obtain ⟨I, hI⟩ := preimage_exists hM f n S T hf.1.1
  have hIn : Sub I n := fun i hi => ((hI i).mp hi).1
  obtain ⟨m, e, hm_ord, hmn, he_bij, _⟩ := ord_subset_collapse hM (ord_mem_isOrd hM (om_isOrd hM) hn) hIn
  have hm_om : Mem m om := hmn.elim (fun he => he ▸ hn) (ord_trans (om_isOrd hM) hn m)
  let g := binInter hM (binInter hM f (prod hM n S)) (prod hM I T)
  have hgbij : BijOn_M g I T :=
    ⟨⟨fun i hi => by
        obtain ⟨hi_n, hfi⟩ := (hI i).mp hi
        refine ⟨val f i, hfi, (mem_binInter_iff hM _ _ _).mpr
          ⟨(mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn hf.1.1 hi_n,
             (pair_mem_prod_iff hM n S i _).mpr ⟨hi_n, val_mem_cod hf.1.1 hi_n⟩⟩,
           (pair_mem_prod_iff hM I T i _).mpr ⟨hi, hfi⟩⟩,
          fun y hy => (val_eq_of_app hf.1.1 hi_n ((mem_binInter_iff hM _ _ _).mp ((mem_binInter_iff hM _ _ _).mp hy).1).1).symm⟩,
      fun i₁ h1 i₂ h2 y hy hy1 hy2 =>
        hf.1.2 i₁ (hIn i₁ h1) i₂ (hIn i₂ h2) y (hTS y hy)
          ((mem_binInter_iff hM _ _ _).mp ((mem_binInter_iff hM _ _ _).mp hy1).1).1
          ((mem_binInter_iff hM _ _ _).mp ((mem_binInter_iff hM _ _ _).mp hy2).1).1⟩,
     fun y hy => by
       obtain ⟨i, hi, hiy⟩ := hf.2 y (hTS y hy)
       have hiI : Mem i I := (hI i).mpr ⟨hi, val_eq_of_app hf.1.1 hi hiy ▸ hy⟩
       exact ⟨i, hiI, (mem_binInter_iff hM _ _ _).mpr
         ⟨(mem_binInter_iff hM _ _ _).mpr ⟨hiy, (pair_mem_prod_iff hM n S i y).mpr ⟨hi, hTS y hy⟩⟩,
          (pair_mem_prod_iff hM I T i y).mpr ⟨hiI, hy⟩⟩⟩⟩
  obtain ⟨h, hh⟩ := bij_trans hM he_bij hgbij
  exact ⟨⟨sub_trans hTS hS.1, m, hm_om, h, hh⟩, by
    rw [finset_card_eq hM hm_om ⟨h, hh⟩]; exact hmn⟩

lemma finset_card_le_of_sub (hM : M ⊨ ZFC) {A S T : M} (hS : IsFinset hM A S) (hTS : Sub T S) :
    finset_card hM (A := A) T = finset_card hM (A := A) S ∨
      Mem (finset_card hM (A := A) T) (finset_card hM (A := A) S) :=
  (finset_sub_isFinset hM hS hTS).2

lemma finset_eq_of_sub_of_card_le (hM : M ⊨ ZFC) {A S T : M}
    (hS : IsFinset hM A S) (hTS : Sub T S)
    (hcard : finset_card hM (A := A) S = finset_card hM (A := A) T ∨
      Mem (finset_card hM (A := A) S) (finset_card hM (A := A) T)) : T = S := by
  by_contra hne
  have hex : ∃ a : M, Mem a S ∧ ¬ Mem a T := by
    by_contra h; push Not at h
    exact hne (ax_ext hM T S fun z => ⟨hTS z, h z⟩)
  obtain ⟨a, haS, haT⟩ := hex
  obtain ⟨hS', hcs⟩ := finset_remove hM hS haS
  have hTS' : Sub T (sdiff hM S (sing hM a)) := fun z hz =>
    (mem_sdiff_iff hM S (sing hM a) z).mpr ⟨hTS z hz, by rw [mem_sing_iff]; exact fun h => haT (h ▸ hz)⟩
  have hle := finset_card_le_of_sub hM hS' hTS'
  have hlt : Mem (finset_card hM (A := A) T) (finset_card hM (A := A) S) := by
    rw [hcs]
    rcases hle with he | h1
    · exact he ▸ (mem_succ_iff hM _ _).mpr (Or.inr rfl)
    · exact (mem_succ_iff hM _ _).mpr (Or.inl h1)
  rcases hcard with he | hgt
  · exact not_mem_self hM _ (he ▸ hlt)
  · exact not_mem_two_cycle hM _ _ ⟨hlt, hgt⟩

lemma finset_binUnion (hM : M ⊨ ZFC) {A S T : M} (hS : IsFinset hM A S) (hT : IsFinset hM A T) :
    IsFinset hM A (binUnion hM S T) := by
  obtain ⟨hn, f, hf⟩ := finset_card_spec hM hS
  obtain ⟨hm, g, hg⟩ := finset_card_spec hM hT
  let n := finset_card hM (A := A) S; let m := finset_card hM (A := A) T
  have hsum_om := omAdd_mem hM hn hm
  obtain ⟨addn, haddn, haddn_v⟩ := omAdd_fun_param hM n hn
  have haddn_f := ((mem_funSpace_iff hM om om addn).mp haddn).2
  let φ : Fm :=
    orF (andF (memF (varT 3) (varT 0)) (app (varT 1) (varT 3) (varT 4)))
        (andF (notF (memF (varT 3) (varT 0)))
          (exIn omT fun j => andF (app (varT 2) (varT j) (varT 3)) (app (varT 5) (varT j) (varT 4))))
  let φ' : Fm :=
    orF (andF (memF (varT 4) (varT 0)) (app (varT 1) (varT 4) (varT 5)))
        (andF (notF (memF (varT 4) (varT 0)))
          (exIn omT fun j => andF (app (varT 2) (varT j) (varT 4)) (app (varT 3) (varT j) (varT 5))))
  obtain ⟨h, hh, hhv⟩ := mk_fun_of_graph hM (omAdd hM n m) (binUnion hM S T) φ' ![n, f, addn, g]
    (fun i y => (Mem i n ∧ App f i y) ∨ (¬ Mem i n ∧ ∃ j : M, Mem j om ∧ App addn j i ∧ App g j y))
    (fun i y => by
      simp [φ', exIn,
        show (0:ℕ) < 7 by omega, show (1:ℕ) < 7 by omega, show (2:ℕ) < 7 by omega,
        show (3:ℕ) < 7 by omega, show (4:ℕ) < 7 by omega, show (5:ℕ) < 7 by omega,
        show (6:ℕ) < 7 by omega,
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
        snoc_eq])
    (fun i hi => by
      have hi_om := ord_trans (om_isOrd hM) hsum_om i hi
      by_cases hlt : Mem i n
      · refine ⟨val f i, Or.inl ⟨hlt, app_val_of_funcOn hf.1.1 hlt⟩, ?_⟩
        rintro y (⟨_, hy⟩ | ⟨hnl, _⟩)
        · exact (val_eq_of_app hf.1.1 hlt hy).symm
        · exact (hnl hlt).elim
      · have hle := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hn)
          (ord_mem_isOrd hM (om_isOrd hM) hi_om) hlt
        let j := omSub hM i n
        have hj_om := omSub_mem hM hi_om hn hle
        have hadd_eq : omAdd hM n j = i := omAdd_sub_cancel hM hi_om hn hle
        have hj_m : Mem j m := by
          rcases ord_trichotomy (om_isOrd hM) hj_om hm with hje | h1 | h2
          · rw [show j = m from hje] at hadd_eq; rw [← hadd_eq] at hi; exact (not_mem_self hM _ hi).elim
          · exact h1
          · exact (not_mem_self hM _ (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hsum_om) hi _
              (hadd_eq ▸ omAdd_mono_right hM hn hm hj_om h2))).elim
        have hadd_app : App addn j i := by
          have := app_val_of_funcOn haddn_f hj_om
          rwa [haddn_v j hj_om, hadd_eq] at this
        refine ⟨val g j, Or.inr ⟨hlt, j, hj_om, hadd_app, app_val_of_funcOn hg.1.1 hj_m⟩, ?_⟩
        rintro y (⟨h1, _⟩ | ⟨_, j', hj'_om, hji', hy⟩)
        · exact (hlt h1).elim
        · have hje := omAdd_left_cancel hM hn hj'_om hj_om
            ((haddn_v j' hj'_om).symm.trans ((val_eq_of_app haddn_f hj'_om hji').trans hadd_eq.symm))
          exact (val_eq_of_app hg.1.1 hj_m (by rwa [hje] at hy)).symm)
    (fun i y hi hc => by
      rcases hc with ⟨hlt, hy⟩ | ⟨_, j, hj_om, hji, hy⟩
      · exact (mem_binUnion_iff hM S T y).mpr (Or.inl (val_eq_of_app hf.1.1 hlt hy ▸ val_mem_cod hf.1.1 hlt))
      · have hadd_eq : omAdd hM n j = i := (haddn_v j hj_om).symm.trans (val_eq_of_app haddn_f hj_om hji)
        have hj_m : Mem j m := by
          rcases ord_trichotomy (om_isOrd hM) hj_om hm with hje | h1 | h2
          · rw [show j = m from hje] at hadd_eq; rw [← hadd_eq] at hi; exact (not_mem_self hM _ hi).elim
          · exact h1
          · exact (not_mem_self hM _ (ord_trans (ord_mem_isOrd hM (om_isOrd hM) hsum_om) hi _
              (hadd_eq ▸ omAdd_mono_right hM hn hm hj_om h2))).elim
        exact (mem_binUnion_iff hM S T y).mpr (Or.inr (val_eq_of_app hg.1.1 hj_m hy ▸ val_mem_cod hg.1.1 hj_m)))
  have hhf := ((mem_funSpace_iff hM _ _ h).mp hh).2
  have hsurj : ∀ y : M, Mem y (binUnion hM S T) → ∃ i : M, Mem i (omAdd hM n m) ∧ App h i y := by
    intro y hy
    rcases (mem_binUnion_iff hM S T y).mp hy with hyS | hyT
    · obtain ⟨i, hi, hiy⟩ := hf.2 y hyS
      have hio := omAdd_le_left hM hn hm i hi
      refine ⟨i, hio, ?_⟩
      rcases hhv i hio with ⟨_, hv⟩ | ⟨hnl, _⟩
      · exact ((val_eq_of_app hf.1.1 hi hv).symm.trans (val_eq_of_app hf.1.1 hi hiy)) ▸ app_val_of_funcOn hhf hio
      · exact (hnl hi).elim
    · obtain ⟨j, hj, hjy⟩ := hg.2 y hyT
      have hj_om := ord_trans (om_isOrd hM) hm j hj
      have hio := omAdd_mono_right hM hn hj_om hm hj
      refine ⟨omAdd hM n j, hio, ?_⟩
      rcases hhv (omAdd hM n j) hio with ⟨hlt, _⟩ | ⟨_, j', hj'_om, hji', hv⟩
      · exact (not_mem_self hM _ (omAdd_le_left hM hn hj_om _ hlt)).elim
      · have hje := omAdd_left_cancel hM hn hj'_om hj_om
          ((haddn_v j' hj'_om).symm.trans (val_eq_of_app haddn_f hj'_om hji'))
        exact ((val_eq_of_app hg.1.1 hj (hje ▸ hv)).symm.trans (val_eq_of_app hg.1.1 hj hjy)) ▸ app_val_of_funcOn hhf hio
  -- Extract injective indices I = {i ∈ n+m | ∀ j ∈ i, val h j ≠ val h i} and collapse!
  obtain ⟨I, hI⟩ := sep_Fm hM
    (allIn (varT 1) fun j => notF (exF fun y => andF (app (varT 0) (varT j) (varT y)) (app (varT 0) (varT 1) (varT y))))
    ![h] (omAdd hM n m)
    (fun i => ∀ j : M, Mem j i → ¬ ∃ y : M, App h j y ∧ App h i y)
    (fun i => by
      simp [allIn, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
  have hIs : Sub I (omAdd hM n m) := fun i hi => ((hI i).mp hi).1
  obtain ⟨k, e, _, hks, he_bij, _⟩ := ord_subset_collapse hM (ord_mem_isOrd hM (om_isOrd hM) hsum_om) hIs
  have hk_om : Mem k om := hks.elim (fun he => he ▸ hsum_om) (ord_trans (om_isOrd hM) hsum_om k)
  let h' := binInter hM h (prod hM I (binUnion hM S T))
  have hh'_bij : BijOn_M h' I (binUnion hM S T) :=
    ⟨⟨fun i hi => by
        have hin := hIs i hi
        exact ⟨val h i, val_mem_cod hhf hin,
          (mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn hhf hin, (pair_mem_prod_iff hM _ _ i _).mpr ⟨hi, val_mem_cod hhf hin⟩⟩,
          fun y hy => (val_eq_of_app hhf hin ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩,
      fun i₁ h1 i₂ h2 y _ hy1 hy2 => by
        have a1 := ((mem_binInter_iff hM _ _ _).mp hy1).1
        have a2 := ((mem_binInter_iff hM _ _ _).mp hy2).1
        rcases ord_trichotomy (om_isOrd hM) (ord_trans (om_isOrd hM) hsum_om i₁ (hIs i₁ h1))
            (ord_trans (om_isOrd hM) hsum_om i₂ (hIs i₂ h2)) with rfl | hlt | hgt
        · rfl
        · exact (((hI i₂).mp h2).2 i₁ hlt ⟨y, a1, a2⟩).elim
        · exact (((hI i₁).mp h1).2 i₂ hgt ⟨y, a2, a1⟩).elim⟩,
     fun y hy => by
       obtain ⟨Mset, hMset⟩ := sep_Fm hM (app (varT 0) (varT 2) (varT 1)) ![h, y] (omAdd hM n m)
         (fun i => App h i y) (fun i => by
           simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
             snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
             snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
       have hMne : Mset ≠ emp := by
         obtain ⟨i, hi, hiy⟩ := hsurj y hy
         exact fun he => ax_emptyset hM i (he ▸ (hMset i).mpr ⟨hi, hiy⟩)
       obtain ⟨i₀, hi₀, hi₀_min⟩ := ord_min hM (ord_mem_isOrd hM (om_isOrd hM) hsum_om)
         (fun z hz => ((hMset z).mp hz).1) hMne
       obtain ⟨hi₀_s, hi₀_y⟩ := (hMset i₀).mp hi₀
       have hi₀_I : Mem i₀ I := (hI i₀).mpr ⟨hi₀_s, fun j hj ⟨y', hjy', hi₀y'⟩ => by
         have hy'e := (val_eq_of_app hhf hi₀_s hi₀y').symm.trans (val_eq_of_app hhf hi₀_s hi₀_y)
         exact hi₀_min j ((hMset j).mpr ⟨ord_trans (ord_mem_isOrd hM (om_isOrd hM) hsum_om) hi₀_s j hj, hy'e ▸ hjy'⟩) hj⟩
       exact ⟨i₀, hi₀_I, (mem_binInter_iff hM _ _ _).mpr ⟨hi₀_y, (pair_mem_prod_iff hM _ _ i₀ y).mpr ⟨hi₀_I, hy⟩⟩⟩⟩
  obtain ⟨u, hu⟩ := bij_trans hM he_bij hh'_bij
  exact ⟨fun z hz => (mem_binUnion_iff hM S T z).mp hz |>.elim (hS.1 z) (hT.1 z), k, hk_om, u, hu⟩

/-- Any set-image of a finite set under a function-graph f is finite. -/
lemma finset_image_fun (hM : M ⊨ ZFC) {A B S T f : M} (hS : IsFinset hM A S)
    (hf : FuncOn f S B) (hT : ∀ y : M, Mem y T ↔ ∃ x : M, Mem x S ∧ App f x y) :
    IsFinset hM B T := by
  obtain ⟨hn, g, hg⟩ := finset_card_spec hM hS
  let n := finset_card hM (A := A) S
  obtain ⟨h, hh, hhv⟩ := comp_exists hM hg.1.1 hf
  have hhf := ((mem_funSpace_iff hM n B h).mp hh).2
  -- Deduplicate using I = {i ∈ n | ∀ j ∈ i, val h j ≠ val h i}!
  obtain ⟨I, hI⟩ := sep_Fm hM
    (allIn (varT 1) fun j => notF (exF fun y => andF (app (varT 0) (varT j) (varT y)) (app (varT 0) (varT 1) (varT y))))
    ![h] n (fun i => ∀ j : M, Mem j i → ¬ ∃ y : M, App h j y ∧ App h i y)
    (fun i => by
      simp [allIn, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
  have hIn : Sub I n := fun i hi => ((hI i).mp hi).1
  obtain ⟨k, e, _, hkn, he_bij, _⟩ := ord_subset_collapse hM (ord_mem_isOrd hM (om_isOrd hM) hn) hIn
  have hk_om : Mem k om := hkn.elim (fun he => he ▸ hn) (ord_trans (om_isOrd hM) hn k)
  let h' := binInter hM h (prod hM I T)
  have hh'_bij : BijOn_M h' I T :=
    ⟨⟨fun i hi => by
        have hin := hIn i hi
        have hval_T : Mem (val h i) T := (hT _).mpr ⟨val g i, val_mem_cod hg.1.1 hin,
          (hhv i hin) ▸ app_val_of_funcOn hf (val_mem_cod hg.1.1 hin)⟩
        exact ⟨val h i, hval_T,
          (mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn hhf hin, (pair_mem_prod_iff hM I T i _).mpr ⟨hi, hval_T⟩⟩,
          fun y hy => (val_eq_of_app hhf hin ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩,
      fun i₁ h1 i₂ h2 y _ hy1 hy2 => by
        have a1 := ((mem_binInter_iff hM _ _ _).mp hy1).1
        have a2 := ((mem_binInter_iff hM _ _ _).mp hy2).1
        rcases ord_trichotomy (om_isOrd hM) (ord_trans (om_isOrd hM) hn i₁ (hIn i₁ h1))
            (ord_trans (om_isOrd hM) hn i₂ (hIn i₂ h2)) with rfl | hlt | hgt
        · rfl
        · exact (((hI i₂).mp h2).2 i₁ hlt ⟨y, a1, a2⟩).elim
        · exact (((hI i₁).mp h1).2 i₂ hgt ⟨y, a2, a1⟩).elim⟩,
     fun y hy => by
       obtain ⟨Mset, hMset⟩ := sep_Fm hM (app (varT 0) (varT 2) (varT 1)) ![h, y] n
         (fun i => App h i y) (fun i => by
           simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
             snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
             snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
       have hMne : Mset ≠ emp := by
         obtain ⟨x, hxS, hxy⟩ := (hT y).mp hy
         obtain ⟨i, hi, hig⟩ := hg.2 x hxS
         have hih : App h i y := ((hhv i hi).trans (val_eq_of_app hg.1.1 hi hig ▸ val_eq_of_app hf hxS hxy)) ▸
           app_val_of_funcOn hhf hi
         exact fun he => ax_emptyset hM i (he ▸ (hMset i).mpr ⟨hi, hih⟩)
       obtain ⟨i₀, hi₀, hi₀_min⟩ := ord_min hM (ord_mem_isOrd hM (om_isOrd hM) hn)
         (fun z hz => ((hMset z).mp hz).1) hMne
       obtain ⟨hi₀_n, hi₀_y⟩ := (hMset i₀).mp hi₀
       have hi₀_I : Mem i₀ I := (hI i₀).mpr ⟨hi₀_n, fun j hj ⟨y', hjy', hi₀y'⟩ => by
         have hy'e := (val_eq_of_app hhf hi₀_n hi₀y').symm.trans (val_eq_of_app hhf hi₀_n hi₀_y)
         exact hi₀_min j ((hMset j).mpr ⟨ord_trans (ord_mem_isOrd hM (om_isOrd hM) hn) hi₀_n j hj, hy'e ▸ hjy'⟩) hj⟩
       exact ⟨i₀, hi₀_I, (mem_binInter_iff hM _ _ _).mpr ⟨hi₀_y, (pair_mem_prod_iff hM I T i₀ y).mpr ⟨hi₀_I, hy⟩⟩⟩⟩
  obtain ⟨u, hu⟩ := bij_trans hM he_bij hh'_bij
  exact ⟨fun y hy => by
    obtain ⟨x, hx, hxy⟩ := (hT y).mp hy
    exact val_eq_of_app hf hx hxy ▸ val_mem_cod hf hx, k, hk_om, u, hu⟩

/-- Maximum element of any nonempty finite subset of an ordinal α. -/
lemma finset_nonempty_max (hM : M ⊨ ZFC) {α S : M} (hα : IsOrd α)
    (hS : IsFinset hM α S) (hne : S ≠ emp) :
    ∃ m : M, Mem m S ∧ ∀ v : M, Mem v S → v = m ∨ Mem v m := by
  let hasMaxFm : Fm := allF fun f =>
    impF (andF (notF (eqF (varT 0) empT)) (functionOn (varT f) (varT 0) (varT 1)))
      (exIn (varT 0) fun i => exIn (varT 1) fun m =>
        andF (app (varT f) (varT i) (varT m))
          (allIn (varT 0) fun j => allIn (varT 1) fun v =>
            impF (app (varT f) (varT j) (varT v)) (orF (eqF (varT v) (varT m)) (memF (varT v) (varT m)))))
  -- Wait: var indices! params = [α], varT 0 = α, varT 1 = n, varT 2 = f.
  let maxFm : Fm := allF fun f =>
    impF (andF (notF (eqF (varT 1) empT)) (functionOn (varT f) (varT 1) (varT 0)))
      (exIn (varT 1) fun i => exIn (varT 0) fun m =>
        andF (app (varT f) (varT i) (varT m))
          (allIn (varT 1) fun j => allIn (varT 0) fun v =>
            impF (app (varT f) (varT j) (varT v)) (orF (eqF (varT v) (varT m)) (memF (varT v) (varT m)))))
  obtain ⟨hn, f, hf⟩ := finset_card_spec hM hS
  let n := finset_card hM (A := α) S
  have hne_n : n ≠ emp := fun he => hne (finset_eq_emp_of_card_emp hM hS he)
  have hf_a : FuncOn f n α := fun i hi => by
    obtain ⟨y, hy, hiy, hyu⟩ := hf.1.1 i hi
    exact ⟨y, hS.1 y hy, hiy, hyu⟩
  have hres := om_induct_in hM maxFm ![α]
    (fun k => ∀ g : M, k ≠ emp → FuncOn g k α →
      ∃ i : M, Mem i k ∧ ∀ j : M, Mem j k → val g j = val g i ∨ Mem (val g j) (val g i))
    (fun k _ => by
      simp only [maxFm, exIn, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_allF, realize_impF, realize_andF, realize_notF, realize_eqF, realize_empT,
        realize_exF, realize_memF, realize_orF, realize_app,
        realize_functionOn_var (show (2:ℕ) < 3 by omega) (show (1:ℕ) < 3 by omega) (show (0:ℕ) < 3 by omega),
        realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (1:ℕ) < 8 by omega),
        realize_varT_lt (show (2:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
        realize_varT_lt (show (5:ℕ) < 8 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
        realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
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
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq, Matrix.cons_val_zero]
      have hα0 : (![α] : Fin 1 → M) ⟨0, by omega⟩ = α := rfl
      simp only [hα0]
      refine forall_congr' fun g => ?_
      constructor
      · intro hp hne' hg'
        obtain ⟨i, hi, m, _, him, hle⟩ := hp ⟨hne', hg'⟩
        refine ⟨i, hi, fun j hj => ?_⟩
        have h := hle j hj (val g j) (val_mem_cod hg' hj) (app_val_of_funcOn hg' hj)
        rwa [← val_eq_of_app hg' hi him] at h
      · intro hp ⟨hne', hg'⟩
        obtain ⟨i, hi, hle⟩ := hp hne' hg'
        refine ⟨i, hi, val g i, val_mem_cod hg' hi, app_val_of_funcOn hg' hi, fun j hj v _ hjv => ?_⟩
        rw [← val_eq_of_app hg' hj hjv]; exact hle j hj)
    (fun _ h => (h rfl).elim)
    (fun k _ ih g _ hg => by
      have hk_in : Mem k (succ hM k) := (mem_succ_iff hM k k).mpr (Or.inr rfl)
      by_cases hke : k = emp
      · subst hke
        exact ⟨emp, hk_in, fun j hj => Or.inl (by rw [((mem_succ_iff hM emp j).mp hj).resolve_left (ax_emptyset hM j)])⟩
      · let g' := binInter hM g (prod hM k α)
        have hg' : FuncOn g' k α := fun i hi => by
          have his := (mem_succ_iff hM k i).mpr (Or.inl hi)
          exact ⟨val g i, val_mem_cod hg his, (mem_binInter_iff hM _ _ _).mpr
            ⟨app_val_of_funcOn hg his, (pair_mem_prod_iff hM k α i _).mpr ⟨hi, val_mem_cod hg his⟩⟩,
            fun y hy => (val_eq_of_app hg his ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩
        obtain ⟨i, hi, hle⟩ := ih g' hke hg'
        have hi_eq : val g' i = val g i := (val_eq_of_app hg ((mem_succ_iff hM k i).mpr (Or.inl hi))
          ((mem_binInter_iff hM _ _ _).mp (app_val_of_funcOn hg' hi)).1).symm
        have hgi := val_mem_cod hg ((mem_succ_iff hM k i).mpr (Or.inl hi))
        have hgk := val_mem_cod hg hk_in
        rcases ord_trichotomy_all hM (ord_mem_isOrd hM hα hgi) (ord_mem_isOrd hM hα hgk) with he | h1 | h2
        · refine ⟨k, hk_in, fun j hj => ?_⟩
          rcases (mem_succ_iff hM k j).mp hj with hlt | rfl
          · have hje : val g' j = val g j := (val_eq_of_app hg ((mem_succ_iff hM k j).mpr (Or.inl hlt))
              ((mem_binInter_iff hM _ _ _).mp (app_val_of_funcOn hg' hlt)).1).symm
            have := hle j hlt; rwa [hje, hi_eq, he] at this
          · exact Or.inl rfl
        · refine ⟨k, hk_in, fun j hj => ?_⟩
          rcases (mem_succ_iff hM k j).mp hj with hlt | rfl
          · have hje : val g' j = val g j := (val_eq_of_app hg ((mem_succ_iff hM k j).mpr (Or.inl hlt))
              ((mem_binInter_iff hM _ _ _).mp (app_val_of_funcOn hg' hlt)).1).symm
            have := hle j hlt; rw [hje, hi_eq] at this
            exact Or.inr (this.elim (fun h => h ▸ h1) fun h => ord_trans (ord_mem_isOrd hM hα hgk) h1 _ h)
          · exact Or.inl rfl
        · refine ⟨i, (mem_succ_iff hM k i).mpr (Or.inl hi), fun j hj => ?_⟩
          rcases (mem_succ_iff hM k j).mp hj with hlt | rfl
          · have hje : val g' j = val g j := (val_eq_of_app hg ((mem_succ_iff hM k j).mpr (Or.inl hlt))
              ((mem_binInter_iff hM _ _ _).mp (app_val_of_funcOn hg' hlt)).1).symm
            have := hle j hlt; rwa [hje, hi_eq] at this
          · exact Or.inr h2)
    n hn f hne_n hf_a
  obtain ⟨i, hi, hle⟩ := hres
  refine ⟨val f i, val_mem_cod hf.1.1 hi, fun v hv => ?_⟩
  obtain ⟨j, hj, hjv⟩ := hf.2 v hv
  rw [← val_eq_of_app hf.1.1 hj hjv]
  exact hle j hj

/-- For any finite set D, pow D injects into some natural number k ∈ om (so ¬ Injects om (pow D)). -/
lemma finset_pow_not_inj_om (hM : M ⊨ ZFC) {A D : M} (hD : IsFinset hM A D) :
    ¬ Injects om (pow D) := by
  have hall : ∀ n : M, Mem n om → ∃ k : M, Mem k om ∧ Injects (pow n) k := by
    let φ : Fm := exIn omT fun k => exF fun pn => exF fun e =>
      andF (allF fun X => iffF (memF (varT X) (varT pn)) (subsetF (varT X) (varT 0)))
        (andF (functionOn (varT e) (varT pn) (varT k))
          (allIn (varT pn) fun X => allIn (varT pn) fun Y => allIn (varT k) fun z =>
            impF (andF (app (varT e) (varT X) (varT z)) (app (varT e) (varT Y) (varT z)))
              (eqF (varT X) (varT Y))))
    exact om_induct_in hM φ Fin.elim0 (fun n => ∃ k : M, Mem k om ∧ Injects (pow n) k)
      (fun n _ => by
        simp only [φ, exIn, allIn, subsetF, Sub, Injects, InjOn_M,
          Nat.zero_add, Nat.add_assoc, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_exF, realize_andF, realize_allF, realize_iffF, realize_impF,
          realize_memF, realize_eqF, realize_omT, realize_app,
          realize_functionOn_var (show (3:ℕ) < 4 by omega) (show (2:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega),
          realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (0:ℕ) < 7 by omega),
          realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
          realize_varT_lt (show (1:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
          realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
          realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
          realize_varT_lt (show (4:ℕ) < 5 by omega),
          realize_varT_lt (show (1:ℕ) < 6 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
          realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
          realize_varT_lt (show (5:ℕ) < 6 by omega),
          realize_varT_lt (show (1:ℕ) < 7 by omega), realize_varT_lt (show (2:ℕ) < 7 by omega),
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
          snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
          snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_eq]
        refine exists_congr fun k => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨pn, e, hpn, he, hinj⟩
          have hpne : pn = pow n := ax_ext hM pn _ fun X => (hpn X).trans (ax_pow hM n X).symm
          subst hpne
          exact ⟨e, he, fun X hX Y hY z hz h1 h2 => hinj X hX Y hY z hz ⟨h1, h2⟩⟩
        · rintro ⟨e, he, hinj⟩
          exact ⟨pow n, e, fun X => ax_pow hM n X, he,
            fun X hX Y hY z hz ⟨h1, h2⟩ => hinj X hX Y hY z hz h1 h2⟩)
      (by
        refine ⟨one_M, one_M_eq_succ_emp hM ▸ om_succ_mem hM (om_zero hM), ?_⟩
        obtain ⟨e, he, _⟩ := mk_fun_of_graph hM (pow emp) (one_M : M) (eqF (varT 1) empT) Fin.elim0
          (fun _ y => y = emp) (fun x y => by simp [show (1:ℕ) < 2 by omega]; change Fin.snoc _ _ (Fin.last 1) = emp ↔ _; rw [Fin.snoc_last])
          (fun _ _ => ⟨emp, rfl, fun _ h => h⟩) (fun _ _ _ hy => hy ▸ (mem_one_iff hM emp).mpr rfl)
        refine ⟨e, ((mem_funSpace_iff hM _ _ e).mp he).2, fun X hX Y hY _ _ _ _ =>
          ax_ext hM X Y fun z => ⟨fun hz => (ax_emptyset hM z ((ax_pow hM emp X).mp hX z hz)).elim,
            fun hz => (ax_emptyset hM z ((ax_pow hM emp Y).mp hY z hz)).elim⟩⟩)
      (fun n hn ⟨k, hk, e, he, he_inj⟩ => by
        obtain ⟨addk, haddk, haddk_v⟩ := omAdd_fun_param hM k hk
        have haddk_f := ((mem_funSpace_iff hM om om addk).mp haddk).2
        let φ' : Fm := exIn (powT (varT 0)) fun Y => exIn (varT 3) fun z =>
          andF (allF fun x => iffF (memF (varT x) (varT Y)) (andF (memF (varT x) (varT 4)) (memF (varT x) (varT 0))))
            (andF (app (varT 1) (varT Y) (varT z))
              (orF (andF (notF (memF (varT 0) (varT 4))) (eqF (varT 5) (varT z)))
                   (andF (memF (varT 0) (varT 4)) (app (varT 2) (varT z) (varT 5)))))
        obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (pow (succ hM n)) (omAdd hM k k) φ' ![n, e, addk, k]
          (fun X w => ∃ Y : M, Mem Y (pow n) ∧ ∃ z : M, Mem z k ∧
            Y = binInter hM X n ∧ App e Y z ∧
            ((¬ Mem n X ∧ w = z) ∨ (Mem n X ∧ App addk z w)))
          (fun X w => by
            simp only [φ', exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
              realize_exF, realize_andF, realize_allF, realize_iffF,
              realize_memF, realize_powT, realize_app, realize_orF, realize_notF, realize_eqF,
              realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (1:ℕ) < 8 by omega),
              realize_varT_lt (show (2:ℕ) < 8 by omega), realize_varT_lt (show (3:ℕ) < 8 by omega),
              realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
              realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
              realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (4:ℕ) < 9 by omega),
              realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
              realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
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
              snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
              snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
              snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
              snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
              snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
              snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
              snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
              snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.cons_val_two, Matrix.tail_cons]
            have h0 : (![n, e, addk, k] : Fin 4 → M) ⟨0, by omega⟩ = n := rfl
            have h1 : (![n, e, addk, k] : Fin 4 → M) ⟨1, by omega⟩ = e := rfl
            have h2 : (![n, e, addk, k] : Fin 4 → M) ⟨2, by omega⟩ = addk := rfl
            have h3 : (![n, e, addk, k] : Fin 4 → M) ⟨3, by omega⟩ = k := rfl
            simp only [h0, h1, h2, h3,
              realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
              realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega)]
            refine exists_congr fun Y => and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
            have hY_eq : ∀ Y z : M, (allF (fun x => iffF (memF (varT x) (varT 6)) (andF (memF (varT x) (varT 4)) (memF (varT x) (varT 0)))) 8).Realize Empty.elim
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![n, e, addk, k] X) w) Y) z) ↔ Y = binInter hM X n := by
              intro Y z
              simp only [realize_allF, realize_iffF, realize_memF, realize_andF,
                realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (4:ℕ) < 9 by omega),
                realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
                snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
                snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
                snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
                snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
                snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
                snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
                snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
                snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
                snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
                snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
                snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
                snoc_eq, h0]
              exact ⟨fun h => ax_ext hM Y (binInter hM X n) fun x => (h x).trans (mem_binInter_iff hM X n x).symm,
                fun h x => by rw [h, mem_binInter_iff]⟩
            exact and_congr (by
              have := hY_eq Y z
              simp only [realize_allF, realize_iffF, realize_memF, realize_andF,
                realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (4:ℕ) < 9 by omega),
                realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
                snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
                snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
                snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
                snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
                snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
                snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
                snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
                snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
                snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
                snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
                snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
                snoc_eq, h0] at this
              exact this) Iff.rfl)
          (fun X _ => by
            let Y := binInter hM X n
            have hYp : Mem Y (pow n) := (ax_pow hM n Y).mpr fun x hx => ((mem_binInter_iff hM X n x).mp hx).2
            let z := val e Y
            have hzk : Mem z k := val_mem_cod he hYp
            have hz_om := ord_trans (om_isOrd hM) hk z hzk
            by_cases hnX : Mem n X
            · refine ⟨val addk z, ⟨Y, hYp, z, hzk, rfl, app_val_of_funcOn he hYp,
                Or.inr ⟨hnX, app_val_of_funcOn haddk_f hz_om⟩⟩, ?_⟩
              rintro w ⟨Y', hY'p, z', _, rfl, hz', ⟨hnn, _⟩ | ⟨_, hzw⟩⟩
              · exact (hnn hnX).elim
              · have hze : z' = z := (val_eq_of_app he hY'p hz').symm
                exact (val_eq_of_app haddk_f hz_om (hze ▸ hzw)).symm
            · refine ⟨z, ⟨Y, hYp, z, hzk, rfl, app_val_of_funcOn he hYp, Or.inl ⟨hnX, rfl⟩⟩, ?_⟩
              rintro w ⟨Y', hY'p, z', _, rfl, hz', ⟨_, rfl⟩ | ⟨hym, _⟩⟩
              · exact (val_eq_of_app he hY'p hz').symm
              · exact (hnX hym).elim)
          (fun X w _ ⟨Y, _, z, hzk, _, _, hc⟩ => by
            have hz_om := ord_trans (om_isOrd hM) hk z hzk
            rcases hc with ⟨_, rfl⟩ | ⟨_, hzw⟩
            · exact omAdd_le_left hM hk hk w hzk
            · have he_w : omAdd hM k z = w := (haddk_v z hz_om).symm.trans (val_eq_of_app haddk_f hz_om hzw)
              exact he_w ▸ omAdd_mono_right hM hk hz_om hk hzk)
        have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
        refine ⟨omAdd hM k k, omAdd_mem hM hk hk, g, hgf, fun X1 h1 X2 h2 w _ hw1 hw2 => ?_⟩
        obtain ⟨Y1, hY1p, z1, hz1k, hY1e, hY1z, hc1⟩ := hgv X1 h1
        obtain ⟨Y2, hY2p, z2, hz2k, hY2e, hY2z, hc2⟩ := hgv X2 h2
        have h1e := val_eq_of_app hgf h1 hw1; have h2e := val_eq_of_app hgf h2 hw2
        have hY_eq : ∀ (h1e' : Mem n X1 ↔ Mem n X2), z1 = z2 → X1 = X2 := fun hiff hz => by
          have hYe := he_inj Y1 hY1p Y2 hY2p z1 hz1k hY1z (hz ▸ hY2z)
          refine ax_ext hM X1 X2 fun x => ?_
          have h1s := (ax_pow hM _ X1).mp h1 x
          have h2s := (ax_pow hM _ X2).mp h2 x
          constructor
          · intro hx1
            rcases (mem_succ_iff hM n x).mp (h1s hx1) with hlt | rfl
            · exact ((mem_binInter_iff hM X2 n x).mp (hY2e.symm ▸ hYe ▸ hY1e ▸ (mem_binInter_iff hM X1 n x).mpr ⟨hx1, hlt⟩)).1
            · exact hiff.mp hx1
          · intro hx2
            rcases (mem_succ_iff hM n x).mp (h2s hx2) with hlt | rfl
            · exact ((mem_binInter_iff hM X1 n x).mp (hY1e.symm ▸ hYe.symm ▸ hY2e ▸ (mem_binInter_iff hM X2 n x).mpr ⟨hx2, hlt⟩)).1
            · exact hiff.mpr hx2
        rcases hc1 with ⟨hn1, he1⟩ | ⟨hn1, he1⟩ <;> rcases hc2 with ⟨hn2, he2⟩ | ⟨hn2, he2⟩
        · exact hY_eq (iff_of_false hn1 hn2) (he1.symm.trans ((h1e.trans h2e.symm).trans he2))
        · have hz2_om := ord_trans (om_isOrd hM) hk z2 hz2k
          have hge : Sub k w := by rw [← h2e, ← val_eq_of_app haddk_f hz2_om he2, haddk_v z2 hz2_om]; exact omAdd_le_left hM hk hz2_om
          exact (not_mem_self hM w (hge w ((h1e.symm.trans he1).symm ▸ hz1k))).elim
        · have hz1_om := ord_trans (om_isOrd hM) hk z1 hz1k
          have hge : Sub k w := by rw [← h1e, ← val_eq_of_app haddk_f hz1_om he1, haddk_v z1 hz1_om]; exact omAdd_le_left hM hk hz1_om
          exact (not_mem_self hM w (hge w ((h2e.symm.trans he2).symm ▸ hz2k))).elim
        · have hz1_om := ord_trans (om_isOrd hM) hk z1 hz1k
          have hz2_om := ord_trans (om_isOrd hM) hk z2 hz2k
          have ha1 := (haddk_v z1 hz1_om).symm.trans ((val_eq_of_app haddk_f hz1_om he1).trans h1e)
          have ha2 := (haddk_v z2 hz2_om).symm.trans ((val_eq_of_app haddk_f hz2_om he2).trans h2e)
          exact hY_eq (iff_of_true hn1 hn2) (omAdd_left_cancel hM hk hz1_om hz2_om (ha1.trans ha2.symm)))
  intro hinj
  obtain ⟨hn, f, hf⟩ := finset_card_spec hM hD
  obtain ⟨k, hk, he⟩ := hall _ hn
  -- Inject pow D into pow (card D) via f⁻¹ image.
  obtain ⟨fi, hfi⟩ := bij_symm hM hf
  let φ : Fm := allF fun i => iffF (memF (varT i) (varT 2))
    (exIn (varT 1) fun x => andF (app (varT 0) (varT x) (varT i)) (memF (varT x) (varT 1)))
  -- Wait: varT 0 = fi, varT 1 = X (subset of D), varT 2 = Y (subset of n).
  let φ' : Fm := allF fun i => iffF (memF (varT i) (varT 2))
    (exF fun x => andF (memF (varT x) (varT 1)) (app (varT 0) (varT x) (varT i)))
  obtain ⟨p, hp, hpv⟩ := mk_fun_of_graph hM (pow D) (pow (finset_card hM (A := A) D)) φ' ![fi]
    (fun X Y => ∀ i : M, Mem i Y ↔ ∃ x : M, Mem x X ∧ App fi x i)
    (fun X Y => by
      simp [φ', show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega,
        show (2:ℕ) < 4 by omega, show (3:ℕ) < 4 by omega,
        show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega), snoc_eq])
    (fun X hX => by
      obtain ⟨Y, hY⟩ := image_exists hM hfi.1.1 X ((ax_pow hM D X).mp hX)
      have hY' : ∀ i : M, Mem i Y ↔ ∃ x : M, Mem x X ∧ App fi x i := fun i =>
        (hY i).trans (exists_congr fun x => and_congr_right fun hx => by
          have hxD := (ax_pow hM D X).mp hX x hx
          exact ⟨fun h => h ▸ app_val_of_funcOn hfi.1.1 hxD, fun h => val_eq_of_app hfi.1.1 hxD h⟩)
      exact ⟨Y, hY', fun Y' hY'' => ax_ext hM Y' Y fun i => (hY'' i).trans (hY' i).symm⟩)
    (fun X Y hX hY => (ax_pow hM _ Y).mpr fun i hi => by
      obtain ⟨x, hx, hxi⟩ := (hY i).mp hi
      exact val_eq_of_app hfi.1.1 ((ax_pow hM D X).mp hX x hx) hxi ▸ val_mem_cod hfi.1.1 ((ax_pow hM D X).mp hX x hx))
  have hpf := ((mem_funSpace_iff hM _ _ p).mp hp).2
  have hp_inj : InjOn_M p (pow D) (pow (finset_card hM (A := A) D)) :=
    ⟨hpf, fun X1 h1 X2 h2 Y _ h1Y h2Y => by
      have e1 := val_eq_of_app hpf h1 h1Y ▸ hpv X1 h1
      have e2 := val_eq_of_app hpf h2 h2Y ▸ hpv X2 h2
      refine ax_ext hM X1 X2 fun x => ⟨fun hx1 => ?_, fun hx2 => ?_⟩
      · have hxD := (ax_pow hM D X1).mp h1 x hx1
        have hiY := (e1 (val fi x)).mpr ⟨x, hx1, app_val_of_funcOn hfi.1.1 hxD⟩
        obtain ⟨x', hx'2, hx'i⟩ := (e2 (val fi x)).mp hiY
        have hxx := hfi.1.2 x' ((ax_pow hM D X2).mp h2 x' hx'2) x hxD (val fi x) (val_mem_cod hfi.1.1 hxD)
          hx'i (app_val_of_funcOn hfi.1.1 hxD)
        exact hxx ▸ hx'2
      · have hxD := (ax_pow hM D X2).mp h2 x hx2
        have hiY := (e2 (val fi x)).mpr ⟨x, hx2, app_val_of_funcOn hfi.1.1 hxD⟩
        obtain ⟨x', hx'1, hx'i⟩ := (e1 (val fi x)).mp hiY
        have hxx := hfi.1.2 x' ((ax_pow hM D X1).mp h1 x' hx'1) x hxD (val fi x) (val_mem_cod hfi.1.1 hxD)
          hx'i (app_val_of_funcOn hfi.1.1 hxD)
        exact hxx ▸ hx'1⟩
  obtain ⟨hcomp, hcomp_inj⟩ := inj_trans (inj_trans hinj.choose_spec hp_inj hM).choose_spec he.choose_spec hM
  exact om_not_inj_fin hM hk ⟨hcomp, hcomp_inj⟩

/-! ### Word-to-finset and countability of finite subsets -/

lemma toFinset_exists (hM : M ⊨ ZFC) {A w : M} (hw : Mem w (wordsSet hM A)) :
    ∃ S : M, IsFinset hM A S ∧ ∀ a : M, Mem a S ↔ wmem hM (A := A) a w := by
  obtain ⟨hn, hf, _⟩ := isWord_of_mem hM hw
  have hff := ((mem_funSpace_iff hM _ A _).mp hf).2
  obtain ⟨S, hS⟩ := ran_exists hM (wfn hM (A := A) w) (wlen hM (A := A) w) A hff
  obtain ⟨id_l, hid_l⟩ := bij_refl hM (wlen hM (A := A) w)
  have hfin : IsFinset hM A S :=
    finset_image_fun hM ⟨fun x hx => hx, wlen hM (A := A) w, hn, id_l, hid_l⟩ hff hS
  exact ⟨S, hfin, fun a => (hS a).trans (exists_congr fun i => and_congr_right fun hi =>
    ⟨fun h => val_eq_of_app hff hi h, fun h => h ▸ app_val_of_funcOn hff hi⟩)⟩

noncomputable def toFinset_word (hM : M ⊨ ZFC) {A : M} (w : M) : M :=
  letI := Classical.propDecidable
  if h : Mem w (wordsSet hM A) then (toFinset_exists hM h).choose else emp

lemma toFinset_isFinset (hM : M ⊨ ZFC) {A w : M} (hw : Mem w (wordsSet hM A)) :
    IsFinset hM A (toFinset_word hM (A := A) w) := by
  letI := Classical.propDecidable
  unfold toFinset_word; rw [dif_pos hw]
  exact (toFinset_exists hM hw).choose_spec.1

lemma mem_toFinset_iff (hM : M ⊨ ZFC) {A w a : M} (hw : Mem w (wordsSet hM A)) :
    Mem a (toFinset_word hM (A := A) w) ↔ wmem hM (A := A) a w := by
  letI := Classical.propDecidable
  unfold toFinset_word; rw [dif_pos hw]
  exact (toFinset_exists hM hw).choose_spec.2 a

lemma toFinset_append (hM : M ⊨ ZFC) {A w₁ w₂ : M}
    (h1 : Mem w₁ (wordsSet hM A)) (h2 : Mem w₂ (wordsSet hM A)) :
    toFinset_word hM (A := A) (appendWord hM (A := A) w₁ w₂) =
      binUnion hM (toFinset_word hM (A := A) w₁) (toFinset_word hM (A := A) w₂) := by
  have h12 := appendWord_mem hM h1 h2
  have hn1 := (isWord_of_mem hM h1).1
  have hn2 := (isWord_of_mem hM h2).1
  refine ax_ext hM _ _ fun a => ?_
  rw [mem_toFinset_iff hM h12, mem_binUnion_iff, mem_toFinset_iff hM h1, mem_toFinset_iff hM h2]
  constructor
  · rintro ⟨i, hi, hia⟩
    rw [wlen_append hM h1 h2] at hi
    have hi_om := ord_trans (om_isOrd hM) (omAdd_mem hM hn1 hn2) i hi
    by_cases hi1 : Mem i (wlen hM (A := A) w₁)
    · exact Or.inl ⟨i, hi1, (wfn_append_left hM h1 h2 hi1).symm.trans hia⟩
    · have hle := ord_mem_le_of_not_mem hM (ord_mem_isOrd hM (om_isOrd hM) hn1)
        (ord_mem_isOrd hM (om_isOrd hM) hi_om) hi1
      let j := omSub hM i (wlen hM (A := A) w₁)
      have hj_om := omSub_mem hM hi_om hn1 hle
      have hij : omAdd hM (wlen hM (A := A) w₁) j = i := omAdd_sub_cancel hM hi_om hn1 hle
      have hj2 : Mem j (wlen hM (A := A) w₂) := by
        rcases ord_trichotomy (om_isOrd hM) hj_om hn2 with hje | hlt | hgt
        · have : omAdd hM (wlen hM (A := A) w₁) (wlen hM (A := A) w₂) = i :=
            (show j = wlen hM (A := A) w₂ from hje) ▸ hij
          rw [← this] at hi; exact (not_mem_self hM _ hi).elim
        · exact hlt
        · exact (not_mem_self hM _ (ord_trans (ord_mem_isOrd hM (om_isOrd hM) (omAdd_mem hM hn1 hn2))
            hi _ (hij ▸ omAdd_mono_right hM hn1 hn2 hj_om hgt))).elim
      exact Or.inr ⟨j, hj2, (wfn_append_right hM h1 h2 hj2).symm.trans (hij.symm ▸ hia)⟩
  · rintro (h | h)
    · exact wmem_append_left hM h1 h2 h
    · exact wmem_append_right hM h1 h2 h

lemma finsetSet_inj_words (hM : M ⊨ ZFC) (A : M) :
    Injects (finsetSet hM A) (wordsSet hM A) := by
  let W := wordsSet hM A
  obtain ⟨ch, hch, hch_spec⟩ := choice_fn hM W
  have hch_f := ((mem_funSpace_iff hM _ W ch).mp hch).2
  -- Define L-formula for wordSet(A, S, P): P = {w ∈ W | ∀ a, a ∈ S ↔ wmem a w}.
  let isWordOf (ai si wi : ℕ) : Fm :=
    exIn omT fun n => exF fun f =>
      andF (eqF (varT wi) (pairT (varT n) (varT f)))
        (andF (allIn (varT f) fun z => exIn (varT n) fun i => exIn (varT ai) fun a =>
                 eqF (varT z) (pairT (varT i) (varT a)))
              (andF (functionOn (varT f) (varT n) (varT ai))
                    (allF fun a => iffF (memF (varT a) (varT si))
                      (exIn (varT n) fun i => app (varT f) (varT i) (varT a)))))
  have hword_real : ∀ (S w : M),
      ((andF (memF (varT 3) (varT 1)) (isWordOf 0 2 3)) 4).Realize Empty.elim
        (Fin.snoc (Fin.snoc ![A, W] S) w) ↔
        Mem w W ∧ ∀ a : M, Mem a S ↔ wmem hM (A := A) a w := by
    intro S w
    have h0 : (![A, W] : Fin 2 → M) ⟨0, by omega⟩ = A := rfl
    have h1 : (![A, W] : Fin 2 → M) ⟨1, by omega⟩ = W := rfl
    simp only [isWordOf, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_memF, realize_exF, realize_eqF, realize_pairT,
      realize_omT, realize_allF, realize_iffF, realize_app,
      realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
      realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
      realize_varT_lt (show (5:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega),
      realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (4:ℕ) < 9 by omega),
      realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_eq, h0, h1, allIn, realize_allF, realize_impF,
      realize_functionOn_var (show (5:ℕ) < 6 by omega) (show (4:ℕ) < 6 by omega) (show (0:ℕ) < 6 by omega)]
    refine and_congr_right fun hw => ?_
    have hw_spec := isWord_of_mem hM hw
    have hwf := ((mem_funSpace_iff hM _ A _).mp hw_spec.2.1).2
    constructor
    · rintro ⟨n, hn, f, hwe, hsub, hf, hiff⟩ a
      have hsub' : Sub f (prod hM n A) := fun z hz => by
        obtain ⟨i, hi, b, hb, he⟩ := hsub z (by simpa [realize_varT_lt (show (6:ℕ) < 7 by omega), snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega)] using hz)
        exact (mem_prod_iff hM n A z).mpr ⟨i, b, hi, hb, he⟩
      have hfm : Mem f (funSpace hM n A) := (mem_funSpace_iff hM n A f).mpr ⟨hsub', hf⟩
      obtain ⟨rfl, rfl⟩ := isWord_unique hM hw_spec ⟨hn, hfm, hwe⟩
      exact (hiff a).trans (exists_congr fun i => and_congr_right fun hi =>
        ⟨fun h => val_eq_of_app hwf hi h, fun h => h ▸ app_val_of_funcOn hwf hi⟩)
    · intro hiff
      obtain ⟨hsub, hf⟩ := (mem_funSpace_iff hM _ A _).mp hw_spec.2.1
      refine ⟨wlen hM (A := A) w, hw_spec.1, wfn hM (A := A) w, hw_spec.2.2,
        fun z hz => by
          obtain ⟨i, b, hi, hb, he⟩ := (mem_prod_iff hM _ A z).mp (hsub z (by simpa [realize_varT_lt (show (6:ℕ) < 7 by omega), snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega)] using hz))
          exact ⟨i, hi, b, hb, he⟩,
        hf, fun a => (hiff a).trans (exists_congr fun i => and_congr_right fun hi =>
          ⟨fun h => h ▸ app_val_of_funcOn hwf hi, fun h => val_eq_of_app hwf hi h⟩)⟩
  let isFiberFm : Fm := allF fun w => iffF (memF (varT w) (varT 3))
    (andF (memF (varT w) (varT 1)) (isWordOf 0 2 w))
  have hfib_real : ∀ S P : M,
      (isFiberFm 4).Realize Empty.elim (Fin.snoc (Fin.snoc ![A, W] S) P) ↔
        ∀ w : M, Mem w P ↔ Mem w W ∧ ∀ a : M, Mem a S ↔ wmem hM (A := A) a w := by
    intro S P
    simp only [isFiberFm, realize_allF, realize_iffF, realize_memF, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega), snoc_eq]
    refine forall_congr' fun w => iff_congr Iff.rfl ?_
    have h := hword_real S w
    have heq_f : (fun z : M => z) = id := rfl
    rw [show Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ![A, W] S) P) w =
        Fin.snoc (Fin.snoc (Fin.snoc ![A, W] S) P) w from rfl]
    simp only [isWordOf, exIn, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_memF, realize_exF, realize_eqF, realize_pairT,
      realize_omT, realize_allF, realize_iffF, realize_impF, realize_app,
      realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
      realize_varT_lt (show (2:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
      realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega),
      realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
      realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega),
      realize_varT_lt (show (0:ℕ) < 10 by omega), realize_varT_lt (show (5:ℕ) < 10 by omega),
      realize_varT_lt (show (7:ℕ) < 10 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
      realize_varT_lt (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_eq, show (![A, W] : Fin 2 → M) ⟨0, by omega⟩ = A from rfl,
      show (![A, W] : Fin 2 → M) ⟨1, by omega⟩ = W from rfl,
      realize_functionOn_var (show (6:ℕ) < 7 by omega) (show (5:ℕ) < 7 by omega) (show (0:ℕ) < 7 by omega)]
    refine and_congr_right fun hw => ?_
    have hw_spec := isWord_of_mem hM hw
    have hwf := ((mem_funSpace_iff hM _ A _).mp hw_spec.2.1).2
    constructor
    · rintro ⟨n, hn, f, hwe, hsub, hf, hiff⟩ a
      have hsub' : Sub f (prod hM n A) := fun z hz => by
        obtain ⟨i, hi, b, hb, he⟩ := hsub z hz
        exact (mem_prod_iff hM n A z).mpr ⟨i, b, hi, hb, he⟩
      have hfm : Mem f (funSpace hM n A) := (mem_funSpace_iff hM n A f).mpr ⟨hsub', hf⟩
      obtain ⟨rfl, rfl⟩ := isWord_unique hM hw_spec ⟨hn, hfm, hwe⟩
      exact (hiff a).trans (exists_congr fun i => and_congr_right fun hi =>
        ⟨fun h => val_eq_of_app hwf hi h, fun h => h ▸ app_val_of_funcOn hwf hi⟩)
    · intro hiff
      obtain ⟨hsub, hf⟩ := (mem_funSpace_iff hM _ A _).mp hw_spec.2.1
      refine ⟨wlen hM (A := A) w, hw_spec.1, wfn hM (A := A) w, hw_spec.2.2,
        fun z hz => by
          obtain ⟨i, b, hi, hb, he⟩ := (mem_prod_iff hM _ A z).mp (hsub z hz)
          exact ⟨i, hi, b, hb, he⟩,
        hf, fun a => (hiff a).trans (exists_congr fun i => and_congr_right fun hi =>
          ⟨fun h => h ▸ app_val_of_funcOn hwf hi, fun h => val_eq_of_app hwf hi h⟩)⟩
  obtain ⟨fib, hfib, hfib_v⟩ := mk_fun_of_graph hM (finsetSet hM A) (pow W) isFiberFm ![A, W]
    (fun S P => ∀ w : M, Mem w P ↔ Mem w W ∧ ∀ a : M, Mem a S ↔ wmem hM (A := A) a w)
    hfib_real
    (fun S _ => by
      obtain ⟨P, hP⟩ := sep_Fm hM (andF (memF (varT 3) (varT 1)) (isWordOf 0 2 3))
        ![A, W, S] W
        (fun w => Mem w W ∧ ∀ a : M, Mem a S ↔ wmem hM (A := A) a w)
        (fun w => by
          have := hword_real S w
          have heq : Fin.snoc (α := fun _ => M) ![A, W, S] w =
              Fin.snoc (α := fun _ => M) (Fin.snoc ![A, W] S) w := by
            congr 1; funext i; fin_cases i <;> rfl
          rwa [heq])
      have hP' : ∀ w : M, Mem w P ↔ Mem w W ∧ ∀ a : M, Mem a S ↔ wmem hM (A := A) a w :=
        fun w => (hP w).trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      exact ⟨P, hP', fun P' hP'' => ax_ext hM P' P fun w => (hP'' w).trans (hP' w).symm⟩)
    (fun _ P _ hP => (ax_pow hM W P).mpr fun w hw => ((hP w).mp hw).1)
  have hfib_f := ((mem_funSpace_iff hM _ _ fib).mp hfib).2
  have hfib_ne : ∀ S : M, Mem S (finsetSet hM A) → val fib S ≠ emp := fun S hS => by
    obtain ⟨hSA, n, hn, f, hf⟩ := (mem_finsetSet_iff hM A S).mp hS
    have hfA : FuncOn f n A := fun i hi => by
      obtain ⟨a, ha, hia, hau⟩ := hf.1.1 i hi
      exact ⟨a, hSA a ha, hia, hau⟩
    obtain ⟨hfp, happ_iff, _⟩ := restrict_to_funSpace hM hfA
    let f' := binInter hM f (prod hM n A)
    have hw : IsWord hM A (pair n f') n f' := ⟨hn, hfp, rfl⟩
    have hw_m : Mem (pair n f') W := (mem_wordsSet_iff hM A _).mpr ⟨n, f', hw⟩
    refine fun he => ax_emptyset hM (pair n f') (he ▸ (hfib_v S hS _).mpr ⟨hw_m, fun a => ?_⟩)
    rw [wmem, wlen_spec hM hw, wfn_spec hM hw]
    have hff' := ((mem_funSpace_iff hM n A f').mp hfp).2
    exact ⟨fun ha => by
      obtain ⟨i, hi, hia⟩ := hf.2 a ha
      exact ⟨i, hi, val_eq_of_app hff' hi ((happ_iff i a hi).mpr hia)⟩,
     fun ⟨i, hi, hia⟩ => by
       have := (happ_iff i a hi).mp (hia ▸ app_val_of_funcOn hff' hi)
       exact val_eq_of_app hf.1.1 hi this ▸ val_mem_cod hf.1.1 hi⟩
  -- Compose ch ∘ fib!
  let fib_dom := sdiff hM (pow W) (sing hM emp)
  have hfib_to : FuncOn fib (finsetSet hM A) fib_dom := fun S hS =>
    ⟨val fib S, (mem_sdiff_iff hM _ _ _).mpr ⟨val_mem_cod hfib_f hS,
      by rw [mem_sing_iff]; exact hfib_ne S hS⟩, app_val_of_funcOn hfib_f hS,
      fun y hy => (val_eq_of_app hfib_f hS hy).symm⟩
  obtain ⟨e, he, hev⟩ := comp_exists hM hfib_to hch_f
  have hef := ((mem_funSpace_iff hM _ W e).mp he).2
  refine ⟨e, hef, fun S₁ h1 S₂ h2 w _ h1w h2w => ?_⟩
  have hP1 := hch_spec (val fib S₁) (val_mem_cod hfib_f h1) (hfib_ne S₁ h1)
  have hP2 := hch_spec (val fib S₂) (val_mem_cod hfib_f h2) (hfib_ne S₂ h2)
  have hw1 : val e S₁ = w := val_eq_of_app hef h1 h1w
  have hw2 : val e S₂ = w := val_eq_of_app hef h2 h2w
  have hiff1 := ((hfib_v S₁ h1 w).mp ((hev S₁ h1).symm.trans hw1 ▸ hP1)).2
  have hiff2 := ((hfib_v S₂ h2 w).mp ((hev S₂ h2).symm.trans hw2 ▸ hP2)).2
  exact ax_ext hM S₁ S₂ fun a => (hiff1 a).trans (hiff2 a).symm

lemma countable_finset_of_countable (hM : M ⊨ ZFC) {A : M} (hA : Countable_M A) :
    Countable_M (finsetSet hM A) :=
  countable_of_inj hM (finsetSet_inj_words hM A) (countable_words hM hA)

/-! ### Parity in M via two_M = {emp, one_M} -/

lemma flipFun_exists (hM : M ⊨ ZFC) :
    ∃ fl : M, FuncOn fl (two_M hM) (two_M hM) ∧
      val fl emp = one_M ∧ val fl one_M = emp := by
  let φ : Fm := orF (andF (eqF (varT 0) empT) (eqF (varT 1) (powT empT)))
                    (andF (eqF (varT 0) (powT empT)) (eqF (varT 1) empT))
  obtain ⟨fl, hfl, hflv⟩ := mk_fun_of_graph hM (two_M hM) (two_M hM) φ Fin.elim0
    (fun x y => (x = emp ∧ y = one_M) ∨ (x = one_M ∧ y = emp))
    (fun x y => by
      simp only [φ, realize_orF, realize_andF, realize_eqF, realize_empT, realize_powT,
        realize_varT_lt (show (0:ℕ) < 2 by omega), realize_varT_lt (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega), snoc_eq, one_M])
    (fun x hx => by
      rcases (mem_two_iff hM x).mp hx with rfl | rfl
      · refine ⟨one_M, Or.inl ⟨rfl, rfl⟩, fun y hy => hy.elim (fun h => h.2) (fun h => (one_ne_emp hM h.1.symm).elim)⟩
      · refine ⟨emp, Or.inr ⟨rfl, rfl⟩, fun y hy => hy.elim (fun h => (one_ne_emp hM h.1).elim) (fun h => h.2)⟩)
    (fun _ y _ hc => hc.elim (fun h => h.2 ▸ (mem_two_iff hM _).mpr (Or.inr rfl))
      (fun h => h.2 ▸ (mem_two_iff hM _).mpr (Or.inl rfl)))
  have hflf := ((mem_funSpace_iff hM _ _ fl).mp hfl).2
  refine ⟨fl, hflf, ?_, ?_⟩
  · exact (hflv emp ((mem_two_iff hM emp).mpr (Or.inl rfl))).elim (fun h => h.2) (fun h => (one_ne_emp hM h.1.symm).elim)
  · exact (hflv one_M ((mem_two_iff hM one_M).mpr (Or.inr rfl))).elim (fun h => (one_ne_emp hM h.1).elim) (fun h => h.2)

lemma isEvenFun_exists (hM : M ⊨ ZFC) :
    ∃ ev : M, Mem ev (funSpace hM om (two_M hM)) ∧
      val ev emp = emp ∧
      ∀ k : M, Mem k om → val ev (succ hM k) ≠ val ev k := by
  obtain ⟨fl, hfl, h0, h1⟩ := flipFun_exists hM
  obtain ⟨ev, hev, hev0, hevs⟩ := natRec_exists hM (two_M hM) emp fl ((mem_two_iff hM emp).mpr (Or.inl rfl)) hfl
  have hevf := ((mem_funSpace_iff hM om (two_M hM) ev).mp hev).2
  refine ⟨ev, hev, hev0, fun k hk => ?_⟩
  rw [hevs k hk]
  rcases (mem_two_iff hM (val ev k)).mp (val_mem_cod hevf hk) with he | he
  · rw [he, h0]; exact one_ne_emp hM
  · rw [he, h1]; exact (one_ne_emp hM).symm

noncomputable def isEvenFun (hM : M ⊨ ZFC) : M := (isEvenFun_exists hM).choose
noncomputable def isEven_M (hM : M ⊨ ZFC) (k : M) : M := val (isEvenFun hM) k

lemma isEven_mem_two (hM : M ⊨ ZFC) {k : M} (hk : Mem k om) : Mem (isEven_M hM k) (two_M hM) :=
  val_mem_cod ((mem_funSpace_iff hM _ _ _).mp (isEvenFun_exists hM).choose_spec.1).2 hk

lemma isEven_succ_ne (hM : M ⊨ ZFC) {k : M} (hk : Mem k om) :
    isEven_M hM (succ hM k) ≠ isEven_M hM k :=
  (isEvenFun_exists hM).choose_spec.2.2 k hk

lemma ones_subset_exists (hM : M ⊨ ZFC) (g S : M) :
    ∃ T : M, ∀ x : M, Mem x T ↔ Mem x S ∧ App g x one_M :=
  sep_Fm hM (app (varT 0) (varT 1) (powT empT)) ![g] S
    (fun x => App g x one_M)
    (fun x => by
      simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega), snoc_eq, one_M])

noncomputable def ones_subset (hM : M ⊨ ZFC) (g S : M) : M := (ones_subset_exists hM g S).choose
lemma mem_ones_subset_iff (hM : M ⊨ ZFC) (g S x : M) :
    Mem x (ones_subset hM g S) ↔ Mem x S ∧ App g x one_M :=
  (ones_subset_exists hM g S).choose_spec x

noncomputable def parity_M (hM : M ⊨ ZFC) {A : M} (g S : M) : M :=
  isEven_M hM (finset_card hM (A := A) (ones_subset hM g S))

lemma parity_mem_two (hM : M ⊨ ZFC) {A g S : M} (hS : IsFinset hM A S) :
    Mem (parity_M hM (A := A) g S) (two_M hM) := by
  have hT := (finset_sub_isFinset hM hS fun x hx => ((mem_ones_subset_iff hM g S x).mp hx).1).1
  exact isEven_mem_two hM (finset_card_spec hM hT).1

lemma parity_congr (hM : M ⊨ ZFC) {A g₁ g₂ S : M}
    (hagree : ∀ x : M, Mem x S → (App g₁ x one_M ↔ App g₂ x one_M)) :
    parity_M hM (A := A) g₁ S = parity_M hM (A := A) g₂ S := by
  have he : ones_subset hM g₁ S = ones_subset hM g₂ S := ax_ext hM _ _ fun x => by
    rw [mem_ones_subset_iff, mem_ones_subset_iff]
    exact and_congr_right fun hx => hagree x hx
  simp only [parity_M, he]

lemma parity_flip_at (hM : M ⊨ ZFC) {A g₁ g₂ S w : M}
    (hS : IsFinset hM A S) (hw : Mem w S)
    (hagree : ∀ x : M, Mem x S → x ≠ w → (App g₁ x one_M ↔ App g₂ x one_M))
    (hflip : App g₁ w one_M ↔ ¬ App g₂ w one_M) :
    parity_M hM (A := A) g₁ S ≠ parity_M hM (A := A) g₂ S := by
  let T₁ := ones_subset hM g₁ S; let T₂ := ones_subset hM g₂ S
  have hT₁ := (finset_sub_isFinset hM hS fun x hx => ((mem_ones_subset_iff hM g₁ S x).mp hx).1).1
  have hT₂ := (finset_sub_isFinset hM hS fun x hx => ((mem_ones_subset_iff hM g₂ S x).mp hx).1).1
  by_cases hw2 : App g₂ w one_M
  · have hnw1 : ¬ App g₁ w one_M := fun h => (hflip.mp h) hw2
    have he : T₂ = binUnion hM T₁ (sing hM w) := ax_ext hM _ _ fun x => by
      rw [mem_binUnion_iff, mem_sing_iff, mem_ones_subset_iff, mem_ones_subset_iff]
      by_cases hxw : x = w
      · subst hxw; exact iff_of_true ⟨hw, hw2⟩ (Or.inr rfl)
      · exact ⟨fun ⟨hxS, hx2⟩ => Or.inl ⟨hxS, (hagree x hxS hxw).mpr hx2⟩,
          fun h => h.elim (fun ⟨hxS, hx1⟩ => ⟨hxS, (hagree x hxS hxw).mp hx1⟩) (fun he => (hxw he).elim)⟩
    have hnwT₁ : ¬ Mem w T₁ := fun h => hnw1 ((mem_ones_subset_iff hM g₁ S w).mp h).2
    have hc : finset_card hM (A := A) T₂ = succ hM (finset_card hM (A := A) T₁) := by
      rw [he]; exact (finset_insert hM hT₁ (hS.1 w hw)).2 hnwT₁
    simp only [parity_M]; rw [hc]; exact isEven_succ_ne hM (finset_card_spec hM hT₁).1 |>.symm
  · have hw1 : App g₁ w one_M := hflip.mpr hw2
    have he : T₁ = binUnion hM T₂ (sing hM w) := ax_ext hM _ _ fun x => by
      rw [mem_binUnion_iff, mem_sing_iff, mem_ones_subset_iff, mem_ones_subset_iff]
      by_cases hxw : x = w
      · subst hxw; exact iff_of_true ⟨hw, hw1⟩ (Or.inr rfl)
      · exact ⟨fun ⟨hxS, hx1⟩ => Or.inl ⟨hxS, (hagree x hxS hxw).mp hx1⟩,
          fun h => h.elim (fun ⟨hxS, hx2⟩ => ⟨hxS, (hagree x hxS hxw).mpr hx2⟩) (fun he => (hxw he).elim)⟩
    have hnwT₂ : ¬ Mem w T₂ := fun h => hw2 ((mem_ones_subset_iff hM g₂ S w).mp h).2
    have hc : finset_card hM (A := A) T₁ = succ hM (finset_card hM (A := A) T₂) := by
      rw [he]; exact (finset_insert hM hT₂ (hS.1 w hw)).2 hnwT₂
    simp only [parity_M]; rw [hc]; exact isEven_succ_ne hM (finset_card_spec hM hT₂).1

end Finsets

end Erdos1170V2
