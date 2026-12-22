import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCFinset

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Cardinal facts for omega_1 and omega_2, upper bounds on countable subsets of omega_1,
omega_1 * omega_1 = omega_1, Cantor-Schroder-Bernstein, CH or not-CH dichotomy,
the thin/small sigma ideal, and the ordinal target blocks for Erdos problem 1170
inside an arbitrary model M of ZFC.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Card1170
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Basic properties of omega_1 and omega_2 -/

lemma injects_succ_of_om_sub (hM : M ⊨ ZFC) {m : M} (hsub : Sub om m) :
    Injects (succ hM m) m := by
  let φ : Fm :=
    orF (andF (eqF (varT 0) (varT 1)) (eqF (varT 2) empT))
      (orF (andF (memF (varT 1) omT)
                 (allF fun z => iffF (memF (varT z) (varT 2))
                   (orF (memF (varT z) (varT 1)) (eqF (varT z) (varT 1)))))
           (andF (notF (eqF (varT 1) (varT 0))) (andF (notF (memF (varT 1) omT)) (eqF (varT 2) (varT 1)))))
  let isMap (x y : M) : Prop :=
    (x = m ∧ y = emp) ∨ (Mem x om ∧ y = succ hM x) ∨ (x ≠ m ∧ ¬ Mem x om ∧ y = x)
  obtain ⟨f, hf, hfv⟩ := mk_fun_of_graph hM (succ hM m) m φ ![m] isMap
    (fun x y => by
      simp only [φ, isMap, realize_orF, realize_andF, realize_eqF, realize_empT,
        realize_memF, realize_omT, realize_allF, realize_iffF, realize_notF,
        realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        realize_varT_lt (show (1:ℕ) < 4 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_eq, Matrix.cons_val_zero]
      exact or_congr (and_congr (eq_comm) Iff.rfl) (or_congr (and_congr_right fun _ =>
        ⟨fun h => ax_ext hM y (succ hM x) fun z => (h z).trans (mem_succ_iff hM x z).symm,
         fun h z => by rw [h, mem_succ_iff]⟩) Iff.rfl))
    (fun x _ => by
      by_cases hxm : x = m
      · refine ⟨emp, Or.inl ⟨hxm, rfl⟩, ?_⟩
        rintro y (⟨_, rfl⟩ | ⟨hxo, _⟩ | ⟨hne, _⟩)
        · rfl
        · exact (not_mem_self hM m (hsub m (hxm ▸ hxo))).elim
        · exact (hne hxm).elim
      · by_cases hxo : Mem x om
        · refine ⟨succ hM x, Or.inr (Or.inl ⟨hxo, rfl⟩), ?_⟩
          rintro y (⟨he, _⟩ | ⟨_, rfl⟩ | ⟨_, hno, _⟩)
          · exact (hxm he).elim
          · rfl
          · exact (hno hxo).elim
        · refine ⟨x, Or.inr (Or.inr ⟨hxm, hxo, rfl⟩), ?_⟩
          rintro y (⟨he, _⟩ | ⟨ho, _⟩ | ⟨_, _, rfl⟩)
          · exact (hxm he).elim
          · exact (hxo ho).elim
          · rfl)
    (fun x y hx hc => by
      rcases hc with ⟨_, rfl⟩ | ⟨hxo, rfl⟩ | ⟨hxm, _, rfl⟩
      · exact hsub emp (om_zero hM)
      · exact hsub (succ hM x) (om_succ_mem hM hxo)
      · exact ((mem_succ_iff hM m y).mp hx).resolve_right hxm)
  have hff := ((mem_funSpace_iff hM _ _ f).mp hf).2
  refine ⟨f, hff, fun i hi j hj y _ h1 h2 => ?_⟩
  have c1 := (val_eq_of_app hff hi h1).symm ▸ hfv i hi
  have c2 := (val_eq_of_app hff hj h2).symm ▸ hfv j hj
  rcases c1 with ⟨rfl, hy1⟩ | ⟨hi_o, hy1⟩ | ⟨hi_m, hi_no, hy1⟩ <;>
  rcases c2 with ⟨rfl, hy2⟩ | ⟨hj_o, hy2⟩ | ⟨hj_m, hj_no, hy2⟩
  · rfl
  · exact (succ_ne_emp hM j (hy2.symm.trans hy1)).elim
  · exact (hj_no (hy2.symm.trans hy1 ▸ om_zero hM)).elim
  · exact (succ_ne_emp hM i (hy1.symm.trans hy2)).elim
  · exact succ_inj hM (ord_mem_isOrd hM (om_isOrd hM) hi_o) (ord_mem_isOrd hM (om_isOrd hM) hj_o) (hy1.symm.trans hy2)
  · exact (hj_no (hy2.symm.trans hy1 ▸ om_succ_mem hM hi_o)).elim
  · exact (hi_no (hy1.symm.trans hy2 ▸ om_zero hM)).elim
  · exact (hi_no (hy1.symm.trans hy2 ▸ om_succ_mem hM hj_o)).elim
  · exact hy1.symm.trans hy2

lemma om_lt_ω₁ (hM : M ⊨ ZFC) {ω₁ : M} (hω₁ : IsHartogs om ω₁) : Mem om ω₁ := by
  rcases ord_trichotomy_all hM (om_isOrd hM) hω₁.1 with he | hlt | hgt
  · exact (hω₁.2.1 (he ▸ injects_refl hM om)).elim
  · exact hlt
  · exact (hω₁.2.1 (injects_of_sub hM (ord_trans (om_isOrd hM) hgt))).elim

lemma ω₁_isLimit (hM : M ⊨ ZFC) {ω₁ : M} (hω₁ : IsHartogs om ω₁)
    {m : M} (hm : Mem m ω₁) : Mem (succ hM m) ω₁ := by
  have hm_ord := ord_mem_isOrd hM hω₁.1 hm
  have hsm_ord := ord_succ hM hm_ord
  rcases ord_trichotomy_all hM hsm_ord hω₁.1 with he | hlt | hgt
  · exfalso
    have hinj_m : Injects m om := hω₁.2.2 m hm
    by_cases ho : Mem m om
    · exact hω₁.2.1 (he ▸ injects_of_sub hM (ord_trans (om_isOrd hM) (om_succ_mem hM ho)))
    · have hsub : Sub om m :=
        (ord_trichotomy_all hM (om_isOrd hM) hm_ord).elim (fun h => h ▸ sub_refl om)
          fun h => h.elim (ord_trans hm_ord) fun h' => (ho h').elim
      exact hω₁.2.1 (he ▸ inj_trans (injects_succ_of_om_sub hM hsub).choose_spec hinj_m.choose_spec hM)
  · exact hlt
  · exfalso
    have h1 : m = ω₁ ∨ Mem ω₁ m := by
      rcases (mem_succ_iff hM m ω₁).mp hgt with h | h
      · exact Or.inr h
      · exact Or.inl h.symm
    exact h1.elim (fun h => not_mem_self hM ω₁ (h ▸ hm)) (fun h => not_mem_two_cycle hM m ω₁ ⟨hm, h⟩)

lemma ω₁_lt_ω₂ (hM : M ⊨ ZFC) {ω₁ ω₂ : M} (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂) :
    Mem ω₁ ω₂ := by
  rcases ord_trichotomy_all hM hω₁.1 hω₂.1 with he | hlt | hgt
  · exact (hω₂.2.1 (he ▸ injects_refl hM ω₁)).elim
  · exact hlt
  · exact (hω₂.2.1 (injects_of_sub hM (ord_trans hω₁.1 hgt))).elim

lemma ω₂_isLimit (hM : M ⊨ ZFC) {ω₁ ω₂ : M} (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    {m : M} (hm : Mem m ω₂) : Mem (succ hM m) ω₂ := by
  have hm_ord := ord_mem_isOrd hM hω₂.1 hm
  have hsm_ord := ord_succ hM hm_ord
  rcases ord_trichotomy_all hM hsm_ord hω₂.1 with he | hlt | hgt
  · exfalso
    have hinj_m : Injects m ω₁ := hω₂.2.2 m hm
    by_cases ho : Mem m ω₁
    · exact hω₂.2.1 (he ▸ injects_of_sub hM (ord_trans hω₁.1 (ω₁_isLimit hM hω₁ ho)))
    · have hsub : Sub om m := sub_trans (ord_trans hω₁.1 (om_lt_ω₁ hM hω₁))
        ((ord_trichotomy_all hM hω₁.1 hm_ord).elim (fun h => h ▸ sub_refl ω₁)
          fun h => h.elim (ord_trans hm_ord) fun h' => (ho h').elim)
      exact hω₂.2.1 (he ▸ inj_trans (injects_succ_of_om_sub hM hsub).choose_spec hinj_m.choose_spec hM)
  · exact hlt
  · exfalso
    have h1 : m = ω₂ ∨ Mem ω₂ m := ((mem_succ_iff hM m ω₂).mp hgt).elim Or.inr (fun h => Or.inl h.symm)
    exact h1.elim (fun h => not_mem_self hM ω₂ (h ▸ hm)) (fun h => not_mem_two_cycle hM m ω₂ ⟨hm, h⟩)

lemma countable_Iio_ω₁ (hM : M ⊨ ZFC) {ω₁ y : M} (hω₁ : IsHartogs om ω₁) (hy : Mem y ω₁) :
    Countable_M y := hω₁.2.2 y hy

lemma countable_Iic_ω₁ (hM : M ⊨ ZFC) {ω₁ y : M} (hω₁ : IsHartogs om ω₁) (hy : Mem y ω₁) :
    Countable_M (succ hM y) := hω₁.2.2 (succ hM y) (ω₁_isLimit hM hω₁ hy)

/-- Any countable family of ordinals below ω₁ has a strict upper bound in ω₁. -/
theorem upper_bound_ω₁ (hM : M ⊨ ZFC) {ω₁ I f : M} (hω₁ : IsHartogs om ω₁)
    (hI : Countable_M I) (hf : FuncOn f I ω₁) :
    ∃ b : M, Mem b ω₁ ∧ ∀ i : M, Mem i I → Mem (val f i) b := by
  let φ : Fm := exF fun y => andF (app (varT 0) (varT 1) (varT y))
    (allF fun z => iffF (memF (varT z) (varT 2)) (orF (memF (varT z) (varT y)) (eqF (varT z) (varT y))))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM I (pow ω₁) φ ![f]
    (fun i S => ∃ y : M, App f i y ∧ S = succ hM y)
    (fun i S => by
      simp [φ, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega), snoc_eq]
      exact exists_congr fun y => and_congr_right fun _ =>
        ⟨fun h => ax_ext hM S (succ hM y) fun z => (h z).trans (mem_succ_iff hM y z).symm,
         fun h z => by rw [h, mem_succ_iff]⟩)
    (fun i hi => ⟨succ hM (val f i), ⟨val f i, app_val_of_funcOn hf hi, rfl⟩,
      fun S ⟨y, hiy, hS⟩ => hS ▸ congrArg (succ hM) (val_eq_of_app hf hi hiy).symm⟩)
    (fun i S hi ⟨y, hiy, hS⟩ => (ax_pow hM ω₁ S).mpr fun z hz =>
      ord_trans hω₁.1 (ω₁_isLimit hM hω₁ (val_eq_of_app hf hi hiy ▸ val_mem_cod hf hi)) z (hS ▸ hz))
  have hgf := ((mem_funSpace_iff hM I (pow ω₁) g).mp hg).2
  have hg_eq : ∀ i : M, Mem i I → val g i = succ hM (val f i) := fun i hi => by
    obtain ⟨y, hiy, hS⟩ := hgv i hi
    rwa [← val_eq_of_app hf hi hiy] at hS
  obtain ⟨U, hU⟩ := iUnion_fun_exists hM I (pow ω₁) g hgf
  have hU_sub : Sub U ω₁ := fun z hz => by
    obtain ⟨i, hi, hzi⟩ := (hU z).mp hz
    rw [hg_eq i hi] at hzi
    exact ord_trans hω₁.1 (ω₁_isLimit hM hω₁ (val_mem_cod hf hi)) z hzi
  have hU_ord : IsOrd U :=
    ⟨⟨fun y hy z hz => (ord_trichotomy_all hM (ord_mem_isOrd hM hω₁.1 (hU_sub y hy))
        (ord_mem_isOrd hM hω₁.1 (hU_sub z hz))).elim (fun h => Or.inl (Or.inl h))
        (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr),
      fun y hy hne => ord_min hM hω₁.1 (sub_trans hy hU_sub) hne⟩,
     fun a ha z hz => by
       obtain ⟨i, hi, hai⟩ := (hU a).mp ha
       rw [hg_eq i hi] at hai
       have hzi : Mem z (succ hM (val f i)) :=
         ord_trans (ord_succ hM (ord_mem_isOrd hM hω₁.1 (val_mem_cod hf hi))) hai z hz
       exact (hU z).mpr ⟨i, hi, hg_eq i hi ▸ hzi⟩⟩
  have hU_cnt : Countable_M U := countable_iUnion hM hI hgf hU fun i hi => by
    rw [hg_eq i hi]; exact countable_Iic_ω₁ hM hω₁ (val_mem_cod hf hi)
  have hU_lt : Mem U ω₁ := by
    rcases ord_trichotomy_all hM hU_ord hω₁.1 with rfl | hlt | hgt
    · exact (hω₁.2.1 hU_cnt).elim
    · exact hlt
    · exact (hω₁.2.1 (countable_of_sub hM (ord_trans hU_ord hgt) hU_cnt)).elim
  exact ⟨U, hU_lt, fun i hi => (hU (val f i)).mpr ⟨i, hi, hg_eq i hi ▸ (mem_succ_iff hM _ _).mpr (Or.inr rfl)⟩⟩

/-! ### Cardinal arithmetic on ω₁ -/

theorem ω₁_prod_self_inj (hM : M ⊨ ZFC) {ω₁ : M} (hω₁ : IsHartogs om ω₁) :
    Injects (prod hM ω₁ ω₁) ω₁ := by
  obtain ⟨ωK, hωK⟩ := hartogs_exists hM (prod hM ω₁ ω₁)
  exact ord_prod_self_inj_of_beta hM ω₁ om ωK hω₁.1 hωK
    (fun _ hm => ω₁_isLimit hM hω₁ hm) hω₁.2.1
    (fun m hm => countable_prod hM (countable_Iio_ω₁ hM hω₁ hm) (countable_Iio_ω₁ hM hω₁ hm))

lemma prod_inj_of_injs (hM : M ⊨ ZFC) {A B C D : M}
    (h1 : Injects A C) (h2 : Injects B D) : Injects (prod hM A B) (prod hM C D) := by
  obtain ⟨f, hf, hfi⟩ := h1; obtain ⟨g, hg, hgi⟩ := h2
  let φ : Fm := exF fun a => exF fun b => exF fun c => exF fun d =>
    andF (eqF (varT 2) (pairT (varT a) (varT b)))
      (andF (eqF (varT 3) (pairT (varT c) (varT d)))
        (andF (app (varT 0) (varT a) (varT c)) (app (varT 1) (varT b) (varT d))))
  obtain ⟨h, hh, hhv⟩ := mk_fun_of_graph hM (prod hM A B) (prod hM C D) φ ![f, g]
    (fun p q => ∃ a b c d : M, p = pair a b ∧ q = pair c d ∧ App f a c ∧ App g b d)
    (fun p q => by
      simp [φ, show (0:ℕ) < 8 by omega, show (1:ℕ) < 8 by omega, show (2:ℕ) < 8 by omega,
        show (3:ℕ) < 8 by omega, show (4:ℕ) < 8 by omega, show (5:ℕ) < 8 by omega,
        show (6:ℕ) < 8 by omega, show (7:ℕ) < 8 by omega,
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
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega), snoc_eq])
    (fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM A B p).mp hp
      refine ⟨pair (val f a) (val g b), ⟨a, b, val f a, val g b, rfl, rfl,
        app_val_of_funcOn hf ha, app_val_of_funcOn hg hb⟩, ?_⟩
      rintro q ⟨a', b', c', d', he, hq, hac, hbd⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp he
      rw [hq, val_eq_of_app hf ha hac, val_eq_of_app hg hb hbd])
    (fun p q hp ⟨a, b, c, d, hp', hq', hac, hbd⟩ => by
      subst hp'; subst hq'
      obtain ⟨ha, hb⟩ := (pair_mem_prod_iff hM A B a b).mp hp
      exact (pair_mem_prod_iff hM C D c d).mpr
        ⟨(val_eq_of_app hf ha hac) ▸ val_mem_cod hf ha, (val_eq_of_app hg hb hbd) ▸ val_mem_cod hg hb⟩)
  have hhf := ((mem_funSpace_iff hM _ _ h).mp hh).2
  refine ⟨h, hhf, fun p1 h1 p2 h2 q _ hq1 hq2 => ?_⟩
  obtain ⟨a1, b1, c1, d1, rfl, he1, hf1, hg1⟩ := hhv p1 h1
  obtain ⟨a2, b2, c2, d2, rfl, he2, hf2, hg2⟩ := hhv p2 h2
  have hqe := he1.symm.trans (((val_eq_of_app hhf h1 hq1).trans (val_eq_of_app hhf h2 hq2).symm).trans he2)
  obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM c1 d1 c2 d2).mp hqe
  obtain ⟨ha1, hb1⟩ := (pair_mem_prod_iff hM A B a1 b1).mp h1
  obtain ⟨ha2, hb2⟩ := (pair_mem_prod_iff hM A B a2 b2).mp h2
  have hae := hfi a1 ha1 a2 ha2 c1 ((val_eq_of_app hf ha1 hf1) ▸ val_mem_cod hf ha1) hf1 hf2
  have hbe := hgi b1 hb1 b2 hb2 d1 ((val_eq_of_app hg hb1 hg1) ▸ val_mem_cod hg hb1) hg1 hg2
  rw [hae, hbe]

lemma ω₁_sum_self_inj (hM : M ⊨ ZFC) {ω₁ : M} (hω₁ : IsHartogs om ω₁) :
    Injects (sum_M hM ω₁ ω₁) ω₁ := by
  have htwo_sub : Sub (two_M hM) ω₁ := fun z hz => by
    have h1_lt : Mem (one_M : M) om := one_M_eq_succ_emp hM ▸ om_succ_mem hM (om_zero hM)
    rcases (mem_two_iff hM z).mp hz with rfl | rfl
    · exact ord_trans hω₁.1 (om_lt_ω₁ hM hω₁) emp (om_zero hM)
    · exact ord_trans hω₁.1 (om_lt_ω₁ hM hω₁) one_M h1_lt
  have hsum_sub : Sub (sum_M hM ω₁ ω₁) (prod hM (two_M hM) ω₁) := fun z hz => by
    rcases (mem_sum_iff hM ω₁ ω₁ z).mp hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (pair_mem_prod_iff hM (two_M hM) ω₁ emp a).mpr ⟨(mem_two_iff hM emp).mpr (Or.inl rfl), ha⟩
    · exact (pair_mem_prod_iff hM (two_M hM) ω₁ one_M b).mpr ⟨(mem_two_iff hM one_M).mpr (Or.inr rfl), hb⟩
  exact inj_trans (inj_trans (injects_of_sub hM hsum_sub).choose_spec
    (prod_inj_of_injs hM (injects_of_sub hM htwo_sub) (injects_refl hM ω₁)).choose_spec hM).choose_spec
    (ω₁_prod_self_inj hM hω₁).choose_spec hM

/-! ### Cantor-Schröder-Bernstein and CH ∨ ¬CH -/

lemma csb_exists (hM : M ⊨ ZFC) {A B f g : M}
    (hf : InjOn_M f A B) (hg : InjOn_M g B A) : ∃ h : M, BijOn_M h A B := by
  obtain ⟨ranG, hranG⟩ := ran_exists hM g B A hg.1
  let D0 := sdiff hM A ranG
  have hD0_sub : Sub D0 A := fun x hx => ((mem_sdiff_iff hM A ranG x).mp hx).1
  -- Build step : pow A → pow A sending S ↦ g[f[S]].
  let stepFm : Fm := allF fun x => iffF (memF (varT x) (varT 3))
    (exF fun a => exF fun b => andF (memF (varT a) (varT 2))
      (andF (app (varT 0) (varT a) (varT b)) (app (varT 1) (varT b) (varT x))))
  obtain ⟨st, hst, hstv⟩ := mk_fun_of_graph hM (pow A) (pow A) stepFm ![f, g]
    (fun S T => ∀ x : M, Mem x T ↔ ∃ a b : M, Mem a S ∧ App f a b ∧ App g b x)
    (fun S T => by
      simp [stepFm, show (0:ℕ) < 6 by omega, show (1:ℕ) < 6 by omega, show (2:ℕ) < 6 by omega,
        show (3:ℕ) < 6 by omega, show (4:ℕ) < 6 by omega, show (5:ℕ) < 6 by omega,
        show (0:ℕ) < 7 by omega, show (1:ℕ) < 7 by omega, show (2:ℕ) < 7 by omega,
        show (4:ℕ) < 7 by omega, show (5:ℕ) < 7 by omega, show (6:ℕ) < 7 by omega,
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
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega), snoc_eq])
    (fun S hS => by
      have hSA := (ax_pow hM A S).mp hS
      obtain ⟨T1, hT1⟩ := image_exists hM hf.1 S hSA
      have hT1B : Sub T1 B := fun b hb => by
        obtain ⟨a, ha, rfl⟩ := (hT1 b).mp hb; exact val_mem_cod hf.1 (hSA a ha)
      obtain ⟨T2, hT2⟩ := image_exists hM hg.1 T1 hT1B
      have hiff : ∀ x : M, Mem x T2 ↔ ∃ a b : M, Mem a S ∧ App f a b ∧ App g b x := fun x => by
        rw [hT2]; constructor
        · rintro ⟨b, hb, rfl⟩
          obtain ⟨a, ha, rfl⟩ := (hT1 b).mp hb
          exact ⟨a, val f a, ha, app_val_of_funcOn hf.1 (hSA a ha), app_val_of_funcOn hg.1 (val_mem_cod hf.1 (hSA a ha))⟩
        · rintro ⟨a, b, ha, hab, hbx⟩
          have hb_eq := val_eq_of_app hf.1 (hSA a ha) hab
          have hbB : Mem b B := hb_eq ▸ val_mem_cod hf.1 (hSA a ha)
          exact ⟨b, (hT1 b).mpr ⟨a, ha, hb_eq⟩, val_eq_of_app hg.1 hbB hbx⟩
      exact ⟨T2, hiff, fun T' hT' => ax_ext hM T' T2 fun x => (hT' x).trans (hiff x).symm⟩)
    (fun S T hS hT => (ax_pow hM A T).mpr fun x hx => by
      obtain ⟨a, b, ha, hab, hbx⟩ := (hT x).mp hx
      have hbB : Mem b B := val_eq_of_app hf.1 ((ax_pow hM A S).mp hS a ha) hab ▸ val_mem_cod hf.1 ((ax_pow hM A S).mp hS a ha)
      exact val_eq_of_app hg.1 hbB hbx ▸ val_mem_cod hg.1 hbB)
  have hstf := ((mem_funSpace_iff hM _ _ st).mp hst).2
  obtain ⟨D, hD, hD0, hDs⟩ := natRec_exists hM (pow A) D0 st ((ax_pow hM A D0).mpr hD0_sub) hstf
  have hDf := ((mem_funSpace_iff hM _ _ D).mp hD).2
  obtain ⟨C, hC⟩ := iUnion_fun_exists hM om (pow A) D hDf
  have hCA : Sub C A := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hC x).mp hx
    exact (ax_pow hM A (val D n)).mp (val_mem_cod hDf hn) x hxn
  have hC_step : ∀ x : M, Mem x C → Mem x D0 ∨ ∃ a b : M, Mem a C ∧ App f a b ∧ App g b x := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hC x).mp hx
    rcases om_zero_or_succ hM hn with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl (hD0 ▸ hxn)
    · rw [hDs k hk] at hxn
      obtain ⟨a, b, ha, hab, hbx⟩ := (hstv (val D k) (val_mem_cod hDf hk) x).mp hxn
      exact Or.inr ⟨a, b, (hC a).mpr ⟨k, hk, ha⟩, hab, hbx⟩
  have hC_closed : ∀ a b x : M, Mem a C → App f a b → App g b x → Mem x C := fun a b x ha hab hbx => by
    obtain ⟨n, hn, han⟩ := (hC a).mp ha
    refine (hC x).mpr ⟨succ hM n, om_succ_mem hM hn, ?_⟩
    rw [hDs n hn]
    exact (hstv (val D n) (val_mem_cod hDf hn) x).mpr ⟨a, b, han, hab, hbx⟩
  let φ' : Fm := orF (andF (memF (varT 4) (varT 0)) (app (varT 1) (varT 4) (varT 5)))
                     (andF (notF (memF (varT 4) (varT 0))) (andF (memF (varT 5) (varT 3)) (app (varT 2) (varT 5) (varT 4))))
  obtain ⟨h, hh, hhv⟩ := mk_fun_of_graph hM A B φ' ![C, f, g, B]
    (fun x y => (Mem x C ∧ App f x y) ∨ (¬ Mem x C ∧ Mem y B ∧ App g y x))
    (fun x y => by
      simp [φ', show (0:ℕ) < 6 by omega, show (1:ℕ) < 6 by omega, show (2:ℕ) < 6 by omega,
        show (3:ℕ) < 6 by omega, show (4:ℕ) < 6 by omega, show (5:ℕ) < 6 by omega,
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq])
    (fun x hx => by
      by_cases hxC : Mem x C
      · refine ⟨val f x, Or.inl ⟨hxC, app_val_of_funcOn hf.1 hx⟩, ?_⟩
        rintro y (⟨_, hy⟩ | ⟨hn, _⟩)
        · exact (val_eq_of_app hf.1 hx hy).symm
        · exact (hn hxC).elim
      · have hxR : Mem x ranG := by
          by_contra hnr
          exact hxC ((hC x).mpr ⟨emp, om_zero hM, hD0.symm ▸ (mem_sdiff_iff hM A ranG x).mpr ⟨hx, hnr⟩⟩)
        obtain ⟨y, hyB, hyx⟩ := (hranG x).mp hxR
        refine ⟨y, Or.inr ⟨hxC, hyB, hyx⟩, ?_⟩
        rintro y' (⟨h1, _⟩ | ⟨_, hB', hy'x⟩)
        · exact (hxC h1).elim
        · exact hg.2 y' hB' y hyB x hx hy'x hyx)
    (fun x y hx hc => by
      rcases hc with ⟨_, hy⟩ | ⟨_, hyB, _⟩
      · exact (val_eq_of_app hf.1 hx hy) ▸ val_mem_cod hf.1 hx
      · exact hyB)
  have hhf := ((mem_funSpace_iff hM A B h).mp hh).2
  refine ⟨h, ⟨hhf, fun x1 h1 x2 h2 y hy hy1 hy2 => ?_⟩, fun y hy => ?_⟩
  · have c1 := (val_eq_of_app hhf h1 hy1).symm ▸ hhv x1 h1
    have c2 := (val_eq_of_app hhf h2 hy2).symm ▸ hhv x2 h2
    rcases c1 with ⟨hx1C, hf1⟩ | ⟨hx1n, _, hg1⟩ <;> rcases c2 with ⟨hx2C, hf2⟩ | ⟨hx2n, _, hg2⟩
    · exact hf.2 x1 h1 x2 h2 y hy hf1 hf2
    · exact (hx2n (hC_closed x1 y x2 hx1C hf1 hg2)).elim
    · exact (hx1n (hC_closed x2 y x1 hx2C hf2 hg1)).elim
    · exact (val_eq_of_app hg.1 hy hg1).symm.trans (val_eq_of_app hg.1 hy hg2)
  · let x := val g y
    have hxA : Mem x A := val_mem_cod hg.1 hy
    by_cases hxC : Mem x C
    · rcases hC_step x hxC with hxD0 | ⟨a, b, haC, hab, hbx⟩
      · exact (((mem_sdiff_iff hM A ranG x).mp hxD0).2 ((hranG x).mpr ⟨y, hy, app_val_of_funcOn hg.1 hy⟩)).elim
      · have hby : b = y := hg.2 b (val_eq_of_app hf.1 (hCA a haC) hab ▸ val_mem_cod hf.1 (hCA a haC))
          y hy x hxA hbx (app_val_of_funcOn hg.1 hy)
        have hay : App f a y := hby ▸ hab
        have hha : App h a y := by
          rcases hhv a (hCA a haC) with ⟨_, ha'⟩ | ⟨hn, _⟩
          · exact ((val_eq_of_app hf.1 (hCA a haC) ha').symm.trans (val_eq_of_app hf.1 (hCA a haC) hay)) ▸ app_val_of_funcOn hhf (hCA a haC)
          · exact (hn haC).elim
        exact ⟨a, hCA a haC, hha⟩
    · have hhx : App h x y := by
        rcases hhv x hxA with ⟨hc, _⟩ | ⟨_, hyB', hg'⟩
        · exact (hxC hc).elim
        · exact (hg.2 (val h x) hyB' y hy x hxA hg' (app_val_of_funcOn hg.1 hy)) ▸ app_val_of_funcOn hhf hxA
      exact ⟨x, hxA, hhx⟩

/-- Clean CH ∨ ¬CH via transfinite exhaustion of pow om with a choice function + CSB. -/
theorem ch_or_not_ch (hM : M ⊨ ZFC) {ω₁ ω₂ : M} (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂) :
    (∃ e : M, BijOn_M e ω₁ (pow om)) ∨ (∃ e : M, InjOn_M e ω₂ (pow om)) := by
  let P0 := pow (om : M)
  obtain ⟨ωP, hωP⟩ := hartogs_exists hM P0
  obtain ⟨ch, hch, hch_spec⟩ := choice_fn hM P0
  have hch_f := ((mem_funSpace_iff hM _ P0 ch).mp hch).2
  -- G(t, prev, y): pick ch(P0 \ ran(prev)) if nonempty, else P0 (sentinel since P0 ∉ P0).
  let hasRem (ti pi : ℕ) : Fm :=
    exIn (varT 0) fun x => notF (exIn (varT ti) fun s => app (varT pi) (varT s) (varT x))
  let isRemSet (ti pi ri : ℕ) : Fm :=
    allF fun x => iffF (memF (varT x) (varT ri))
      (andF (memF (varT x) (varT 0)) (notF (exIn (varT ti) fun s => app (varT pi) (varT s) (varT x))))
  let φG : L.BoundedFormula Empty 5 :=
    (orF (andF (hasRem 2 3) (exF fun R => andF (isRemSet 2 3 R) (app (varT 1) (varT R) (varT 4))))
         (andF (notF (hasRem 2 3)) (eqF (varT 4) (varT 0)))) 5
  let G : M → M → M → Prop := fun t prev y =>
    ((∃ x : M, Mem x P0 ∧ ¬ ∃ s : M, Mem s t ∧ App prev s x) ∧
      ∃ R : M, (∀ x : M, Mem x R ↔ Mem x P0 ∧ ¬ ∃ s : M, Mem s t ∧ App prev s x) ∧ App ch R y) ∨
    ((¬ ∃ x : M, Mem x P0 ∧ ¬ ∃ s : M, Mem s t ∧ App prev s x) ∧ y = P0)
  have hG : ∀ t prev y : M,
      φG.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![P0, ch] t) prev) y) ↔ G t prev y := by
    intro t prev y
    simp only [φG, G, hasRem, isRemSet, exIn,
      realize_orF, realize_andF, realize_notF, realize_exF, realize_allF, realize_iffF,
      realize_memF, realize_eqF, realize_app,
      realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
      realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega),
      realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
      realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (2:ℕ) < 7 by omega),
      realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega),
      realize_varT_lt (show (2:ℕ) < 8 by omega), realize_varT_lt (show (3:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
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
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_eq]
    have h0 : (![P0, ch] : Fin 2 → M) ⟨0, by omega⟩ = P0 := rfl
    have h1 : (![P0, ch] : Fin 2 → M) ⟨1, by omega⟩ = ch := rfl
    simp only [h0, h1]
  have hGtot : ∀ t prev : M, Mem t ωP → (∀ s : M, Mem s t → ∃! w : M, App prev s w) →
      ∃! y : M, G t prev y := by
    intro t prev _ _
    obtain ⟨R, hR⟩ := sep_Fm hM (notF (exIn (varT 1) fun s => app (varT 0) (varT s) (varT 2)))
      ![prev, t] P0 (fun x => ¬ ∃ s : M, Mem s t ∧ App prev s x)
      (fun x => by
        simp [exIn, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega,
          show (2:ℕ) < 4 by omega, show (3:ℕ) < 4 by omega,
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
    by_cases hrem : ∃ x : M, Mem x P0 ∧ ¬ ∃ s : M, Mem s t ∧ App prev s x
    · have hRne : R ≠ emp := by
        obtain ⟨x, hx1, hx2⟩ := hrem; exact fun h => ax_emptyset hM x (h ▸ (hR x).mpr ⟨hx1, hx2⟩)
      have hRp : Mem R (pow P0) := (ax_pow hM P0 R).mpr fun x hx => ((hR x).mp hx).1
      have hRdom : Mem R (sdiff hM (pow P0) (sing hM emp)) :=
        (mem_sdiff_iff hM _ _ _).mpr ⟨hRp, by rw [mem_sing_iff]; exact hRne⟩
      refine ⟨val ch R, Or.inl ⟨hrem, R, hR, app_val_of_funcOn hch_f hRdom⟩, ?_⟩
      rintro y (⟨_, R', hR', hy⟩ | ⟨hn, _⟩)
      · have hRe : R' = R := ax_ext hM R' R fun x => (hR' x).trans (hR x).symm
        exact (val_eq_of_app hch_f hRdom (hRe ▸ hy)).symm
      · exact (hn hrem).elim
    · refine ⟨P0, Or.inr ⟨hrem, rfl⟩, ?_⟩
      rintro y (⟨hr, _⟩ | ⟨_, rfl⟩)
      · exact (hrem hr).elim
      · rfl
  obtain ⟨f, hf⟩ := transfiniteRec_exists hM ωP hωP.1 φG ![P0, ch] G hG hGtot
  have hf_val_in : ∀ t : M, Mem t ωP → Mem (val f t) P0 ∨ val f t = P0 := fun t ht => by
    obtain ⟨y, hy, _⟩ := hf.2.1 t ht
    obtain ⟨q, _, hGt⟩ := hf.2.2 t y ht hy
    have hye_y : val f t = y := (hf.2.1 t ht).unique (app_val f t ⟨y, hy⟩) hy
    rcases hGt with ⟨⟨x, hx1, hx2⟩, R, hR, hcy⟩ | ⟨_, rfl⟩
    · have hRp : Mem R (pow P0) := (ax_pow hM P0 R).mpr fun z hz => ((hR z).mp hz).1
      have hRne : R ≠ emp := fun h => ax_emptyset hM x (h ▸ (hR x).mpr ⟨hx1, hx2⟩)
      have hRdom : Mem R (sdiff hM (pow P0) (sing hM emp)) :=
        (mem_sdiff_iff hM _ _ _).mpr ⟨hRp, by rw [mem_sing_iff]; exact hRne⟩
      have hye' : val f t = val ch R := hye_y.trans (val_eq_of_app hch_f hRdom hcy).symm
      exact Or.inl (hye' ▸ ((hR _).mp (hch_spec R hRp hRne)).1)
    · exact Or.inr hye_y
  have hf_inj_P0 : ∀ s t : M, Mem s ωP → Mem t ωP → Mem s t → val f s ≠ P0 → val f s ≠ val f t := by
    intro s t hs ht hst hne heq
    obtain ⟨y, hy, _⟩ := hf.2.1 t ht
    obtain ⟨q, hq, hGt⟩ := hf.2.2 t y ht hy
    have hyt : val f t = y := (hf.2.1 t ht).unique (app_val f t ⟨y, hy⟩) hy
    rcases hGt with ⟨⟨x, hx1, hx2⟩, R, hR, hcy⟩ | ⟨_, rfl⟩
    · have hRp : Mem R (pow P0) := (ax_pow hM P0 R).mpr fun z hz => ((hR z).mp hz).1
      have hRne : R ≠ emp := fun h => ax_emptyset hM x (h ▸ (hR x).mpr ⟨hx1, hx2⟩)
      have hRdom : Mem R (sdiff hM (pow P0) (sing hM emp)) :=
        (mem_sdiff_iff hM _ _ _).mpr ⟨hRp, by rw [mem_sing_iff]; exact hRne⟩
      have hyR : Mem y R := (val_eq_of_app hch_f hRdom hcy) ▸ hch_spec R hRp hRne
      have hno := ((hR y).mp hyR).2
      exact hno ⟨s, hst, (hq _).mpr ⟨by rw [← hyt, ← heq]; exact app_val f s (let ⟨w, hw, _⟩ := hf.2.1 s hs; ⟨w, hw⟩), s, y, hst, rfl⟩⟩
    · exact hne (heq.trans hyt)
  -- Must hit sentinel P0 at some t ∈ ωP, else ωP injects into P0!
  obtain ⟨S, hS⟩ := sep_Fm hM (app (varT 0) (varT 1) (powT omT)) ![f] ωP
    (fun t => App f t P0)
    (fun t => by
      simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega), snoc_eq, P0])
  have hSne : S ≠ emp := by
    intro hSe
    have hf_P0 : FuncOn f ωP P0 := fun t ht => by
      obtain ⟨y, hy, hu⟩ := hf.2.1 t ht
      have hye : val f t = y := (hf.2.1 t ht).unique (app_val f t ⟨y, hy⟩) hy
      have hne : val f t ≠ P0 := fun he => ax_emptyset hM t (hSe ▸ (hS t).mpr ⟨ht, (hye.symm.trans he) ▸ hy⟩)
      have hy_in : Mem y P0 := hye ▸ (hf_val_in t ht).resolve_right hne
      exact ⟨y, hy_in, hy, hu⟩
    refine hωP.2.1 ⟨f, hf_P0, fun s hs t ht x _ hsx htx => ?_⟩
    rcases ord_trichotomy hωP.1 hs ht with rfl | hlt | hgt
    · rfl
    · have hne : val f s ≠ P0 := fun he => ax_emptyset hM s (hSe ▸ (hS s).mpr ⟨hs, he ▸ app_val f s (let ⟨w, hw, _⟩ := hf.2.1 s hs; ⟨w, hw⟩)⟩)
      exact (hf_inj_P0 s t hs ht hlt hne ((val_eq_of_app hf_P0 hs hsx).trans (val_eq_of_app hf_P0 ht htx).symm)).elim
    · have hne : val f t ≠ P0 := fun he => ax_emptyset hM t (hSe ▸ (hS t).mpr ⟨ht, he ▸ app_val f t (let ⟨w, hw, _⟩ := hf.2.1 t ht; ⟨w, hw⟩)⟩)
      exact (hf_inj_P0 t s ht hs hgt hne ((val_eq_of_app hf_P0 ht htx).trans (val_eq_of_app hf_P0 hs hsx).symm)).elim
  obtain ⟨α, hαS, hα_min⟩ := ord_min hM hωP.1 (fun z hz => ((hS z).mp hz).1) hSne
  obtain ⟨hαP, hα_eq⟩ := (hS α).mp hαS
  have hα_ord := ord_mem_isOrd hM hωP.1 hαP
  let g := binInter hM f (prod hM α P0)
  have hg_bij : BijOn_M g α P0 :=
    ⟨⟨fun t ht => by
        have htP := ord_trans hωP.1 hαP t ht
        have hne : val f t ≠ P0 := fun he => hα_min t ((hS t).mpr ⟨htP, he ▸ app_val f t (let ⟨w, hw, _⟩ := hf.2.1 t htP; ⟨w, hw⟩)⟩) ht
        have hmem : Mem (val f t) P0 := (hf_val_in t htP).resolve_right hne
        have ht_app := app_val f t (let ⟨w, hw, _⟩ := hf.2.1 t htP; ⟨w, hw⟩)
        exact ⟨val f t, hmem, (mem_binInter_iff hM _ _ _).mpr ⟨ht_app, (pair_mem_prod_iff hM α P0 t _).mpr ⟨ht, hmem⟩⟩,
          fun y hy => (hf.2.1 t htP).unique ((mem_binInter_iff hM _ _ _).mp hy).1 ht_app⟩,
      fun s hs t ht x _ hsx htx => by
        have hsP := ord_trans hωP.1 hαP s hs
        have htP := ord_trans hωP.1 hαP t ht
        have h1 := ((mem_binInter_iff hM _ _ _).mp hsx).1
        have h2 := ((mem_binInter_iff hM _ _ _).mp htx).1
        rcases ord_trichotomy hα_ord hs ht with rfl | hlt | hgt
        · rfl
        · have hne : val f s ≠ P0 := fun he => hα_min s ((hS s).mpr ⟨hsP, he ▸ app_val f s ⟨x, h1⟩⟩) hs
          have hve := ((hf.2.1 s hsP).unique (app_val f s ⟨x, h1⟩) h1).trans ((hf.2.1 t htP).unique h2 (app_val f t ⟨x, h2⟩))
          exact (hf_inj_P0 s t hsP htP hlt hne hve).elim
        · have hne : val f t ≠ P0 := fun he => hα_min t ((hS t).mpr ⟨htP, he ▸ app_val f t ⟨x, h2⟩⟩) ht
          have hve := ((hf.2.1 t htP).unique (app_val f t ⟨x, h2⟩) h2).trans ((hf.2.1 s hsP).unique h1 (app_val f s ⟨x, h1⟩))
          exact (hf_inj_P0 t s htP hsP hgt hne hve).elim⟩,
     fun x hx => by
       obtain ⟨q, hq, hGα⟩ := hf.2.2 α P0 hαP hα_eq
       rcases hGα with ⟨⟨z, hz1, hz2⟩, R, hR, hcy⟩ | ⟨hn, _⟩
       · have hRp : Mem R (pow P0) := (ax_pow hM P0 R).mpr fun z' hz' => ((hR z').mp hz').1
         have hRne : R ≠ emp := fun h => ax_emptyset hM z (h ▸ (hR z).mpr ⟨hz1, hz2⟩)
         have hRdom : Mem R (sdiff hM (pow P0) (sing hM emp)) :=
           (mem_sdiff_iff hM _ _ _).mpr ⟨hRp, by rw [mem_sing_iff]; exact hRne⟩
         exact (not_mem_self hM P0 ((val_eq_of_app hch_f hRdom hcy) ▸ ((hR (val ch R)).mp (hch_spec R hRp hRne)).1)).elim
       · push Not at hn
         obtain ⟨s, hs, hsx⟩ := hn x hx
         exact ⟨s, hs, (mem_binInter_iff hM _ _ _).mpr ⟨((hq _).mp hsx).1, (pair_mem_prod_iff hM α P0 s x).mpr ⟨hs, hx⟩⟩⟩⟩
  -- Trichotomize α vs ω₁ and ω₂!
  rcases ord_trichotomy_all hM hα_ord hω₁.1 with rfl | hlt₁ | hgt₁
  · exact Or.inl ⟨g, hg_bij⟩
  · exfalso
    obtain ⟨gi, hgi⟩ := bij_symm hM hg_bij
    exact not_injects_pow hM om (inj_trans hgi.1 (hω₁.2.2 α hlt₁).choose_spec hM)
  · rcases ord_trichotomy_all hM hα_ord hω₂.1 with rfl | hlt₂ | hgt₂
    · exact Or.inr ⟨g, hg_bij.1⟩
    · obtain ⟨gi, hgi⟩ := bij_symm hM hg_bij
      have hf' := inj_trans hgi.1 (hω₂.2.2 α hlt₂).choose_spec hM
      have hg' := inj_trans (injects_of_sub hM (ord_trans hα_ord hgt₁)).choose_spec hg_bij.1 hM
      exact Or.inl (csb_exists hM hg'.choose_spec hf'.choose_spec)
    · exact Or.inr (inj_trans (injects_of_sub hM (ord_trans hα_ord hgt₂)).choose_spec hg_bij.1 hM)

/-! ### The thin / small σ-ideal -/

def Thin (hM : M ⊨ ZFC) (ω₂ U : M) : Prop :=
  Sub U ω₂ ∧ ∀ a : M, Mem a U → Countable_M (binInter hM U a)

def Small (hM : M ⊨ ZFC) (ω₂ S : M) : Prop :=
  ∃ U : M, FuncOn U om (pow ω₂) ∧
    (∀ n : M, Mem n om → Thin hM ω₂ (val U n)) ∧
    (∀ a : M, Mem a S → ∃ n : M, Mem n om ∧ Mem a (val U n))

lemma thinSmall (hM : M ⊨ ZFC) {ω₂ S : M} (hS : Thin hM ω₂ S) : Small hM ω₂ S := by
  obtain ⟨U, hU, hUv⟩ := mk_fun_of_graph hM om (pow ω₂) (eqF (varT 2) (varT 0)) ![S]
    (fun _ y => y = S) (fun _ y => by
      simp [show (0:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega), snoc_eq])
    (fun _ _ => ⟨S, rfl, fun _ h => h⟩)
    (fun _ _ _ hy => hy ▸ (ax_pow hM ω₂ S).mpr hS.1)
  have hUf := ((mem_funSpace_iff hM _ _ U).mp hU).2
  exact ⟨U, hUf, fun n hn => by rw [hUv n hn]; exact hS,
    fun a ha => ⟨emp, om_zero hM, by rw [hUv emp (om_zero hM)]; exact ha⟩⟩

lemma countableSmall (hM : M ⊨ ZFC) {ω₂ S : M} (hsub : Sub S ω₂) (hcnt : Countable_M S) :
    Small hM ω₂ S :=
  thinSmall hM ⟨hsub, fun a _ => countable_of_sub hM (fun z hz => ((mem_binInter_iff hM S a z).mp hz).1) hcnt⟩

lemma small_mono {hM : M ⊨ ZFC} {ω₂ A B : M} (hAB : Sub A B) (hB : Small hM ω₂ B) :
    Small hM ω₂ A :=
  let ⟨U, hU, ht, hc⟩ := hB
  ⟨U, hU, ht, fun a ha => hc a (hAB a ha)⟩

lemma smallCover (hM : M ⊨ ZFC) {ω₂ I Fam S : M} (hI : Countable_M I)
    (hF : FuncOn Fam I (pow ω₂))
    (hsmall : ∀ i : M, Mem i I → Small hM ω₂ (val Fam i))
    (hcov : ∀ a : M, Mem a S → ∃ i : M, Mem i I ∧ Mem a (val Fam i)) :
    Small hM ω₂ S := by
  let allU := funSpace hM om (pow ω₂)
  obtain ⟨ch, hch, hch_spec⟩ := choice_fn hM allU
  have hch_f := ((mem_funSpace_iff hM _ allU ch).mp hch).2
  let isThinAt (om2i ui : ℕ) : Fm :=
    andF (subsetF (varT ui) (varT om2i))
      (allIn (varT ui) fun a => exF fun f =>
        andF (allIn (varT ui) fun x => impF (memF (varT x) (varT a))
                (exIn omT fun m => andF (app (varT f) (varT x) (varT m))
                  (allF fun w => impF (app (varT f) (varT x) (varT w)) (eqF (varT w) (varT m)))))
             (allIn (varT ui) fun x => impF (memF (varT x) (varT a))
               (allIn (varT ui) fun y => impF (memF (varT y) (varT a))
                 (allIn omT fun m => impF (andF (app (varT f) (varT x) (varT m)) (app (varT f) (varT y) (varT m)))
                   (eqF (varT x) (varT y))))))
  have hreal_thin : ∀ (k om2i ui : ℕ) (ho : om2i < k) (hu : ui < k) (xs : Fin k → M),
      xs ⟨om2i, ho⟩ = ω₂ →
      ((isThinAt om2i ui k).Realize Empty.elim xs ↔ Thin hM ω₂ (xs ⟨ui, hu⟩)) := by
    intro k om2i ui ho hu xs hxs
    unfold isThinAt Thin Countable_M Injects InjOn_M FuncOn subsetF allIn exIn
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_allF, realize_impF, realize_exF, realize_memF, realize_eqF,
      realize_omT, realize_app,
      realize_varT_lt ho, realize_varT_lt hu,
      realize_varT_lt (show om2i < k + 1 by omega), realize_varT_lt (show ui < k + 1 by omega),
      realize_varT_lt (show k < k + 1 by omega),
      realize_varT_lt (show ui < k + 2 by omega), realize_varT_lt (show k < k + 2 by omega),
      realize_varT_lt (show k + 1 < k + 2 by omega),
      realize_varT_lt (show ui < k + 3 by omega), realize_varT_lt (show k < k + 3 by omega),
      realize_varT_lt (show k + 1 < k + 3 by omega), realize_varT_lt (show k + 2 < k + 3 by omega),
      realize_varT_lt (show ui < k + 4 by omega), realize_varT_lt (show k < k + 4 by omega),
      realize_varT_lt (show k + 1 < k + 4 by omega), realize_varT_lt (show k + 2 < k + 4 by omega),
      realize_varT_lt (show k + 3 < k + 4 by omega),
      realize_varT_lt (show k + 1 < k + 5 by omega), realize_varT_lt (show k + 2 < k + 5 by omega),
      realize_varT_lt (show k + 3 < k + 5 by omega), realize_varT_lt (show k + 4 < k + 5 by omega),
      snoc_lt _ _ (show om2i < k + 1 by omega) ho, snoc_lt _ _ (show ui < k + 1 by omega) hu,
      snoc_lt _ _ (show ui < k + 2 by omega) (show ui < k + 1 by omega),
      snoc_lt _ _ (show k < k + 2 by omega) (show k < k + 1 by omega),
      snoc_lt _ _ (show ui < k + 3 by omega) (show ui < k + 2 by omega),
      snoc_lt _ _ (show k < k + 3 by omega) (show k < k + 2 by omega),
      snoc_lt _ _ (show k + 1 < k + 3 by omega) (show k + 1 < k + 2 by omega),
      snoc_lt _ _ (show ui < k + 4 by omega) (show ui < k + 3 by omega),
      snoc_lt _ _ (show k < k + 4 by omega) (show k < k + 3 by omega),
      snoc_lt _ _ (show k + 1 < k + 4 by omega) (show k + 1 < k + 3 by omega),
      snoc_lt _ _ (show k + 2 < k + 4 by omega) (show k + 2 < k + 3 by omega),
      snoc_lt _ _ (show k + 1 < k + 5 by omega) (show k + 1 < k + 4 by omega),
      snoc_lt _ _ (show k + 2 < k + 5 by omega) (show k + 2 < k + 4 by omega),
      snoc_lt _ _ (show k + 3 < k + 5 by omega) (show k + 3 < k + 4 by omega),
      snoc_eq, hxs, Sub, mem_binInter_iff]
    refine and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ =>
      exists_congr fun f => ?_
    exact and_congr
      (forall_congr' fun x => ⟨fun h ⟨h1, h2⟩ => h h1 h2, fun h h1 h2 => h ⟨h1, h2⟩⟩)
      (forall_congr' fun x => ⟨fun h ⟨h1, h2⟩ y hy m hm h1' h2' => h h1 h2 y hy.1 hy.2 m hm ⟨h1', h2'⟩,
        fun h h1 h2 y hy1 hy2 m hm ⟨h1', h2'⟩ => h ⟨h1, h2⟩ y ⟨hy1, hy2⟩ m hm h1' h2'⟩)
  let isCovFm (om2i si ui : ℕ) : Fm :=
    andF (allIn omT fun n => exIn (powT (varT om2i)) fun un =>
            andF (app (varT ui) (varT n) (varT un)) (isThinAt om2i un))
         (allIn (varT si) fun a => exIn omT fun n => exF fun un =>
            andF (app (varT ui) (varT n) (varT un)) (memF (varT a) (varT un)))
  have hreal_cov : ∀ (k om2i si ui : ℕ) (ho : om2i < k) (hs : si < k) (hu : ui < k) (xs : Fin k → M),
      xs ⟨om2i, ho⟩ = ω₂ → Mem (xs ⟨ui, hu⟩) allU →
      ((isCovFm om2i si ui k).Realize Empty.elim xs ↔
        (∀ n : M, Mem n om → Thin hM ω₂ (val (xs ⟨ui, hu⟩) n)) ∧
        (∀ a : M, Mem a (xs ⟨si, hs⟩) → ∃ n : M, Mem n om ∧ Mem a (val (xs ⟨ui, hu⟩) n))) := by
    intro k om2i si ui ho hs hu xs hxs hU
    have hUf := ((mem_funSpace_iff hM om (pow ω₂) (xs ⟨ui, hu⟩)).mp hU).2
    unfold isCovFm allIn exIn
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_allF, realize_impF, realize_exF, realize_memF, realize_omT, realize_powT,
      realize_app,
      realize_varT_lt ho, realize_varT_lt hs,
      realize_varT_lt (show om2i < k + 1 by omega), realize_varT_lt (show si < k + 1 by omega),
      realize_varT_lt (show k < k + 1 by omega),
      realize_varT_lt (show om2i < k + 2 by omega), realize_varT_lt (show ui < k + 2 by omega),
      realize_varT_lt (show k < k + 2 by omega), realize_varT_lt (show k + 1 < k + 2 by omega),
      realize_varT_lt (show ui < k + 3 by omega), realize_varT_lt (show k < k + 3 by omega),
      realize_varT_lt (show k + 1 < k + 3 by omega), realize_varT_lt (show k + 2 < k + 3 by omega),
      snoc_lt _ _ (show om2i < k + 1 by omega) ho, snoc_lt _ _ (show si < k + 1 by omega) hs,
      snoc_lt _ _ (show ui < k + 1 by omega) hu,
      snoc_lt _ _ (show om2i < k + 2 by omega) (show om2i < k + 1 by omega),
      snoc_lt _ _ (show ui < k + 2 by omega) (show ui < k + 1 by omega),
      snoc_lt _ _ (show k < k + 2 by omega) (show k < k + 1 by omega),
      snoc_lt _ _ (show ui < k + 3 by omega) (show ui < k + 2 by omega),
      snoc_lt _ _ (show k < k + 3 by omega) (show k < k + 2 by omega),
      snoc_lt _ _ (show k + 1 < k + 3 by omega) (show k + 1 < k + 2 by omega),
      snoc_eq, hxs]
    refine and_congr ?_ ?_
    · refine forall_congr' fun n => imp_congr_right fun hn => ?_
      have hthin_rw : ∀ un : M,
          (isThinAt om2i (k + 1) (k + 1 + 1)).Realize Empty.elim (Fin.snoc (Fin.snoc xs n) un) ↔ Thin hM ω₂ un := by
        intro un
        rw [hreal_thin (k + 2) om2i (k + 1) (by omega) (by omega) _ (by
          rw [snoc_lt _ _ (show om2i < k + 2 by omega) (show om2i < k + 1 by omega),
              snoc_lt _ _ (show om2i < k + 1 by omega) ho]; exact hxs)]
        rw [show (Fin.snoc (α := fun _ => M) (Fin.snoc xs n) un) ⟨k + 1, by omega⟩ = un from snoc_eq _ _ _]
      exact ⟨fun ⟨un, _, hnun, ht⟩ => (val_eq_of_app hUf hn hnun).symm ▸ (hthin_rw un).mp ht,
        fun ht => ⟨val (xs ⟨ui, hu⟩) n, val_mem_cod hUf hn, app_val_of_funcOn hUf hn, (hthin_rw _).mpr ht⟩⟩
    · refine forall_congr' fun a => imp_congr_right fun _ => exists_congr fun n => and_congr_right fun hn => ?_
      exact ⟨fun ⟨un, hnun, hau⟩ => (val_eq_of_app hUf hn hnun).symm ▸ hau,
        fun hau => ⟨val (xs ⟨ui, hu⟩) n, app_val_of_funcOn hUf hn, hau⟩⟩
  let isCovSet (i T : M) : Prop := ∀ U : M, Mem U T ↔ Mem U allU ∧
    ∃ si : M, App Fam i si ∧
      (∀ n : M, Mem n om → Thin hM ω₂ (val U n)) ∧
      (∀ a : M, Mem a si → ∃ n : M, Mem n om ∧ Mem a (val U n))
  let covSetFm : Fm := allF fun U => iffF (memF (varT U) (varT 4))
    (andF (memF (varT U) (varT 2))
      (exF fun si => andF (app (varT 1) (varT 3) (varT si)) (isCovFm 0 si U)))
  have hcov_real : ∀ i T : M,
      ((covSetFm 5).Realize Empty.elim (Fin.snoc (Fin.snoc ![ω₂, Fam, allU] i) T) ↔ isCovSet i T) := by
    intro i T
    simp only [covSetFm, isCovSet, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_allF, realize_iffF, realize_memF, realize_andF, realize_exF, realize_app,
      realize_varT_lt (show (1:ℕ) < 7 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
      realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_eq]
    refine forall_congr' fun U => iff_congr Iff.rfl (and_congr_right fun hU => ?_)
    have h0 : (![ω₂, Fam, allU] : Fin 3 → M) ⟨0, by omega⟩ = ω₂ := rfl
    have hctx : (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![ω₂, Fam, allU] i) T) U) ⟨0, by omega⟩ = ω₂ := by
      rw [snoc_lt _ _ (show 0 < 6 by omega) (show 0 < 5 by omega),
          snoc_lt _ _ (show 0 < 5 by omega) (show 0 < 4 by omega),
          snoc_lt _ _ (show 0 < 4 by omega) (show 0 < 3 by omega), h0]
    refine exists_congr fun si => and_congr_right fun _ => ?_
    rw [hreal_cov 7 0 6 5 (by omega) (by omega) (by omega) _ (by
      rw [snoc_lt _ _ (show 0 < 7 by omega) (show 0 < 6 by omega)]; exact hctx) (by
      rw [snoc_lt _ _ (show 5 < 7 by omega) (show 5 < 6 by omega)]; rw [snoc_eq]; exact hU)]
    simp only [snoc_eq, snoc_lt _ _ (show 5 < 7 by omega) (show 5 < 6 by omega)]
  obtain ⟨Tfam, hTfam, hTfam_v0⟩ := mk_fun_of_graph hM I (pow allU) covSetFm ![ω₂, Fam, allU] isCovSet
    hcov_real
    (fun i hi => by
      let si := val Fam i
      have hsi_iff : ∀ U : M, Mem U allU ∧ (∃ s : M, App Fam i s ∧
          (∀ n : M, Mem n om → Thin hM ω₂ (val U n)) ∧
          (∀ a : M, Mem a s → ∃ n : M, Mem n om ∧ Mem a (val U n))) ↔
          Mem U allU ∧ (∀ n : M, Mem n om → Thin hM ω₂ (val U n)) ∧
          (∀ a : M, Mem a si → ∃ n : M, Mem n om ∧ Mem a (val U n)) := fun U =>
        and_congr_right fun _ =>
          ⟨fun ⟨s, hs, h⟩ => by rw [show si = s from val_eq_of_app hF hi hs]; exact h,
           fun h => ⟨si, app_val_of_funcOn hF hi, h⟩⟩
      obtain ⟨T, hT⟩ := sep_Fm hM (andF (memF (varT 3) (varT 2)) (isCovFm 0 1 3)) ![ω₂, si, allU] allU
        (fun U => Mem U allU ∧ (∀ n : M, Mem n om → Thin hM ω₂ (val U n)) ∧
          (∀ a : M, Mem a si → ∃ n : M, Mem n om ∧ Mem a (val U n)))
        (fun U => by
          rw [realize_andF, realize_memF, realize_varT_lt (show 3 < 4 by omega),
            realize_varT_lt (show 2 < 4 by omega), snoc_lt _ _ (show 2 < 4 by omega) (show 2 < 3 by omega),
            snoc_eq]
          change (Mem U allU ∧ _) ↔ _
          refine and_congr_right fun hU => ?_
          rw [hreal_cov 4 0 1 3 (by omega) (by omega) (by omega) _ (by
            rw [snoc_lt _ _ (show 0 < 4 by omega) (show 0 < 3 by omega)]; rfl) (by
            simpa only [snoc_eq] using hU)]
          simp only [snoc_eq, snoc_lt _ _ (show 1 < 4 by omega) (show 1 < 3 by omega)]; rfl)
      have hT' : isCovSet i T := fun U => (hT U).trans
        (by exact ⟨fun ⟨_, h⟩ => (hsi_iff U).mpr h, fun h => ⟨h.1, (hsi_iff U).mp h⟩⟩)
      exact ⟨T, hT', fun T' hT'' => ax_ext hM T' T fun U => (hT'' U).trans (hT' U).symm⟩)
    (fun _ T _ hT => (ax_pow hM allU T).mpr fun U hU => ((hT U).mp hU).1)
  have hTfam_f := ((mem_funSpace_iff hM _ _ Tfam).mp hTfam).2
  have hTfam_v : ∀ i : M, Mem i I → ∀ U : M, Mem U (val Tfam i) ↔ Mem U allU ∧
      (∀ n : M, Mem n om → Thin hM ω₂ (val U n)) ∧
      (∀ a : M, Mem a (val Fam i) → ∃ n : M, Mem n om ∧ Mem a (val U n)) := fun i hi U =>
    (hTfam_v0 i hi U).trans (and_congr_right fun _ =>
      ⟨fun ⟨s, hs, h⟩ => (val_eq_of_app hF hi hs) ▸ h, fun h => ⟨val Fam i, app_val_of_funcOn hF hi, h⟩⟩)
  have hTfam_ne : ∀ i : M, Mem i I → val Tfam i ≠ emp := fun i hi => by
    obtain ⟨U, hUf, ht, hc⟩ := hsmall i hi
    obtain ⟨hUm, _, hUv⟩ := restrict_to_funSpace hM hUf
    let U' := binInter hM U (prod hM om (pow ω₂))
    exact fun he => ax_emptyset hM U' (he ▸ (hTfam_v i hi U').mpr
      ⟨hUm, fun n hn => by rw [hUv n hn]; exact ht n hn, fun a ha => by
        obtain ⟨n, hn, han⟩ := hc a ha; exact ⟨n, hn, by rw [hUv n hn]; exact han⟩⟩)
  obtain ⟨e, he, he_inj⟩ := countable_prod hM hI (countable_om hM)
  let phiU : Fm :=
    orF (exIn (varT 0) fun i => exIn omT fun n =>
            andF (app (varT 2) (pairT (varT i) (varT n)) (varT 4))
              (exF fun ti => exF fun wi => andF (app (varT 1) (varT i) (varT ti))
                (andF (app (varT 3) (varT ti) (varT wi)) (app (varT wi) (varT n) (varT 5)))))
        (andF (notF (exIn (varT 0) fun i => exIn omT fun n =>
            app (varT 2) (pairT (varT i) (varT n)) (varT 4)))
          (eqF (varT 5) empT))
  obtain ⟨U, hU, hUv⟩ := mk_fun_of_graph hM om (pow ω₂) phiU ![I, Tfam, e, ch]
    (fun k un =>
      (∃ i n : M, Mem i I ∧ Mem n om ∧ App e (pair i n) k ∧
        App (val ch (val Tfam i)) n un) ∨
      ((¬ ∃ i n : M, Mem i I ∧ Mem n om ∧ App e (pair i n) k) ∧ un = emp))
    (fun k un => by
      simp only [phiU, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_orF, realize_exF, realize_andF, realize_notF, realize_eqF, realize_empT,
        realize_memF, realize_omT, realize_pairT, realize_app,
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (0:ℕ) < 7 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (1:ℕ) < 10 by omega), realize_varT_lt (show (3:ℕ) < 10 by omega),
        realize_varT_lt (show (5:ℕ) < 10 by omega), realize_varT_lt (show (6:ℕ) < 10 by omega),
        realize_varT_lt (show (7:ℕ) < 10 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
        realize_varT_lt (show (9:ℕ) < 10 by omega),
        realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (6:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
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
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
        snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_eq]
      have h0 : (![I, Tfam, e, ch] : Fin 4 → M) ⟨0, by omega⟩ = I := rfl
      have h1 : (![I, Tfam, e, ch] : Fin 4 → M) ⟨1, by omega⟩ = Tfam := rfl
      have h2 : (![I, Tfam, e, ch] : Fin 4 → M) ⟨2, by omega⟩ = e := rfl
      have h3 : (![I, Tfam, e, ch] : Fin 4 → M) ⟨3, by omega⟩ = ch := rfl
      simp only [h0, h1, h2, h3]
      refine or_congr ?_ (and_congr (not_congr
        ⟨fun ⟨i, hi, n, hn, hp⟩ => ⟨i, n, hi, hn, hp⟩, fun ⟨i, n, hi, hn, hp⟩ => ⟨i, hi, n, hn, hp⟩⟩) Iff.rfl)
      constructor
      · rintro ⟨i, hi, n, hn, hin, ti, wi, hti, hwi, hwn⟩
        have hTi_dom : Mem (val Tfam i) (sdiff hM (pow allU) (sing hM emp)) :=
          (mem_sdiff_iff hM _ _ _).mpr ⟨val_mem_cod hTfam_f hi, by rw [mem_sing_iff]; exact hTfam_ne i hi⟩
        have htie : ti = val Tfam i := (val_eq_of_app hTfam_f hi hti).symm
        have hwie : wi = val ch (val Tfam i) := (val_eq_of_app hch_f hTi_dom (htie ▸ hwi)).symm
        exact ⟨i, n, hi, hn, hin, hwie ▸ hwn⟩
      · rintro ⟨i, n, hi, hn, hin, hwn⟩
        have hTi_dom : Mem (val Tfam i) (sdiff hM (pow allU) (sing hM emp)) :=
          (mem_sdiff_iff hM _ _ _).mpr ⟨val_mem_cod hTfam_f hi, by rw [mem_sing_iff]; exact hTfam_ne i hi⟩
        exact ⟨i, hi, n, hn, hin, val Tfam i, val ch (val Tfam i),
          app_val_of_funcOn hTfam_f hi, app_val_of_funcOn hch_f hTi_dom, hwn⟩)
    (fun k hk => by
      by_cases hex : ∃ i n : M, Mem i I ∧ Mem n om ∧ App e (pair i n) k
      · obtain ⟨i, n, hi, hn, hin⟩ := hex
        have hTi_dom : Mem (val Tfam i) (sdiff hM (pow allU) (sing hM emp)) :=
          (mem_sdiff_iff hM _ _ _).mpr ⟨val_mem_cod hTfam_f hi, by rw [mem_sing_iff]; exact hTfam_ne i hi⟩
        have hWi := ((hTfam_v i hi _).mp (hch_spec _ (val_mem_cod hTfam_f hi) (hTfam_ne i hi))).1
        have hWf := ((mem_funSpace_iff hM _ _ _).mp hWi).2
        refine ⟨val (val ch (val Tfam i)) n, Or.inl ⟨i, n, hi, hn, hin, app_val_of_funcOn hWf hn⟩, ?_⟩
        rintro un (⟨i', n', hi', hn', hin', hun'⟩ | ⟨hno, _⟩)
        · have hpe := he_inj (pair i' n') ((pair_mem_prod_iff hM I om i' n').mpr ⟨hi', hn'⟩)
            (pair i n) ((pair_mem_prod_iff hM I om i n).mpr ⟨hi, hn⟩) k hk hin' hin
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM i' n' i n).mp hpe
          exact (val_eq_of_app hWf hn hun').symm
        · exact (hno ⟨i, n, hi, hn, hin⟩).elim
      · refine ⟨emp, Or.inr ⟨hex, rfl⟩, ?_⟩
        rintro un (⟨i, n, hi, hn, hin, _⟩ | ⟨_, rfl⟩)
        · exact (hex ⟨i, n, hi, hn, hin⟩).elim
        · rfl)
    (fun k un hk hc => by
      rcases hc with ⟨i, n, hi, hn, _, hun⟩ | ⟨_, rfl⟩
      · have hWi := (hTfam_v i hi _).mp (hch_spec _ (val_mem_cod hTfam_f hi) (hTfam_ne i hi))
        have hWf := ((mem_funSpace_iff hM _ _ _).mp hWi.1).2
        exact (ax_pow hM ω₂ un).mpr ((val_eq_of_app hWf hn hun) ▸ (hWi.2.1 n hn).1)
      · exact (ax_pow hM ω₂ emp).mpr (emp_sub hM ω₂))
  have hUf := ((mem_funSpace_iff hM om (pow ω₂) U).mp hU).2
  refine ⟨U, hUf, fun k hk => ?_, fun a ha => ?_⟩
  · rcases hUv k hk with ⟨i, n, hi, hn, _, hun⟩ | ⟨_, he⟩
    · have hWi := (hTfam_v i hi _).mp (hch_spec _ (val_mem_cod hTfam_f hi) (hTfam_ne i hi))
      have hWf := ((mem_funSpace_iff hM _ _ _).mp hWi.1).2
      rw [← val_eq_of_app hWf hn hun]; exact hWi.2.1 n hn
    · rw [he]; exact ⟨emp_sub hM ω₂, fun b hb => (ax_emptyset hM b hb).elim⟩
  · obtain ⟨i, hi, hai⟩ := hcov a ha
    have hWi := (hTfam_v i hi _).mp (hch_spec _ (val_mem_cod hTfam_f hi) (hTfam_ne i hi))
    have hWf := ((mem_funSpace_iff hM _ _ _).mp hWi.1).2
    obtain ⟨n, hn, han⟩ := hWi.2.2 a hai
    let k := val e (pair i n)
    have hpin : Mem (pair i n) (prod hM I om) := (pair_mem_prod_iff hM I om i n).mpr ⟨hi, hn⟩
    have hk : Mem k om := val_mem_cod he hpin
    refine ⟨k, hk, ?_⟩
    rcases hUv k hk with ⟨i', n', hi', hn', hin', hun'⟩ | ⟨hno, _⟩
    · have hpe := he_inj (pair i' n') ((pair_mem_prod_iff hM I om i' n').mpr ⟨hi', hn'⟩)
        (pair i n) hpin k hk hin' (app_val_of_funcOn he hpin)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM i' n' i n).mp hpe
      rwa [← val_eq_of_app hWf hn hun']
    · exact (hno ⟨i, n, hi, hn, app_val_of_funcOn he hpin⟩).elim

lemma smallUnion (hM : M ⊨ ZFC) {ω₂ S R : M} (hS : Small hM ω₂ S) (hR : Small hM ω₂ R) :
    Small hM ω₂ (binUnion hM S R) := by
  obtain ⟨U1, hU1, ht1, hc1⟩ := hS
  obtain ⟨U2, hU2, ht2, hc2⟩ := hR
  -- Interleave: 0 ↦ emp (or U1 0), better: two_M ↦ {S, R} via smallCover!
  let φ : Fm := orF (andF (eqF (varT 2) empT) (eqF (varT 3) (varT 0)))
                    (andF (eqF (varT 2) (powT empT)) (eqF (varT 3) (varT 1)))
  obtain ⟨Fam, hFam, hFam_v⟩ := mk_fun_of_graph hM (two_M hM) (pow ω₂) φ ![S, R]
    (fun b y => (b = emp ∧ y = S) ∨ (b = one_M ∧ y = R))
    (fun b y => by
      simp [φ, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq, one_M])
    (fun b hb => by
      rcases (mem_two_iff hM b).mp hb with rfl | rfl
      · exact ⟨S, Or.inl ⟨rfl, rfl⟩, fun y hy => hy.elim (fun h => h.2) (fun h => (one_ne_emp hM h.1.symm).elim)⟩
      · exact ⟨R, Or.inr ⟨rfl, rfl⟩, fun y hy => hy.elim (fun h => (one_ne_emp hM h.1).elim) (fun h => h.2)⟩)
    (fun _ y _ hc => (ax_pow hM ω₂ y).mpr fun a ha => by
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨n, hn, han⟩ := hc1 a ha; exact (ht1 n hn).1 a han
      · obtain ⟨n, hn, han⟩ := hc2 a ha; exact (ht2 n hn).1 a han)
  have hFf := ((mem_funSpace_iff hM _ _ Fam).mp hFam).2
  refine smallCover hM (countable_two hM) hFf (fun b hb => ?_) (fun a ha => ?_)
  · rcases hFam_v b hb with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]; exact ⟨U1, hU1, ht1, hc1⟩
    · rw [he]; exact ⟨U2, hU2, ht2, hc2⟩
  · rcases (mem_binUnion_iff hM S R a).mp ha with haS | haR
    · refine ⟨emp, (mem_two_iff hM emp).mpr (Or.inl rfl), ?_⟩
      have he : val Fam emp = S := (hFam_v emp ((mem_two_iff hM emp).mpr (Or.inl rfl))).elim
        (fun h => h.2) (fun h => (one_ne_emp hM h.1.symm).elim)
      rwa [he]
    · refine ⟨one_M, (mem_two_iff hM one_M).mpr (Or.inr rfl), ?_⟩
      have he : val Fam one_M = R := (hFam_v one_M ((mem_two_iff hM one_M).mpr (Or.inr rfl))).elim
        (fun h => (one_ne_emp hM h.1).elim) (fun h => h.2)
      rwa [he]

lemma largeNonempty (hM : M ⊨ ZFC) {ω₂ S : M} (hS : ¬ Small hM ω₂ S) :
    ∃ a : M, Mem a S := by
  by_contra h; push Not at h
  have hSe : S = emp := (eq_emp_iff hM S).mpr h
  exact hS (hSe ▸ countableSmall hM (emp_sub hM ω₂) (countable_emp hM))

/-! ### The ordinal target ω₁·ω₁ + ω·ω and extraction of blocks -/

theorem notSmall_blocks1170 (hM : M ⊨ ZFC) {ω₁ ω₂ H S : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hH : FuncOn H (prod hM ω₁ ω₁) ω₂)
    (hrow : ∀ i p q : M, Mem i ω₁ → Mem p ω₁ → Mem q ω₁ → Mem p q →
      Mem (val H (pair i p)) (val H (pair i q)))
    (hsep : ∀ i j p q : M, Mem i ω₁ → Mem j ω₁ → Mem p ω₁ → Mem q ω₁ → Mem i j →
      Mem (val H (pair i p)) (val H (pair j q)))
    (hS : ∀ a : M, Mem a S ↔ ∃ i p : M, Mem i ω₁ ∧ Mem p ω₁ ∧ a = val H (pair i p)) :
    ¬ Small hM ω₂ S := by
  rintro ⟨U, hUf, hthin, hcov⟩
  let isPreAt (om1i hi ui ii ni ci : ℕ) : Fm :=
    allF fun p => iffF (memF (varT p) (varT ci))
      (andF (memF (varT p) (varT om1i))
        (exF fun x => exF fun un =>
          andF (app (varT hi) (pairT (varT ii) (varT p)) (varT x))
            (andF (app (varT ui) (varT ni) (varT un)) (memF (varT x) (varT un)))))
  have hreal_pre : ∀ (k om1i hi ui ii ni ci : ℕ)
      (h1 : om1i < k) (h2 : hi < k) (h3 : ui < k) (h4 : ii < k) (h5 : ni < k) (h6 : ci < k)
      (xs : Fin k → M),
      xs ⟨om1i, h1⟩ = ω₁ → xs ⟨hi, h2⟩ = H → xs ⟨ui, h3⟩ = U →
      Mem (xs ⟨ii, h4⟩) ω₁ → Mem (xs ⟨ni, h5⟩) om →
      ((isPreAt om1i hi ui ii ni ci k).Realize Empty.elim xs ↔
        ∀ p : M, Mem p (xs ⟨ci, h6⟩) ↔
          Mem p ω₁ ∧ Mem (val H (pair (xs ⟨ii, h4⟩) p)) (val U (xs ⟨ni, h5⟩))) := by
    intro k om1i hi ui ii ni ci h1 h2 h3 h4 h5 h6 xs ho hh hu hii hni
    unfold isPreAt
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_allF, realize_iffF, realize_memF, realize_andF, realize_exF, realize_app, realize_pairT,
      realize_varT_lt (show om1i < k + 1 by omega), realize_varT_lt (show ci < k + 1 by omega),
      realize_varT_lt (show k < k + 1 by omega),
      realize_varT_lt (show hi < k + 3 by omega), realize_varT_lt (show ui < k + 3 by omega),
      realize_varT_lt (show ii < k + 3 by omega), realize_varT_lt (show ni < k + 3 by omega),
      realize_varT_lt (show k < k + 3 by omega), realize_varT_lt (show k + 1 < k + 3 by omega),
      realize_varT_lt (show k + 2 < k + 3 by omega),
      snoc_lt _ _ (show om1i < k + 1 by omega) h1, snoc_lt _ _ (show ci < k + 1 by omega) h6,
      snoc_lt _ _ (show hi < k + 2 by omega) (show hi < k + 1 by omega),
      snoc_lt _ _ (show ui < k + 2 by omega) (show ui < k + 1 by omega),
      snoc_lt _ _ (show ii < k + 2 by omega) (show ii < k + 1 by omega),
      snoc_lt _ _ (show ni < k + 2 by omega) (show ni < k + 1 by omega),
      snoc_lt _ _ (show hi < k + 1 by omega) h2, snoc_lt _ _ (show ui < k + 1 by omega) h3,
      snoc_lt _ _ (show ii < k + 1 by omega) h4, snoc_lt _ _ (show ni < k + 1 by omega) h5,
      snoc_lt _ _ (show hi < k + 3 by omega) (show hi < k + 2 by omega),
      snoc_lt _ _ (show ui < k + 3 by omega) (show ui < k + 2 by omega),
      snoc_lt _ _ (show ii < k + 3 by omega) (show ii < k + 2 by omega),
      snoc_lt _ _ (show ni < k + 3 by omega) (show ni < k + 2 by omega),
      snoc_lt _ _ (show k < k + 3 by omega) (show k < k + 2 by omega),
      snoc_lt _ _ (show k + 1 < k + 3 by omega) (show k + 1 < k + 2 by omega),
      snoc_lt _ _ (show k < k + 2 by omega) (show k < k + 1 by omega),
      snoc_eq, ho, hh, hu]
    refine forall_congr' fun p => iff_congr Iff.rfl (and_congr_right fun hp => ?_)
    have hpip : Mem (pair (xs ⟨ii, h4⟩) p) (prod hM ω₁ ω₁) := (pair_mem_prod_iff hM ω₁ ω₁ _ p).mpr ⟨hii, hp⟩
    constructor
    · rintro ⟨x, un, hx, hun, hxu⟩
      rwa [val_eq_of_app hH hpip hx, val_eq_of_app hUf hni hun]
    · intro hxu
      exact ⟨val H (pair (xs ⟨ii, h4⟩) p), val U (xs ⟨ni, h5⟩),
        app_val_of_funcOn hH hpip, app_val_of_funcOn hUf hni, hxu⟩
  have hpre : ∀ (i n : M), Mem i ω₁ → Mem n om →
      ∃ C : M, ∀ p : M, Mem p C ↔ Mem p ω₁ ∧ Mem (val H (pair i p)) (val U n) := fun i n hi hn => by
    let preFm : Fm := andF (memF (varT 4) (varT 0))
      (exF fun x => exF fun un =>
        andF (app (varT 1) (pairT (varT 2) (varT 4)) (varT x))
          (andF (app (varT 3) (varT 5) (varT un)) (memF (varT x) (varT un))))
    -- Wait: params = ![ω₁, H, i, U, n], p = varT 5!
    let preFm' : Fm := andF (memF (varT 5) (varT 0))
      (exF fun x => exF fun un =>
        andF (app (varT 1) (pairT (varT 2) (varT 5)) (varT x))
          (andF (app (varT 3) (varT 4) (varT un)) (memF (varT x) (varT un))))
    obtain ⟨C, hC⟩ := sep_Fm hM preFm' ![ω₁, H, i, U, n] ω₁
      (fun p => Mem p ω₁ ∧ Mem (val H (pair i p)) (val U n))
      (fun p => by
        simp only [preFm', Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_andF, realize_memF, realize_exF, realize_app, realize_pairT,
          realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
          realize_varT_lt (show (1:ℕ) < 8 by omega), realize_varT_lt (show (2:ℕ) < 8 by omega),
          realize_varT_lt (show (3:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
          realize_varT_lt (show (5:ℕ) < 8 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
          realize_varT_lt (show (7:ℕ) < 8 by omega),
          snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
          snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
          snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
          snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
          snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
          snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
          snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
          snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
          snoc_eq]
        have h0 : (![ω₁, H, i, U, n] : Fin 5 → M) ⟨0, by omega⟩ = ω₁ := rfl
        have h1 : (![ω₁, H, i, U, n] : Fin 5 → M) ⟨1, by omega⟩ = H := rfl
        have h2 : (![ω₁, H, i, U, n] : Fin 5 → M) ⟨2, by omega⟩ = i := rfl
        have h3 : (![ω₁, H, i, U, n] : Fin 5 → M) ⟨3, by omega⟩ = U := rfl
        have h4 : (![ω₁, H, i, U, n] : Fin 5 → M) ⟨4, by omega⟩ = n := rfl
        simp only [h0, h1, h2, h3, h4]
        refine and_congr_right fun hp => ?_
        have hpip : Mem (pair i p) (prod hM ω₁ ω₁) := (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩
        exact ⟨fun ⟨x, un, hx, hun, hxu⟩ => by rwa [val_eq_of_app hH hpip hx, val_eq_of_app hUf hn hun],
          fun hxu => ⟨val H (pair i p), val U n, app_val_of_funcOn hH hpip, app_val_of_funcOn hUf hn, hxu⟩⟩)
    exact ⟨C, fun p => (hC p).trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩⟩
  let isBadFm (om1i hi ui ii ni : ℕ) : Fm :=
    exF fun C => andF (isPreAt om1i hi ui ii ni C) (notF (injects (varT C) omT))
  let isBad (i n : M) : Prop := ∃ C : M,
    (∀ p : M, Mem p C ↔ Mem p ω₁ ∧ Mem (val H (pair i p)) (val U n)) ∧ ¬ Countable_M C
  have hreal_bad : ∀ (k om1i hi ui ii ni : ℕ)
      (h1 : om1i < k) (h2 : hi < k) (h3 : ui < k) (h4 : ii < k) (h5 : ni < k)
      (xs : Fin k → M),
      xs ⟨om1i, h1⟩ = ω₁ → xs ⟨hi, h2⟩ = H → xs ⟨ui, h3⟩ = U →
      Mem (xs ⟨ii, h4⟩) ω₁ → Mem (xs ⟨ni, h5⟩) om →
      ((isBadFm om1i hi ui ii ni k).Realize Empty.elim xs ↔ isBad (xs ⟨ii, h4⟩) (xs ⟨ni, h5⟩)) := by
    intro k om1i hi ui ii ni h1 h2 h3 h4 h5 xs ho hh hu hii hni
    unfold isBadFm isBad Countable_M
    simp only [realize_exF, realize_andF, realize_notF,
      realize_injects_var_om (show k < k + 1 by omega), snoc_eq]
    refine exists_congr fun C => and_congr ?_ Iff.rfl
    rw [hreal_pre (k + 1) om1i hi ui ii ni k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _
      (by rw [snoc_lt _ _ (show om1i < k + 1 by omega) h1]; exact ho)
      (by rw [snoc_lt _ _ (show hi < k + 1 by omega) h2]; exact hh)
      (by rw [snoc_lt _ _ (show ui < k + 1 by omega) h3]; exact hu)
      (by rw [snoc_lt _ _ (show ii < k + 1 by omega) h4]; exact hii)
      (by rw [snoc_lt _ _ (show ni < k + 1 by omega) h5]; exact hni)]
    simp only [snoc_lt _ _ (show ii < k + 1 by omega) h4,
      snoc_lt _ _ (show ni < k + 1 by omega) h5, snoc_eq]
  have hbad_ex : ∀ i : M, Mem i ω₁ → ∃ n : M, Mem n om ∧ isBad i n := fun i hi => by
    by_contra hno; push Not at hno
    let famFm : Fm := andF (memF (varT 4) omT) (isPreAt 0 1 2 3 4 5)
    obtain ⟨fam, hfam, hfam_v0⟩ := mk_fun_of_graph hM om (pow ω₁) famFm ![ω₁, H, U, i]
      (fun n C => Mem n om ∧ ∀ p : M, Mem p C ↔ Mem p ω₁ ∧ Mem (val H (pair i p)) (val U n))
      (fun n C => by
        simp only [famFm, realize_andF, realize_memF, realize_omT,
          realize_varT_lt (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq]
        refine and_congr_right fun hn => ?_
        rw [hreal_pre 6 0 1 2 3 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _
          (by simp [snoc_lt _ _ (show 0 < 6 by omega) (show 0 < 5 by omega), snoc_lt _ _ (show 0 < 5 by omega) (show 0 < 4 by omega)])
          (by simp [snoc_lt _ _ (show 1 < 6 by omega) (show 1 < 5 by omega), snoc_lt _ _ (show 1 < 5 by omega) (show 1 < 4 by omega)])
          (by simp [snoc_lt _ _ (show 2 < 6 by omega) (show 2 < 5 by omega), snoc_lt _ _ (show 2 < 5 by omega) (show 2 < 4 by omega)])
          (by simp [snoc_lt _ _ (show 3 < 6 by omega) (show 3 < 5 by omega), snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega), hi])
          (by simpa [snoc_lt _ _ (show 4 < 6 by omega) (show 4 < 5 by omega), snoc_eq] using hn)]
        simp [snoc_lt _ _ (show 3 < 6 by omega) (show 3 < 5 by omega),
          snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega),
          snoc_lt _ _ (show 4 < 6 by omega) (show 4 < 5 by omega), snoc_eq])
      (fun n hn => by
        obtain ⟨C, hC⟩ := hpre i n hi hn
        exact ⟨C, ⟨hn, hC⟩, fun C' ⟨_, hC'⟩ => ax_ext hM C' C fun p => (hC' p).trans (hC p).symm⟩)
      (fun _ C _ ⟨_, hC⟩ => (ax_pow hM ω₁ C).mpr fun p hp => ((hC p).mp hp).1)
    have hfam_f := ((mem_funSpace_iff hM _ _ fam).mp hfam).2
    have hfam_v : ∀ n : M, Mem n om → ∀ p : M, Mem p (val fam n) ↔ Mem p ω₁ ∧ Mem (val H (pair i p)) (val U n) :=
      fun n hn => (hfam_v0 n hn).2
    have hcov_ω₁ : ∀ p : M, Mem p ω₁ ↔ ∃ n : M, Mem n om ∧ Mem p (val fam n) := fun p => by
      constructor
      · intro hp
        have haS : Mem (val H (pair i p)) S := (hS _).mpr ⟨i, p, hi, hp, rfl⟩
        obtain ⟨n, hn, han⟩ := hcov _ haS
        exact ⟨n, hn, (hfam_v n hn p).mpr ⟨hp, han⟩⟩
      · rintro ⟨n, hn, hpn⟩; exact ((hfam_v n hn p).mp hpn).1
    have hcnt_ω₁ : Countable_M ω₁ := countable_iUnion hM (countable_om hM) hfam_f hcov_ω₁ fun n hn => by
      by_contra hnc; exact hno n hn ⟨val fam n, hfam_v n hn, hnc⟩
    exact hω₁.2.1 hcnt_ω₁
  let minBadFm : Fm := andF (memF (varT 4) omT) (andF (memF (varT 3) (varT 0))
    (andF (isBadFm 0 1 2 3 4) (allIn (varT 4) fun m => notF (isBadFm 0 1 2 3 m))))
  obtain ⟨r, hr, hrv0⟩ := mk_fun_of_graph hM ω₁ om minBadFm ![ω₁, H, U]
    (fun i n => Mem n om ∧ Mem i ω₁ ∧ isBad i n ∧ ∀ m : M, Mem m n → ¬ isBad i m)
    (fun i n => by
      simp only [minBadFm, allIn, realize_andF, realize_memF, realize_omT,
        realize_allF, realize_impF, realize_notF,
        realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq]
      have h0 : (![ω₁, H, U] : Fin 3 → M) ⟨0, by omega⟩ = ω₁ := rfl
      simp only [h0]
      refine and_congr_right fun hn => and_congr_right fun hi => ?_
      rw [hreal_bad 5 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) _
        (by simp [snoc_lt _ _ (show 0 < 5 by omega) (show 0 < 4 by omega), snoc_lt _ _ (show 0 < 4 by omega) (show 0 < 3 by omega)])
        (by simp [snoc_lt _ _ (show 1 < 5 by omega) (show 1 < 4 by omega), snoc_lt _ _ (show 1 < 4 by omega) (show 1 < 3 by omega)])
        (by simp [snoc_lt _ _ (show 2 < 5 by omega) (show 2 < 4 by omega), snoc_lt _ _ (show 2 < 4 by omega) (show 2 < 3 by omega)])
        (by simp [snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega), snoc_eq, hi])
        (by simpa [snoc_eq] using hn)]
      refine and_congr (by simp [snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega), snoc_eq]) ?_
      refine forall_congr' fun m => imp_congr_right fun hm => not_congr ?_
      have hm_o := ord_trans (om_isOrd hM) hn m hm
      rw [hreal_bad 6 0 1 2 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) _
        (by simp [snoc_lt _ _ (show 0 < 6 by omega) (show 0 < 5 by omega), snoc_lt _ _ (show 0 < 5 by omega) (show 0 < 4 by omega), snoc_lt _ _ (show 0 < 4 by omega) (show 0 < 3 by omega)])
        (by simp [snoc_lt _ _ (show 1 < 6 by omega) (show 1 < 5 by omega), snoc_lt _ _ (show 1 < 5 by omega) (show 1 < 4 by omega), snoc_lt _ _ (show 1 < 4 by omega) (show 1 < 3 by omega)])
        (by simp [snoc_lt _ _ (show 2 < 6 by omega) (show 2 < 5 by omega), snoc_lt _ _ (show 2 < 5 by omega) (show 2 < 4 by omega), snoc_lt _ _ (show 2 < 4 by omega) (show 2 < 3 by omega)])
        (by simp [snoc_lt _ _ (show 3 < 6 by omega) (show 3 < 5 by omega), snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega), snoc_eq, hi])
        (by simpa [snoc_eq] using hm_o)]
      simp [snoc_lt _ _ (show 3 < 6 by omega) (show 3 < 5 by omega),
        snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega), snoc_eq])
    (fun i hi => by
      obtain ⟨Nset, hNset⟩ := sep_Fm hM (andF (memF (varT 4) omT) (isBadFm 0 1 2 3 4))
        ![ω₁, H, U, i] om (fun n => Mem n om ∧ isBad i n)
        (fun n => by
          rw [realize_andF, realize_memF, realize_omT,
            realize_varT_lt (show 4 < 5 by omega), snoc_eq]
          refine and_congr_right fun hn => ?_
          rw [hreal_bad 5 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) _
            (by simp [snoc_lt _ _ (show 0 < 5 by omega) (show 0 < 4 by omega)])
            (by simp [snoc_lt _ _ (show 1 < 5 by omega) (show 1 < 4 by omega)])
            (by simp [snoc_lt _ _ (show 2 < 5 by omega) (show 2 < 4 by omega)])
            (by simpa [snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega)] using hi)
            (by simpa [snoc_eq] using hn)]
          simp [snoc_lt _ _ (show 3 < 5 by omega) (show 3 < 4 by omega), snoc_eq])
      have hNne : Nset ≠ emp := by
        obtain ⟨n, hn, hb⟩ := hbad_ex i hi
        exact fun h => ax_emptyset hM n (h ▸ (hNset n).mpr ⟨hn, hn, hb⟩)
      obtain ⟨n₀, hn₀, hmin⟩ := ord_min hM (om_isOrd hM) (fun z hz => ((hNset z).mp hz).1) hNne
      obtain ⟨hn₀_o, _, hb₀⟩ := (hNset n₀).mp hn₀
      refine ⟨n₀, ⟨hn₀_o, hi, hb₀, fun m hm hbm =>
        hmin m ((hNset m).mpr ⟨ord_trans (om_isOrd hM) hn₀_o m hm, ord_trans (om_isOrd hM) hn₀_o m hm, hbm⟩) hm⟩, ?_⟩
      rintro n ⟨hn_o, _, hb, hmin'⟩
      rcases ord_trichotomy (om_isOrd hM) hn_o hn₀_o with rfl | h1 | h2
      · rfl
      · exact (hmin n ((hNset n).mpr ⟨hn_o, hn_o, hb⟩) h1).elim
      · exact (hmin' n₀ h2 hb₀).elim)
    (fun _ _ _ h => h.1)
  have hrf := ((mem_funSpace_iff hM _ _ r).mp hr).2
  have hrv : ∀ i : M, Mem i ω₁ → isBad i (val r i) := fun i hi => (hrv0 i hi).2.2.1
  have hexcl : ∀ i j n : M, Mem i ω₁ → Mem j ω₁ → Mem n om → Mem i j → isBad i n → isBad j n → False := by
    rintro i j n hi hj hn hij ⟨Ci, hCi, hni⟩ ⟨Cj, hCj, hnj⟩
    have hCj_ne : Cj ≠ emp := fun he => hnj (he ▸ countable_emp hM)
    obtain ⟨q, hq⟩ : ∃ q : M, Mem q Cj := by
      by_contra h; push Not at h; exact hCj_ne ((eq_emp_iff hM Cj).mpr h)
    obtain ⟨hqω, hqU⟩ := (hCj q).mp hq
    have hthin_q : Countable_M (binInter hM (val U n) (val H (pair j q))) := (hthin n hn).2 _ hqU
    -- Inject Ci into binInter (val U n) (val H (pair j q)) via p ↦ val H (pair i p).
    let injFm : Fm := app (varT 0) (pairT (varT 1) (varT 2)) (varT 3)
    obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM Ci (binInter hM (val U n) (val H (pair j q))) injFm ![H, i]
      (fun p x => App H (pair i p) x)
      (fun p x => by
        simp [injFm, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega,
          show (2:ℕ) < 4 by omega, show (3:ℕ) < 4 by omega,
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
      (fun p hp => by
        have hpω := ((hCi p).mp hp).1
        have hpip : Mem (pair i p) (prod hM ω₁ ω₁) := (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hpω⟩
        exact ⟨val H (pair i p), app_val_of_funcOn hH hpip, fun x hx => (val_eq_of_app hH hpip hx).symm⟩)
      (fun p x hp hx => by
        obtain ⟨hpω, hpU⟩ := (hCi p).mp hp
        have hpip : Mem (pair i p) (prod hM ω₁ ω₁) := (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hpω⟩
        have hxe : val H (pair i p) = x := val_eq_of_app hH hpip hx
        exact (mem_binInter_iff hM _ _ x).mpr ⟨hxe ▸ hpU, hxe ▸ hsep i j p q hi hj hpω hqω hij⟩)
    have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
    have hg_inj : InjOn_M g Ci (binInter hM (val U n) (val H (pair j q))) :=
      ⟨hgf, fun p1 h1 p2 h2 x _ hx1 hx2 => by
        have hp1 := ((hCi p1).mp h1).1; have hp2 := ((hCi p2).mp h2).1
        have e1 : val H (pair i p1) = x := (val_eq_of_app hH ((pair_mem_prod_iff hM ω₁ ω₁ i p1).mpr ⟨hi, hp1⟩) (hgv p1 h1)).trans (val_eq_of_app hgf h1 hx1)
        have e2 : val H (pair i p2) = x := (val_eq_of_app hH ((pair_mem_prod_iff hM ω₁ ω₁ i p2).mpr ⟨hi, hp2⟩) (hgv p2 h2)).trans (val_eq_of_app hgf h2 hx2)
        rcases ord_trichotomy hω₁.1 hp1 hp2 with rfl | hlt | hgt
        · rfl
        · have h := hrow i p1 p2 hi hp1 hp2 hlt; rw [e1, e2] at h; exact (not_mem_self hM x h).elim
        · have h := hrow i p2 p1 hi hp2 hp1 hgt; rw [e1, e2] at h; exact (not_mem_self hM x h).elim⟩
    exact hni (countable_of_inj hM ⟨g, hg_inj⟩ hthin_q)
  exact hω₁.2.1 ⟨r, hrf, fun i hi j hj n hn hin hjn => by
    have hbi := (val_eq_of_app hrf hi hin) ▸ (hrv i hi)
    have hbj := (val_eq_of_app hrf hj hjn) ▸ (hrv j hj)
    rcases ord_trichotomy hω₁.1 hi hj with rfl | hlt | hgt
    · rfl
    · exact (hexcl i j n hi hj hn hlt hbi hbj).elim
    · exact (hexcl j i n hj hi hn hgt hbj hbi).elim⟩

theorem target_exists (hM : M ⊨ ZFC) {ω₁ ω₂ : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂) :
    ∃ δ : M, Mem δ ω₂ ∧
      ∀ R : M, (Homog true R δ ω₂ ∨ Homog false R δ ω₂) →
        ∃ (H T S : M),
          FuncOn H (prod hM ω₁ ω₁) ω₂ ∧
          FuncOn T (prod hM om om) ω₂ ∧
          (∀ i p q : M, Mem i ω₁ → Mem p ω₁ → Mem q ω₁ → Mem p q →
            Mem (val H (pair i p)) (val H (pair i q))) ∧
          (∀ i j p q : M, Mem i ω₁ → Mem j ω₁ → Mem p ω₁ → Mem q ω₁ → Mem i j →
            Mem (val H (pair i p)) (val H (pair j q))) ∧
          (∀ i p q : M, Mem i om → Mem p om → Mem q om → Mem p q →
            Mem (val T (pair i p)) (val T (pair i q))) ∧
          (∀ i j p q : M, Mem i om → Mem j om → Mem p om → Mem q om → Mem i j →
            Mem (val T (pair i p)) (val T (pair j q))) ∧
          (∀ a : M, Mem a S ↔ ∃ i p : M, Mem i ω₁ ∧ Mem p ω₁ ∧ a = val H (pair i p)) ∧
          (∀ a : M, Mem a S → ∀ m n : M, Mem m om → Mem n om → Mem a (val T (pair m n))) ∧
          ¬ Small hM ω₂ S ∧
          ∃ z : Bool, ∀ a : M, Mem a S → ∀ m n : M, Mem m om → Mem n om →
            (if z then Mem (pair a (val T (pair m n))) R else ¬ Mem (pair a (val T (pair m n))) R) := by
  let P1 := prod hM ω₁ ω₁
  let P0 := prod hM om om
  let Blk := sum_M hM P1 P0
  -- Strict well-order on Blk: (0, (i, p)) < (1, (m, n)); lex within each side.
  let lexOrd (x y : M) : Prop :=
    (∃ i p j q : M, Mem i ω₁ ∧ Mem p ω₁ ∧ Mem j ω₁ ∧ Mem q ω₁ ∧
      x = pair emp (pair i p) ∧ y = pair emp (pair j q) ∧ (Mem i j ∨ (i = j ∧ Mem p q))) ∨
    (∃ i p m n : M, Mem i ω₁ ∧ Mem p ω₁ ∧ Mem m om ∧ Mem n om ∧
      x = pair emp (pair i p) ∧ y = pair one_M (pair m n)) ∨
    (∃ m n k l : M, Mem m om ∧ Mem n om ∧ Mem k om ∧ Mem l om ∧
      x = pair one_M (pair m n) ∧ y = pair one_M (pair k l) ∧ (Mem m k ∨ (m = k ∧ Mem n l)))
  let lexFm : Fm :=
    orF (exIn (varT 0) fun i => exIn (varT 0) fun p => exIn (varT 0) fun j => exIn (varT 0) fun q =>
          andF (eqF (varT 1) (pairT empT (pairT (varT i) (varT p))))
            (andF (eqF (varT 2) (pairT empT (pairT (varT j) (varT q))))
              (orF (memF (varT i) (varT j)) (andF (eqF (varT i) (varT j)) (memF (varT p) (varT q))))))
      (orF (exIn (varT 0) fun i => exIn (varT 0) fun p => exIn omT fun m => exIn omT fun n =>
            andF (eqF (varT 1) (pairT empT (pairT (varT i) (varT p))))
              (eqF (varT 2) (pairT (powT empT) (pairT (varT m) (varT n)))))
           (exIn omT fun m => exIn omT fun n => exIn omT fun k => exIn omT fun l =>
            andF (eqF (varT 1) (pairT (powT empT) (pairT (varT m) (varT n))))
              (andF (eqF (varT 2) (pairT (powT empT) (pairT (varT k) (varT l))))
                (orF (memF (varT m) (varT k)) (andF (eqF (varT m) (varT k)) (memF (varT n) (varT l)))))))
  obtain ⟨Rblk, hRblk⟩ := sep_prod_exists hM Blk Blk lexFm ![ω₁] lexOrd
    (fun x y => by
      simp only [lexFm, lexOrd, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_orF, realize_exF, realize_andF, realize_eqF, realize_memF, realize_pairT,
        realize_empT, realize_powT, realize_omT,
        realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (0:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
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
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq, Matrix.cons_val_zero, one_M]
      have hω0 : (![ω₁] : Fin 1 → M) ⟨0, by omega⟩ = ω₁ := rfl
      simp only [hω0]
      refine or_congr ?_ (or_congr ?_ ?_)
      · refine exists_congr fun i => ?_
        constructor
        · rintro ⟨hi, p, hp, j, hj, q, hq, hx, hy, ho⟩; exact ⟨p, j, q, hi, hp, hj, hq, hx, hy, ho⟩
        · rintro ⟨p, j, q, hi, hp, hj, hq, hx, hy, ho⟩; exact ⟨hi, p, hp, j, hj, q, hq, hx, hy, ho⟩
      · refine exists_congr fun i => ?_
        constructor
        · rintro ⟨hi, p, hp, m, hm, n, hn, hx, hy⟩; exact ⟨p, m, n, hi, hp, hm, hn, hx, hy⟩
        · rintro ⟨p, m, n, hi, hp, hm, hn, hx, hy⟩; exact ⟨hi, p, hp, m, hm, n, hn, hx, hy⟩
      · refine exists_congr fun m => ?_
        constructor
        · rintro ⟨hm, n, hn, k, hk, l, hl, hx, hy, ho⟩; exact ⟨n, k, l, hm, hn, hk, hl, hx, hy, ho⟩
        · rintro ⟨n, k, l, hm, hn, hk, hl, hx, hy, ho⟩; exact ⟨hm, n, hn, k, hk, l, hl, hx, hy, ho⟩)
  have hR_iff : ∀ x y : M, Mem x Blk → Mem y Blk → (Mem (pair x y) Rblk ↔ lexOrd x y) :=
    fun x y hx hy => by
      rw [hRblk]
      exact ⟨fun ⟨a, b, _, _, he, h⟩ => by obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM x y a b).mp he; exact h,
        fun h => ⟨x, y, hx, hy, rfl, h⟩⟩
  have hwo : IsStrictWO hM Blk Rblk := by
    refine ⟨fun z hz => by
      obtain ⟨x, y, hx, hy, rfl, _⟩ := (hRblk z).mp hz
      exact (pair_mem_prod_iff hM Blk Blk x y).mpr ⟨hx, hy⟩, ?_, ?_⟩
    · intro x y hx hy
      rw [hR_iff x y hx hy, hR_iff y x hy hx]
      rcases (mem_sum_iff hM P1 P0 x).mp hx with ⟨p1, hp1, rfl⟩ | ⟨q1, hq1, rfl⟩ <;>
      rcases (mem_sum_iff hM P1 P0 y).mp hy with ⟨p2, hp2, rfl⟩ | ⟨q2, hq2, rfl⟩
      · obtain ⟨i, p, hi, hp, rfl⟩ := (mem_prod_iff hM ω₁ ω₁ p1).mp hp1
        obtain ⟨j, q, hj, hq, rfl⟩ := (mem_prod_iff hM ω₁ ω₁ p2).mp hp2
        rcases ord_trichotomy hω₁.1 hi hj with rfl | hij | hji
        · rcases ord_trichotomy hω₁.1 hp hq with rfl | hpq | hqp
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl ⟨i, p, i, q, hi, hp, hi, hq, rfl, rfl, Or.inr ⟨rfl, hpq⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨i, q, i, p, hi, hq, hi, hp, rfl, rfl, Or.inr ⟨rfl, hqp⟩⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨i, p, j, q, hi, hp, hj, hq, rfl, rfl, Or.inl hij⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨j, q, i, p, hj, hq, hi, hp, rfl, rfl, Or.inl hji⟩))
      · obtain ⟨i, p, hi, hp, rfl⟩ := (mem_prod_iff hM ω₁ ω₁ p1).mp hp1
        obtain ⟨m, n, hm, hn, rfl⟩ := (mem_prod_iff hM om om q2).mp hq2
        exact Or.inr (Or.inl (Or.inr (Or.inl ⟨i, p, m, n, hi, hp, hm, hn, rfl, rfl⟩)))
      · obtain ⟨m, n, hm, hn, rfl⟩ := (mem_prod_iff hM om om q1).mp hq1
        obtain ⟨i, p, hi, hp, rfl⟩ := (mem_prod_iff hM ω₁ ω₁ p2).mp hp2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, m, n, hi, hp, hm, hn, rfl, rfl⟩)))
      · obtain ⟨m, n, hm, hn, rfl⟩ := (mem_prod_iff hM om om q1).mp hq1
        obtain ⟨k, l, hk, hl, rfl⟩ := (mem_prod_iff hM om om q2).mp hq2
        rcases ord_trichotomy (om_isOrd hM) hm hk with rfl | hmk | hkm
        · rcases ord_trichotomy (om_isOrd hM) hn hl with rfl | hnl | hln
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨m, n, m, l, hm, hn, hm, hl, rfl, rfl, Or.inr ⟨rfl, hnl⟩⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, l, m, n, hm, hl, hm, hn, rfl, rfl, Or.inr ⟨rfl, hln⟩⟩)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨m, n, k, l, hm, hn, hk, hl, rfl, rfl, Or.inl hmk⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, l, m, n, hk, hl, hm, hn, rfl, rfl, Or.inl hkm⟩)))
    · intro Z hZ hZne
      -- Minimum helper for any nonempty Z' ⊆ prod α α.
      have hlex_min : ∀ (α Z' : M), IsOrd α → Sub Z' (prod hM α α) → Z' ≠ emp →
          ∃ i p : M, Mem i α ∧ Mem p α ∧ Mem (pair i p) Z' ∧
            ∀ j q : M, Mem j α → Mem q α → Mem (pair j q) Z' →
              ¬ (Mem j i ∨ (j = i ∧ Mem q p)) := fun α Z' hα hZ' hne => by
        obtain ⟨Fst, hFst⟩ := sep_Fm hM (exIn (varT 1) fun p => memF (pairT (varT 2) (varT p)) (varT 0))
          ![Z', α] α (fun i => ∃ p : M, Mem p α ∧ Mem (pair i p) Z')
          (fun i => by
            simp [exIn, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
              show (3:ℕ) < 4 by omega,
              snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
              snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
              snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
              snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
        have hFne : Fst ≠ emp := by
          have hex : ∃ w : M, Mem w Z' := by by_contra h; push Not at h; exact hne ((eq_emp_iff hM Z').mpr h)
          obtain ⟨w, hw⟩ := hex
          obtain ⟨i, p, hi, hp, rfl⟩ := (mem_prod_iff hM α α w).mp (hZ' w hw)
          exact fun he => ax_emptyset hM i (he ▸ (hFst i).mpr ⟨hi, p, hp, hw⟩)
        obtain ⟨i₀, hi₀, hi₀_min⟩ := ord_min hM hα (fun z hz => ((hFst z).mp hz).1) hFne
        obtain ⟨hi₀α, p₀, hp₀α, hw₀⟩ := (hFst i₀).mp hi₀
        obtain ⟨Snd, hSnd⟩ := sep_Fm hM (memF (pairT (varT 1) (varT 2)) (varT 0))
          ![Z', i₀] α (fun p => Mem (pair i₀ p) Z')
          (fun p => by
            simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
              snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
              snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
        have hSne : Snd ≠ emp := fun he => ax_emptyset hM p₀ (he ▸ (hSnd p₀).mpr ⟨hp₀α, hw₀⟩)
        obtain ⟨p₁, hp₁, hp₁_min⟩ := ord_min hM hα (fun z hz => ((hSnd z).mp hz).1) hSne
        obtain ⟨hp₁α, hw₁⟩ := (hSnd p₁).mp hp₁
        refine ⟨i₀, p₁, hi₀α, hp₁α, hw₁, fun j q hj hq hjq hlt => ?_⟩
        rcases hlt with hji | ⟨rfl, hqp⟩
        · exact hi₀_min j ((hFst j).mpr ⟨hj, q, hq, hjq⟩) hji
        · exact hp₁_min q ((hSnd q).mpr ⟨hq, hjq⟩) hqp
      obtain ⟨Z1, hZ1⟩ := sep_Fm hM (memF (pairT empT (varT 1)) (varT 0)) ![Z] P1
        (fun p => Mem (pair emp p) Z)
        (fun p => by simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega,
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega), snoc_eq])
      by_cases hZ1ne : Z1 = emp
      · obtain ⟨Z2, hZ2⟩ := sep_Fm hM (memF (pairT (powT empT) (varT 1)) (varT 0)) ![Z] P0
          (fun q => Mem (pair one_M q) Z)
          (fun q => by simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega,
            snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega), snoc_eq, one_M])
        have hZ2ne : Z2 ≠ emp := fun he => hZne ((eq_emp_iff hM Z).mpr fun w hw => by
          rcases (mem_sum_iff hM P1 P0 w).mp (hZ w hw) with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · exact ax_emptyset hM p (hZ1ne ▸ (hZ1 p).mpr ⟨hp, hw⟩)
          · exact ax_emptyset hM q (he ▸ (hZ2 q).mpr ⟨hq, hw⟩))
        obtain ⟨m, n, hm, hn, hmn, hmin⟩ := hlex_min om Z2 (om_isOrd hM) (fun z hz => ((hZ2 z).mp hz).1) hZ2ne
        refine ⟨pair one_M (pair m n), ((hZ2 _).mp hmn).2, fun w hw hlt => ?_⟩
        rw [hR_iff w _ (hZ w hw) (hZ _ ((hZ2 _).mp hmn).2)] at hlt
        rcases hlt with ⟨_, _, _, _, _, _, _, _, _, hy, _⟩ | ⟨i, p, _, _, _, _, hp, _, hx, _⟩ |
          ⟨k, l, _, _, hk, hl, _, _, hx, hy, hord⟩
        · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp hy).1).elim
        · have ⟨hi', hp'⟩ := (pair_mem_prod_iff hM ω₁ ω₁ i p).mp (by
            rcases (mem_sum_iff hM P1 P0 w).mp (hZ w hw) with ⟨p', hp', he⟩ | ⟨q', _, he⟩
            · exact ((ax_pair_inj hM _ _ _ _).mp (hx.symm.trans he)).2 ▸ hp'
            · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp (hx.symm.trans he)).1.symm).elim)
          exact ax_emptyset hM (pair i p) (hZ1ne ▸ (hZ1 _).mpr ⟨(pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi', hp'⟩, hx ▸ hw⟩)
        · obtain ⟨_, hpe⟩ := (ax_pair_inj hM _ _ _ _).mp hy
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp hpe
          exact hmin k l hk hl ((hZ2 _).mpr ⟨(pair_mem_prod_iff hM om om k l).mpr ⟨hk, hl⟩, hx ▸ hw⟩) hord
      · obtain ⟨i, p, hi, hp, hip, hmin⟩ := hlex_min ω₁ Z1 hω₁.1 (fun z hz => ((hZ1 z).mp hz).1) hZ1ne
        refine ⟨pair emp (pair i p), ((hZ1 _).mp hip).2, fun w hw hlt => ?_⟩
        rw [hR_iff w _ (hZ w hw) (hZ _ ((hZ1 _).mp hip).2)] at hlt
        rcases hlt with ⟨j, q, _, _, hj, hq, _, _, hx, hy, hord⟩ | ⟨_, _, _, _, _, _, _, _, _, hy⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hy, _⟩
        · obtain ⟨_, hpe⟩ := (ax_pair_inj hM _ _ _ _).mp hy
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp hpe
          exact hmin j q hj hq ((hZ1 _).mpr ⟨(pair_mem_prod_iff hM ω₁ ω₁ j q).mpr ⟨hj, hq⟩, hx ▸ hw⟩) hord
        · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp hy).1.symm).elim
        · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp hy).1.symm).elim
  obtain ⟨δ, e, hδ_ord, he_bij, he_mono⟩ := wo_has_collapse hM hwo
  have hBlk_inj_ω₁ : Injects Blk ω₁ := by
    obtain ⟨e1, he1, he1i⟩ := ω₁_prod_self_inj hM hω₁
    obtain ⟨e0, he0, he0i⟩ := inj_trans (om_prod_self_inj_ZFC hM).choose_spec
      (injects_of_sub hM (ord_trans hω₁.1 (om_lt_ω₁ hM hω₁))).choose_spec hM
    let φs : Fm :=
      orF (exF fun p => exF fun y => andF (eqF (varT 2) (pairT empT (varT p)))
            (andF (app (varT 0) (varT p) (varT y)) (eqF (varT 3) (pairT empT (varT y)))))
          (exF fun q => exF fun y => andF (eqF (varT 2) (pairT (powT empT) (varT q)))
            (andF (app (varT 1) (varT q) (varT y)) (eqF (varT 3) (pairT (powT empT) (varT y)))))
    obtain ⟨es, hes, hes_v⟩ := mk_fun_of_graph hM Blk (sum_M hM ω₁ ω₁) φs ![e1, e0]
      (fun x z => (∃ p y : M, x = pair emp p ∧ App e1 p y ∧ z = pair emp y) ∨
                  (∃ q y : M, x = pair one_M q ∧ App e0 q y ∧ z = pair one_M y))
      (fun x z => by
        simp [φs, show (0:ℕ) < 6 by omega, show (1:ℕ) < 6 by omega, show (2:ℕ) < 6 by omega,
          show (3:ℕ) < 6 by omega, show (4:ℕ) < 6 by omega, show (5:ℕ) < 6 by omega,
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
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega), snoc_eq, one_M])
      (fun x hx => by
        rcases (mem_sum_iff hM P1 P0 x).mp hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · refine ⟨pair emp (val e1 p), Or.inl ⟨p, val e1 p, rfl, app_val_of_funcOn he1 hp, rfl⟩, ?_⟩
          rintro z (⟨p', y', he, hpy, rfl⟩ | ⟨_, _, he, _⟩)
          · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
            rw [val_eq_of_app he1 hp hpy]
          · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim
        · refine ⟨pair one_M (val e0 q), Or.inr ⟨q, val e0 q, rfl, app_val_of_funcOn he0 hq, rfl⟩, ?_⟩
          rintro z (⟨_, _, he, _⟩ | ⟨q', y', he, hqy, rfl⟩)
          · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1).elim
          · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
            rw [val_eq_of_app he0 hq hqy])
      (fun x z hx hc => by
        rcases (mem_sum_iff hM P1 P0 x).mp hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · rcases hc with ⟨p', y, he, hpy, rfl⟩ | ⟨_, _, he, _⟩
          · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
            exact (mem_sum_iff hM ω₁ ω₁ _).mpr (Or.inl ⟨y, val_eq_of_app he1 hp hpy ▸ val_mem_cod he1 hp, rfl⟩)
          · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim
        · rcases hc with ⟨_, _, he, _⟩ | ⟨q', y, he, hqy, rfl⟩
          · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1).elim
          · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
            exact (mem_sum_iff hM ω₁ ω₁ _).mpr (Or.inr ⟨y, val_eq_of_app he0 hq hqy ▸ val_mem_cod he0 hq, rfl⟩))
    have hesf := ((mem_funSpace_iff hM _ _ es).mp hes).2
    have hes_inj : InjOn_M es Blk (sum_M hM ω₁ ω₁) :=
      ⟨hesf, fun x1 h1 x2 h2 z _ hz1 hz2 => by
        have c1 := (val_eq_of_app hesf h1 hz1).symm ▸ hes_v x1 h1
        have c2 := (val_eq_of_app hesf h2 hz2).symm ▸ hes_v x2 h2
        rcases c1 with ⟨p1, y1, rfl, hp1, he1'⟩ | ⟨q1, y1, rfl, hq1, he1'⟩ <;>
        rcases c2 with ⟨p2, y2, rfl, hp2, he2'⟩ | ⟨q2, y2, rfl, hq2, he2'⟩
        · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (he1'.symm.trans he2')
          have hp1m : Mem p1 P1 := by
            rcases (mem_sum_iff hM P1 P0 _).mp h1 with ⟨p, hp, he⟩ | ⟨_, _, he⟩
            · exact ((ax_pair_inj hM _ _ _ _).mp he).2 ▸ hp
            · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim
          have hp2m : Mem p2 P1 := by
            rcases (mem_sum_iff hM P1 P0 _).mp h2 with ⟨p, hp, he⟩ | ⟨_, _, he⟩
            · exact ((ax_pair_inj hM _ _ _ _).mp he).2 ▸ hp
            · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim
          rw [he1i p1 hp1m p2 hp2m y1 (val_eq_of_app he1 hp1m hp1 ▸ val_mem_cod he1 hp1m) hp1 hp2]
        · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp (he1'.symm.trans he2')).1.symm).elim
        · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp (he1'.symm.trans he2')).1).elim
        · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (he1'.symm.trans he2')
          have hq1m : Mem q1 P0 := by
            rcases (mem_sum_iff hM P1 P0 _).mp h1 with ⟨_, _, he⟩ | ⟨q, hq, he⟩
            · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1).elim
            · exact ((ax_pair_inj hM _ _ _ _).mp he).2 ▸ hq
          have hq2m : Mem q2 P0 := by
            rcases (mem_sum_iff hM P1 P0 _).mp h2 with ⟨_, _, he⟩ | ⟨q, hq, he⟩
            · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he).1).elim
            · exact ((ax_pair_inj hM _ _ _ _).mp he).2 ▸ hq
          rw [he0i q1 hq1m q2 hq2m y1 (val_eq_of_app he0 hq1m hq1 ▸ val_mem_cod he0 hq1m) hq1 hq2]⟩
    exact inj_trans hes_inj (ω₁_sum_self_inj hM hω₁).choose_spec hM
  have hδ_lt : Mem δ ω₂ := by
    rcases ord_trichotomy_all hM hδ_ord hω₂.1 with rfl | hlt | hgt
    · exact (hω₂.2.1 (inj_trans he_bij.1 hBlk_inj_ω₁.choose_spec hM)).elim
    · exact hlt
    · exact (hω₂.2.1 (inj_trans (inj_trans (injects_of_sub hM (ord_trans hδ_ord hgt)).choose_spec he_bij.1 hM).choose_spec hBlk_inj_ω₁.choose_spec hM)).elim
  refine ⟨δ, hδ_lt, fun R hR => ?_⟩
  obtain ⟨z, f, hf, hhom⟩ : ∃ (z : Bool) (f : M), FuncOn f δ ω₂ ∧
      ∀ a b : M, Mem a δ → Mem b a →
        Mem (val f b) (val f a) ∧ (if z then Mem (pair (val f b) (val f a)) R else ¬ Mem (pair (val f b) (val f a)) R) := by
    rcases hR with ⟨f, hf, hh⟩ | ⟨f, hf, hh⟩
    · exact ⟨true, f, hf, fun a b ha hb => hh a ha b hb (val f b)
        (val_mem_cod hf (ord_trans hδ_ord ha b hb)) (val f a) (val_mem_cod hf ha)
        (app_val_of_funcOn hf (ord_trans hδ_ord ha b hb)) (app_val_of_funcOn hf ha)⟩
    · exact ⟨false, f, hf, fun a b ha hb => hh a ha b hb (val f b)
        (val_mem_cod hf (ord_trans hδ_ord ha b hb)) (val f a) (val_mem_cod hf ha)
        (app_val_of_funcOn hf (ord_trans hδ_ord ha b hb)) (app_val_of_funcOn hf ha)⟩
  obtain ⟨ei, _, hei_bij, _, hei_r⟩ := inv_func_on_exists hM he_bij
  have mk_tag : ∀ (tag dom : M) (htag : ∀ x : M, Mem x dom → Mem (pair tag x) Blk) (tf : Fm),
      (∀ x y : M, (tf 3).Realize Empty.elim (Fin.snoc (Fin.snoc ![tag] x) y) ↔ y = pair tag x) →
      ∃ G : M, FuncOn G dom ω₂ ∧ ∀ x : M, Mem x dom → val G x = val f (val ei (pair tag x)) := by
    intro tag dom htag tf htf
    obtain ⟨ι, hι, hι_v⟩ := mk_fun_of_graph hM dom Blk tf ![tag] (fun x y => y = pair tag x) htf
      (fun x _ => ⟨pair tag x, rfl, fun _ h => h⟩) (fun x _ hx hy => hy ▸ htag x hx)
    have hιf := ((mem_funSpace_iff hM _ _ ι).mp hι).2
    obtain ⟨c1, hc1, hc1v⟩ := comp_exists hM hιf hei_bij.1.1
    have hc1f := ((mem_funSpace_iff hM _ _ c1).mp hc1).2
    obtain ⟨G, hG, hGv⟩ := comp_exists hM hc1f hf
    have hGf := ((mem_funSpace_iff hM _ _ G).mp hG).2
    exact ⟨G, hGf, fun x hx => by rw [hGv x hx, hc1v x hx, hι_v x hx]⟩
  obtain ⟨H, hH, hHv⟩ := mk_tag emp P1 (fun x hx => (mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨x, hx, rfl⟩))
    (eqF (varT 2) (pairT empT (varT 1)))
    (fun x y => by simp [show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega, snoc_lt _ _ (show 1 < 3 by omega) (show 1 < 2 by omega), snoc_eq])
  obtain ⟨T, hT, hTv⟩ := mk_tag one_M P0 (fun x hx => (mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨x, hx, rfl⟩))
    (eqF (varT 2) (pairT (powT empT) (varT 1)))
    (fun x y => by simp [show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega, snoc_lt _ _ (show 1 < 3 by omega) (show 1 < 2 by omega), snoc_eq, one_M])
  obtain ⟨S, hS⟩ := image_exists hM hH P1 (sub_refl P1)
  have hS_iff : ∀ a : M, Mem a S ↔ ∃ i p : M, Mem i ω₁ ∧ Mem p ω₁ ∧ a = val H (pair i p) := fun a => by
    rw [hS]; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, p, hi, hp, rfl⟩ := (mem_prod_iff hM ω₁ ω₁ x).mp hx
      exact ⟨i, p, hi, hp, rfl⟩
    · rintro ⟨i, p, hi, hp, rfl⟩
      exact ⟨pair i p, (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩, rfl⟩
  have hlt_ord : ∀ x y : M, Mem x Blk → Mem y Blk → lexOrd x y →
      Mem (val f (val ei x)) (val f (val ei y)) ∧
      (if z then Mem (pair (val f (val ei x)) (val f (val ei y))) R
       else ¬ Mem (pair (val f (val ei x)) (val f (val ei y))) R) := fun x y hx hy hxy => by
    have hix := val_mem_cod hei_bij.1.1 hx
    have hiy := val_mem_cod hei_bij.1.1 hy
    have hlt := (he_mono (val ei x) (val ei y) hix hiy).mpr (by rw [hei_r x hx, hei_r y hy]; exact (hR_iff x y hx hy).mpr hxy)
    exact hhom (val ei y) (val ei x) hiy hlt
  have hrow : ∀ i p q : M, Mem i ω₁ → Mem p ω₁ → Mem q ω₁ → Mem p q →
      Mem (val H (pair i p)) (val H (pair i q)) := fun i p q hi hp hq hpq => by
    rw [hHv _ ((pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩),
        hHv _ ((pair_mem_prod_iff hM ω₁ ω₁ i q).mpr ⟨hi, hq⟩)]
    exact (hlt_ord _ _ ((mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨_, (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩, rfl⟩))
      ((mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨_, (pair_mem_prod_iff hM ω₁ ω₁ i q).mpr ⟨hi, hq⟩, rfl⟩))
      (Or.inl ⟨i, p, i, q, hi, hp, hi, hq, rfl, rfl, Or.inr ⟨rfl, hpq⟩⟩)).1
  have hsep : ∀ i j p q : M, Mem i ω₁ → Mem j ω₁ → Mem p ω₁ → Mem q ω₁ → Mem i j →
      Mem (val H (pair i p)) (val H (pair j q)) := fun i j p q hi hj hp hq hij => by
    rw [hHv _ ((pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩),
        hHv _ ((pair_mem_prod_iff hM ω₁ ω₁ j q).mpr ⟨hj, hq⟩)]
    exact (hlt_ord _ _ ((mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨_, (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩, rfl⟩))
      ((mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨_, (pair_mem_prod_iff hM ω₁ ω₁ j q).mpr ⟨hj, hq⟩, rfl⟩))
      (Or.inl ⟨i, p, j, q, hi, hp, hj, hq, rfl, rfl, Or.inl hij⟩)).1
  refine ⟨H, T, S, hH, hT, hrow, hsep, ?_, ?_, hS_iff, ?_,
    notSmall_blocks1170 hM hω₁ hω₂ hH hrow hsep hS_iff, z, ?_⟩
  · intro i p q hi hp hq hpq
    rw [hTv _ ((pair_mem_prod_iff hM om om i p).mpr ⟨hi, hp⟩),
        hTv _ ((pair_mem_prod_iff hM om om i q).mpr ⟨hi, hq⟩)]
    exact (hlt_ord _ _ ((mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨_, (pair_mem_prod_iff hM om om i p).mpr ⟨hi, hp⟩, rfl⟩))
      ((mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨_, (pair_mem_prod_iff hM om om i q).mpr ⟨hi, hq⟩, rfl⟩))
      (Or.inr (Or.inr ⟨i, p, i, q, hi, hp, hi, hq, rfl, rfl, Or.inr ⟨rfl, hpq⟩⟩))).1
  · intro i j p q hi hj hp hq hij
    rw [hTv _ ((pair_mem_prod_iff hM om om i p).mpr ⟨hi, hp⟩),
        hTv _ ((pair_mem_prod_iff hM om om j q).mpr ⟨hj, hq⟩)]
    exact (hlt_ord _ _ ((mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨_, (pair_mem_prod_iff hM om om i p).mpr ⟨hi, hp⟩, rfl⟩))
      ((mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨_, (pair_mem_prod_iff hM om om j q).mpr ⟨hj, hq⟩, rfl⟩))
      (Or.inr (Or.inr ⟨i, p, j, q, hi, hp, hj, hq, rfl, rfl, Or.inl hij⟩))).1
  · intro a ha m n hm hn
    obtain ⟨i, p, hi, hp, rfl⟩ := (hS_iff a).mp ha
    rw [hHv _ ((pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩),
        hTv _ ((pair_mem_prod_iff hM om om m n).mpr ⟨hm, hn⟩)]
    exact (hlt_ord _ _ ((mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨_, (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩, rfl⟩))
      ((mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨_, (pair_mem_prod_iff hM om om m n).mpr ⟨hm, hn⟩, rfl⟩))
      (Or.inr (Or.inl ⟨i, p, m, n, hi, hp, hm, hn, rfl, rfl⟩))).1
  · intro a ha m n hm hn
    obtain ⟨i, p, hi, hp, rfl⟩ := (hS_iff a).mp ha
    rw [hHv _ ((pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩),
        hTv _ ((pair_mem_prod_iff hM om om m n).mpr ⟨hm, hn⟩)]
    exact (hlt_ord _ _ ((mem_sum_iff hM P1 P0 _).mpr (Or.inl ⟨_, (pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩, rfl⟩))
      ((mem_sum_iff hM P1 P0 _).mpr (Or.inr ⟨_, (pair_mem_prod_iff hM om om m n).mpr ⟨hm, hn⟩, rfl⟩))
      (Or.inr (Or.inl ⟨i, p, m, n, hi, hp, hm, hn, rfl, rfl⟩))).2

end Card1170

end Erdos1170V2
