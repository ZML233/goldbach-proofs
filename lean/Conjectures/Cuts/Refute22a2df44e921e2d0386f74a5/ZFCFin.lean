import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCOrd

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Omega addition and subtraction, Godel pairing for ordinals (giving both
om x om -> om and omega1 x omega1 -> omega1), and countability closure
lemmas inside an arbitrary model M of ZFC.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section OmArith
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Successor function on om -/

lemma succFun_exists (hM : M ⊨ ZFC) :
    ∃ s : M, Mem s (funSpace hM om om) ∧ ∀ k : M, Mem k om → val s k = succ hM k := by
  let φ : Fm := allF fun z => iffF (memF (varT z) (varT 1))
    (orF (memF (varT z) (varT 0)) (eqF (varT z) (varT 0)))
  obtain ⟨s, hs, hsv⟩ := mk_fun_of_graph hM om om φ Fin.elim0
    (fun k y => y = succ hM k)
    (fun k y => by
      simp only [φ, realize_allF, realize_iffF, realize_memF, realize_orF, realize_eqF,
        realize_varT_lt (show (0:ℕ) < 3 by omega),
        realize_varT_lt (show (1:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_eq]
      exact ⟨fun h => ax_ext hM y (succ hM k) fun z => (h z).trans (mem_succ_iff hM k z).symm,
        fun he z => by rw [he]; exact mem_succ_iff hM k z⟩)
    (fun k _ => ⟨succ hM k, rfl, fun _ h => h⟩)
    (fun k y hk hy => hy ▸ om_succ_mem hM hk)
  exact ⟨s, hs, hsv⟩

noncomputable def succFun (hM : M ⊨ ZFC) : M := (succFun_exists hM).choose
lemma succFun_mem (hM : M ⊨ ZFC) : Mem (succFun hM) (funSpace hM om om) :=
  (succFun_exists hM).choose_spec.1
lemma succFun_val (hM : M ⊨ ZFC) {k : M} (hk : Mem k om) : val (succFun hM) k = succ hM k :=
  (succFun_exists hM).choose_spec.2 k hk

/-! ### Addition and subtraction on om -/

lemma omAddFun_exists (hM : M ⊨ ZFC) (a : M) (ha : Mem a om) :
    ∃ f : M, Mem f (funSpace hM om om) ∧ val f emp = a ∧
      ∀ b : M, Mem b om → val f (succ hM b) = succ hM (val f b) := by
  have hs := ((mem_funSpace_iff hM om om (succFun hM)).mp (succFun_mem hM)).2
  obtain ⟨f, hf, h0, hst⟩ := natRec_exists hM om a (succFun hM) ha hs
  refine ⟨f, hf, h0, fun b hb => ?_⟩
  rw [hst b hb, succFun_val hM (val_mem_cod ((mem_funSpace_iff hM om om f).mp hf).2 hb)]

noncomputable def omAdd (hM : M ⊨ ZFC) (a b : M) : M :=
  letI := Classical.propDecidable
  if ha : Mem a om then val (omAddFun_exists hM a ha).choose b else emp

lemma omAdd_fun_param (hM : M ⊨ ZFC) (a : M) (ha : Mem a om) :
    ∃ f : M, Mem f (funSpace hM om om) ∧ ∀ b : M, Mem b om → val f b = omAdd hM a b := by
  letI := Classical.propDecidable
  refine ⟨(omAddFun_exists hM a ha).choose, (omAddFun_exists hM a ha).choose_spec.1, fun b _ => ?_⟩
  simp [omAdd, ha]

lemma omAdd_mem (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om) :
    Mem (omAdd hM a b) om := by
  obtain ⟨f, hf, hfv⟩ := omAdd_fun_param hM a ha
  rw [← hfv b hb]
  exact val_mem_cod ((mem_funSpace_iff hM om om f).mp hf).2 hb

lemma omAdd_zero (hM : M ⊨ ZFC) {a : M} (ha : Mem a om) : omAdd hM a emp = a := by
  letI := Classical.propDecidable
  simp only [omAdd, ha, ↓reduceDIte]
  exact (omAddFun_exists hM a ha).choose_spec.2.1

lemma omAdd_succ (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om) :
    omAdd hM a (succ hM b) = succ hM (omAdd hM a b) := by
  letI := Classical.propDecidable
  simp only [omAdd, ha, ↓reduceDIte]
  exact (omAddFun_exists hM a ha).choose_spec.2.2 b hb

lemma om_fun_induct (hM : M ⊨ ZFC) {f g : M} (hf : FuncOn f om om) (hg : FuncOn g om om)
    (h0 : val f emp = val g emp)
    (hst : ∀ k : M, Mem k om → val f k = val g k → val f (succ hM k) = val g (succ hM k)) :
    ∀ k : M, Mem k om → val f k = val g k := by
  let χ : Fm := allF fun x => allF fun y =>
    impF (andF (app (varT 0) (varT 2) (varT x)) (app (varT 1) (varT 2) (varT y)))
      (eqF (varT x) (varT y))
  have hmain := om_induct hM χ ![f, g] (fun k => ∀ x y : M, App f k x → App g k y → x = y)
    (fun k => by
      simp [χ, show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega)])
    (fun x y hx hy => (val_eq_of_app hf (om_zero hM) hx).symm.trans
      (h0.trans (val_eq_of_app hg (om_zero hM) hy)))
    (fun k hk ih x y hx hy => by
      have he := ih _ _ (app_val_of_funcOn hf hk) (app_val_of_funcOn hg hk)
      exact (val_eq_of_app hf (om_succ_mem hM hk) hx).symm.trans
        ((hst k hk he).trans (val_eq_of_app hg (om_succ_mem hM hk) hy)))
  exact fun k hk => hmain k hk _ _ (app_val_of_funcOn hf hk) (app_val_of_funcOn hg hk)

lemma omAdd_zero_left (hM : M ⊨ ZFC) {b : M} (hb : Mem b om) : omAdd hM emp b = b := by
  obtain ⟨f, hf, hfv⟩ := omAdd_fun_param hM emp (om_zero hM)
  obtain ⟨e, he, hev⟩ := id_func_exists hM om
  have heq := om_fun_induct hM
    ((mem_funSpace_iff hM om om f).mp hf).2
    ((mem_funSpace_iff hM om om e).mp he).2
    (by rw [hfv emp (om_zero hM), omAdd_zero hM (om_zero hM), hev emp (om_zero hM)])
    (fun k hk ih => by
      rw [hfv (succ hM k) (om_succ_mem hM hk), omAdd_succ hM (om_zero hM) hk, ← hfv k hk,
        ih, hev k hk, hev (succ hM k) (om_succ_mem hM hk)]) b hb
  rwa [hfv b hb, hev b hb] at heq

lemma omAdd_succ_left (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om) :
    omAdd hM (succ hM a) b = succ hM (omAdd hM a b) := by
  have hsa := om_succ_mem hM ha
  obtain ⟨f1, hf1, h1⟩ := omAdd_fun_param hM (succ hM a) hsa
  obtain ⟨f2, hf2, h2⟩ := omAdd_fun_param hM a ha
  have hs := ((mem_funSpace_iff hM om om (succFun hM)).mp (succFun_mem hM)).2
  obtain ⟨g, hg, hgv⟩ := comp_exists hM ((mem_funSpace_iff hM om om f2).mp hf2).2 hs
  have heq := om_fun_induct hM
    ((mem_funSpace_iff hM om om f1).mp hf1).2
    ((mem_funSpace_iff hM om om g).mp hg).2
    (by rw [h1 emp (om_zero hM), omAdd_zero hM hsa, hgv emp (om_zero hM),
          h2 emp (om_zero hM), omAdd_zero hM ha, succFun_val hM ha])
    (fun k hk ih => by
      rw [h1 (succ hM k) (om_succ_mem hM hk), omAdd_succ hM hsa hk, ← h1 k hk, ih,
        hgv k hk, h2 k hk, succFun_val hM (omAdd_mem hM ha hk),
        hgv (succ hM k) (om_succ_mem hM hk), h2 (succ hM k) (om_succ_mem hM hk),
        omAdd_succ hM ha hk, succFun_val hM (om_succ_mem hM (omAdd_mem hM ha hk))]) b hb
  rw [h1 b hb, hgv b hb, h2 b hb, succFun_val hM (omAdd_mem hM ha hb)] at heq
  exact heq

lemma omAdd_def_Fm (hM : M ⊨ ZFC) :
    ∃ ψ : Fm, ∀ a b c : M, Mem a om → Mem b om →
      ((ψ 4).Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) c) ↔
        c = omAdd hM a b) := by
  let ψ : Fm := exF fun f =>
    andF (app (varT f) empT (varT 1))
      (andF (app (varT f) (varT 2) (varT 3))
        (andF (allIn omT fun k => exIn omT fun x => andF (app (varT f) (varT k) (varT x))
                (allF fun y => impF (app (varT f) (varT k) (varT y)) (eqF (varT y) (varT x))))
              (allIn omT fun k => exIn omT fun sk => andF (app (varT 0) (varT k) (varT sk))
                (allIn omT fun x => allF fun y =>
                  impF (andF (app (varT f) (varT k) (varT x)) (app (varT f) (varT sk) (varT y)))
                    (app (varT 0) (varT x) (varT y))))))
  refine ⟨ψ, fun a b c ha hb => ?_⟩
  have hs := ((mem_funSpace_iff hM om om (succFun hM)).mp (succFun_mem hM)).2
  have hψ : (ψ 4).Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) c) ↔
      ∃ f : M, App f emp a ∧ App f b c ∧ FuncOn f om om ∧
        ∀ k : M, Mem k om → ∃ sk : M, Mem sk om ∧ App (succFun hM) k sk ∧
          ∀ x : M, Mem x om → ∀ y : M, App f k x ∧ App f sk y → App (succFun hM) x y := by
    simp [ψ, allIn, exIn, FuncOn,
      show (0:ℕ) < 9 by omega, show (1:ℕ) < 9 by omega, show (2:ℕ) < 9 by omega,
      show (3:ℕ) < 9 by omega, show (4:ℕ) < 9 by omega, show (5:ℕ) < 9 by omega,
      show (6:ℕ) < 9 by omega, show (7:ℕ) < 9 by omega, show (8:ℕ) < 9 by omega,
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
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_eq]
  rw [hψ]
  obtain ⟨fa, hfa, hfa_v⟩ := omAdd_fun_param hM a ha
  have hfa_f := ((mem_funSpace_iff hM om om fa).mp hfa).2
  constructor
  · rintro ⟨f, hf0, hfb, hff, hfst⟩
    have heq := om_fun_induct hM hff hfa_f
      (by rw [val_eq_of_app hff (om_zero hM) hf0, hfa_v emp (om_zero hM), omAdd_zero hM ha])
      (fun k hk ih => by
        obtain ⟨sk, hskom, hsk, hrec⟩ := hfst k hk
        have hsk_eq : sk = succ hM k := (val_eq_of_app hs hk hsk).symm.trans (succFun_val hM hk)
        have hfk := val_mem_cod hff hk
        have hstep := hrec (val f k) hfk (val f sk)
          ⟨app_val_of_funcOn hff hk, app_val_of_funcOn hff hskom⟩
        have h1 : val f (succ hM k) = succ hM (val f k) := by
          rw [← hsk_eq, ← val_eq_of_app hs hfk hstep, succFun_val hM hfk]
        rw [h1, ih, hfa_v k hk, hfa_v (succ hM k) (om_succ_mem hM hk), omAdd_succ hM ha hk]) b hb
    rw [val_eq_of_app hff hb hfb, hfa_v b hb] at heq
    exact heq
  · rintro rfl
    refine ⟨fa, by rw [← omAdd_zero hM ha, ← hfa_v emp (om_zero hM)]; exact app_val_of_funcOn hfa_f (om_zero hM),
      by rw [← hfa_v b hb]; exact app_val_of_funcOn hfa_f hb, hfa_f, fun k hk => ?_⟩
    have hsk := om_succ_mem hM hk
    refine ⟨succ hM k, hsk, succFun_val hM hk ▸ app_val_of_funcOn hs hk, fun x _ y ⟨hx, hy⟩ => ?_⟩
    have hxe : x = omAdd hM a k := (val_eq_of_app hfa_f hk hx).symm.trans (hfa_v k hk)
    have hye : y = succ hM x := by
      rw [hxe, ← omAdd_succ hM ha hk, ← hfa_v (succ hM k) hsk]
      exact (val_eq_of_app hfa_f hsk hy).symm
    rw [hye, ← succFun_val hM (hxe ▸ omAdd_mem hM ha hk)]
    exact app_val_of_funcOn hs (hxe ▸ omAdd_mem hM ha hk)

/-- Helper for om_induct with membership in om bundled in the predicate. -/
lemma om_induct_in (hM : M ⊨ ZFC) {n : ℕ} (φ : Fm) (ps : Fin n → M) (Q : M → Prop)
    (hQ : ∀ k : M, Mem k om → ((φ (n + 1)).Realize Empty.elim (Fin.snoc ps k) ↔ Q k))
    (h0 : Q emp)
    (hs : ∀ k : M, Mem k om → Q k → Q (succ hM k)) :
    ∀ k : M, Mem k om → Q k :=
  om_induct hM (impF (memF (varT n) omT) φ) ps (fun k => Mem k om → Q k)
    (fun k => by
      simp only [realize_impF, realize_memF, realize_omT,
        realize_varT_lt (show n < n + 1 by omega), snoc_eq]
      exact imp_congr_right fun hk => hQ k hk)
    (fun _ => h0)
    (fun k hk ih _ => hs k hk (ih hk))
    |> fun h k hk => h k hk hk

lemma omAdd_comm (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om) :
    omAdd hM a b = omAdd hM b a := by
  obtain ⟨ψ, hψ⟩ := omAdd_def_Fm hM
  let ψ1 : L.BoundedFormula Empty 5 :=
    substBound (fun j : Fin 4 =>
      .var (Sum.inr (match j with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨1, _⟩ => ⟨1, by omega⟩
        | ⟨2, _⟩ => ⟨2, by omega⟩
        | ⟨3, _⟩ => ⟨3, by omega⟩))) (ψ 4)
  let ψ2 : L.BoundedFormula Empty 5 :=
    substBound (fun j : Fin 4 =>
      .var (Sum.inr (match j with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨1, by omega⟩
        | ⟨3, _⟩ => ⟨4, by omega⟩))) (ψ 4)
  let φ : Fm := allIn omT fun b => allF fun x => allF fun y =>
    impF (andF (fun m => if hm : 5 = m then hm ▸ ψ1 else (⊥ : L.BoundedFormula Empty m))
               (fun m => if hm : 5 = m then hm ▸ ψ2 else (⊥ : L.BoundedFormula Empty m)))
      (eqF (varT x) (varT y))
  exact om_induct_in hM φ ![succFun hM]
    (fun a => ∀ b : M, Mem b om → omAdd hM a b = omAdd hM b a)
    (fun a ha => by
      simp only [φ, allIn, realize_allF, realize_impF, realize_andF, realize_memF,
        realize_omT, realize_eqF,
        realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_eq]
      refine forall_congr' fun b => imp_congr_right fun hb => ?_
      have h1 : ∀ x y : M, ((if hm : 5 = 5 then hm ▸ ψ1 else (⊥ : L.BoundedFormula Empty 5))).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) x) y) ↔
          x = omAdd hM a b := by
        intro x y
        change (if hm : 5 = 5 then hm ▸ ψ1 else (⊥ : L.BoundedFormula Empty 5)).Realize Empty.elim _ ↔ _
        rw [dif_pos rfl]
        change ψ1.Realize Empty.elim _ ↔ _
        rw [realize_substBound]
        have hcomp : (fun i : Fin 4 => Term.realize (L := L) (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) x) y))
            (Term.var (Sum.inr (match i with
              | ⟨0, _⟩ => ⟨0, by omega⟩
              | ⟨1, _⟩ => ⟨1, by omega⟩
              | ⟨2, _⟩ => ⟨2, by omega⟩
              | ⟨3, _⟩ => ⟨3, by omega⟩)))) =
            Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) x := by
          funext j; fin_cases j <;> simp [Term.realize_var,
            snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
            snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
            snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
            snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
            snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
            snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
            snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
            snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
            snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
            snoc_eq]
        rw [hcomp]; exact hψ a b x ha hb
      have h2 : ∀ x y : M, ((if hm : 5 = 5 then hm ▸ ψ2 else (⊥ : L.BoundedFormula Empty 5))).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) x) y) ↔
          y = omAdd hM b a := by
        intro x y
        change (if hm : 5 = 5 then hm ▸ ψ2 else (⊥ : L.BoundedFormula Empty 5)).Realize Empty.elim _ ↔ _
        rw [dif_pos rfl]
        change ψ2.Realize Empty.elim _ ↔ _
        rw [realize_substBound]
        have hcomp : (fun i : Fin 4 => Term.realize (L := L) (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) x) y))
            (Term.var (Sum.inr (match i with
              | ⟨0, _⟩ => ⟨0, by omega⟩
              | ⟨1, _⟩ => ⟨2, by omega⟩
              | ⟨2, _⟩ => ⟨1, by omega⟩
              | ⟨3, _⟩ => ⟨4, by omega⟩)))) =
            Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] b) a) y := by
          funext j; fin_cases j <;> simp [Term.realize_var,
            snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
            snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
            snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
            snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
            snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
            snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
            snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
            snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
            snoc_eq]
        rw [hcomp]; exact hψ b a y hb ha
      constructor
      · intro h
        exact h (omAdd hM a b) (omAdd hM b a) ⟨(h1 _ _).mpr rfl, (h2 _ _).mpr rfl⟩
      · intro h x y ⟨hx, hy⟩
        rw [(h1 x y).mp hx, (h2 x y).mp hy, h])
    (fun b hb => by rw [omAdd_zero_left hM hb, omAdd_zero hM hb])
    (fun k hk ih b hb => by rw [omAdd_succ_left hM hk hb, ih b hb, omAdd_succ hM hb hk])
    a ha b hb

lemma omAdd_assoc (hM : M ⊨ ZFC) {a b c : M} (ha : Mem a om) (hb : Mem b om) (hc : Mem c om) :
    omAdd hM (omAdd hM a b) c = omAdd hM a (omAdd hM b c) := by
  obtain ⟨f1, hf1, h1⟩ := omAdd_fun_param hM (omAdd hM a b) (omAdd_mem hM ha hb)
  obtain ⟨fb, hfb, hb_v⟩ := omAdd_fun_param hM b hb
  obtain ⟨fa, hfa, ha_v⟩ := omAdd_fun_param hM a ha
  obtain ⟨f2, hf2, h2⟩ := comp_exists hM ((mem_funSpace_iff hM om om fb).mp hfb).2
    ((mem_funSpace_iff hM om om fa).mp hfa).2
  have heq := om_fun_induct hM
    ((mem_funSpace_iff hM om om f1).mp hf1).2
    ((mem_funSpace_iff hM om om f2).mp hf2).2
    (by rw [h1 emp (om_zero hM), omAdd_zero hM (omAdd_mem hM ha hb),
          h2 emp (om_zero hM), hb_v emp (om_zero hM), omAdd_zero hM hb, ha_v b hb])
    (fun k hk ih => by
      rw [h1 (succ hM k) (om_succ_mem hM hk), omAdd_succ hM (omAdd_mem hM ha hb) hk,
        ← h1 k hk, ih, h2 k hk, hb_v k hk, ha_v (omAdd hM b k) (omAdd_mem hM hb hk),
        h2 (succ hM k) (om_succ_mem hM hk), hb_v (succ hM k) (om_succ_mem hM hk),
        omAdd_succ hM hb hk, ha_v (succ hM (omAdd hM b k)) (om_succ_mem hM (omAdd_mem hM hb hk)),
        omAdd_succ hM ha (omAdd_mem hM hb hk)]) c hc
  rw [h1 c hc, h2 c hc, hb_v c hc, ha_v (omAdd hM b c) (omAdd_mem hM hb hc)] at heq
  exact heq

lemma omAdd_le_left (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om) :
    Sub a (omAdd hM a b) := by
  obtain ⟨f, hf, hfv⟩ := omAdd_fun_param hM a ha
  have hff := ((mem_funSpace_iff hM om om f).mp hf).2
  let ψ : Fm := exIn omT fun y => andF (app (varT 0) (varT 2) (varT y)) (subsetF (varT 1) (varT y))
  have hmain := om_induct_in hM ψ ![f, a] (fun b => Sub a (val f b))
    (fun b hb => by
      simp [ψ, exIn, subsetF, Sub,
        show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_eq]
      exact ⟨fun ⟨y, _, hy, hsub⟩ => by rwa [val_eq_of_app hff hb hy],
        fun hsub => ⟨val f b, val_mem_cod hff hb, app_val_of_funcOn hff hb, hsub⟩⟩)
    (by rw [hfv emp (om_zero hM), omAdd_zero hM ha]; exact sub_refl a)
    (fun k hk ih => by
      rw [hfv (succ hM k) (om_succ_mem hM hk), omAdd_succ hM ha hk, ← hfv k hk]
      exact sub_trans ih fun z hz => (mem_succ_iff hM _ z).mpr (Or.inl hz))
    b hb
  rwa [hfv b hb] at hmain

lemma omAdd_mono_right (hM : M ⊨ ZFC) {a b c : M} (ha : Mem a om) (hb : Mem b om) (hc : Mem c om)
    (hbc : Mem b c) : Mem (omAdd hM a b) (omAdd hM a c) := by
  obtain ⟨f, hf, hfv⟩ := omAdd_fun_param hM a ha
  have hff := ((mem_funSpace_iff hM om om f).mp hf).2
  let ψ : Fm := allF fun x => allF fun y =>
    impF (andF (memF (varT 1) (varT 2)) (andF (app (varT 0) (varT 1) (varT x)) (app (varT 0) (varT 2) (varT y))))
      (memF (varT x) (varT y))
  have hmain := om_induct_in hM ψ ![f, b] (fun k => Mem b k → Mem (val f b) (val f k))
    (fun k hk => by
      simp [ψ,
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
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega)]
      exact ⟨fun h hbk => h (val f b) (val f k) hbk (app_val_of_funcOn hff hb) (app_val_of_funcOn hff hk),
        fun h x y hbk hbx hky => by
          rw [← val_eq_of_app hff hb hbx, ← val_eq_of_app hff hk hky]; exact h hbk⟩)
    (fun h => (ax_emptyset hM b h).elim)
    (fun k hk ih hbk => by
      rw [hfv (succ hM k) (om_succ_mem hM hk), omAdd_succ hM ha hk, ← hfv k hk]
      rcases (mem_succ_iff hM k b).mp hbk with h | rfl
      · exact (mem_succ_iff hM _ _).mpr (Or.inl (ih h))
      · exact (mem_succ_iff hM _ _).mpr (Or.inr rfl))
    c hc hbc
  simpa [hfv b hb, hfv c hc] using hmain

lemma omAdd_left_cancel (hM : M ⊨ ZFC) {a b c : M} (ha : Mem a om) (hb : Mem b om) (hc : Mem c om)
    (h : omAdd hM a b = omAdd hM a c) : b = c := by
  rcases ord_trichotomy (om_isOrd hM) hb hc with rfl | hbc | hcb
  · rfl
  · exact (not_mem_self hM _ (h ▸ omAdd_mono_right hM ha hb hc hbc)).elim
  · exact (not_mem_self hM _ (h.symm ▸ omAdd_mono_right hM ha hc hb hcb)).elim

lemma omAdd_exists_of_le (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om)
    (hab : a = b ∨ Mem a b) : ∃ c : M, Mem c om ∧ omAdd hM a c = b := by
  obtain ⟨f, hf, hfv⟩ := omAdd_fun_param hM a ha
  have hff := ((mem_funSpace_iff hM om om f).mp hf).2
  let ψ : Fm := impF (orF (eqF (varT 1) (varT 2)) (memF (varT 1) (varT 2)))
    (exIn omT fun c => app (varT 0) (varT c) (varT 2))
  exact om_induct_in hM ψ ![f, a] (fun b => (a = b ∨ Mem a b) → ∃ c : M, Mem c om ∧ omAdd hM a c = b)
    (fun b _ => by
      simp [ψ, exIn,
        show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega)]
      exact imp_congr_right fun _ => exists_congr fun c => and_congr_right fun hc => by
        rw [← hfv c hc]
        exact ⟨fun h => val_eq_of_app hff hc h, fun h => h ▸ app_val_of_funcOn hff hc⟩)
    (fun h => h.elim (fun he => ⟨emp, om_zero hM, by rw [omAdd_zero hM ha, he]⟩)
      (fun hm => (ax_emptyset hM a hm).elim))
    (fun k hk ih hle => by
      rcases hle with he | hm
      · exact ⟨emp, om_zero hM, by rw [omAdd_zero hM ha, he]⟩
      · rcases (mem_succ_iff hM k a).mp hm with h1 | rfl
        · obtain ⟨c, hc, hce⟩ := ih (Or.inr h1)
          exact ⟨succ hM c, om_succ_mem hM hc, by rw [omAdd_succ hM ha hc, hce]⟩
        · obtain ⟨c, hc, hce⟩ := ih (Or.inl rfl)
          exact ⟨succ hM c, om_succ_mem hM hc, by rw [omAdd_succ hM ha hc, hce]⟩)
    b hb hab

noncomputable def omSub (hM : M ⊨ ZFC) (a b : M) : M :=
  letI := Classical.propDecidable
  if h : Mem a om ∧ Mem b om ∧ (b = a ∨ Mem b a) then
    (omAdd_exists_of_le hM h.2.1 h.1 h.2.2).choose
  else emp

lemma omSub_mem (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om)
    (hba : b = a ∨ Mem b a) : Mem (omSub hM a b) om := by
  letI := Classical.propDecidable
  have h : Mem a om ∧ Mem b om ∧ (b = a ∨ Mem b a) := ⟨ha, hb, hba⟩
  unfold omSub; rw [dif_pos h]
  exact (omAdd_exists_of_le hM hb ha hba).choose_spec.1

lemma omAdd_sub_cancel (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om)
    (hba : b = a ∨ Mem b a) : omAdd hM b (omSub hM a b) = a := by
  letI := Classical.propDecidable
  have h : Mem a om ∧ Mem b om ∧ (b = a ∨ Mem b a) := ⟨ha, hb, hba⟩
  unfold omSub; rw [dif_pos h]
  exact (omAdd_exists_of_le hM hb ha hba).choose_spec.2

lemma omSub_add_left (hM : M ⊨ ZFC) {a b : M} (ha : Mem a om) (hb : Mem b om) :
    omSub hM (omAdd hM a b) a = b := by
  have hle : a = omAdd hM a b ∨ Mem a (omAdd hM a b) :=
    (ord_sub_iff hM (ord_mem_isOrd hM (om_isOrd hM) ha)
      (ord_mem_isOrd hM (om_isOrd hM) (omAdd_mem hM ha hb))).mp (omAdd_le_left hM ha hb)
  exact omAdd_left_cancel hM ha (omSub_mem hM (omAdd_mem hM ha hb) ha hle) hb
    (omAdd_sub_cancel hM (omAdd_mem hM ha hb) ha hle)

/-! ### Countability basics -/

def Countable_M (A : M) : Prop := Injects A om

lemma countable_om (hM : M ⊨ ZFC) : Countable_M (om : M) := injects_refl hM om
lemma countable_emp (hM : M ⊨ ZFC) : Countable_M (emp : M) := injects_of_sub hM (emp_sub hM om)
lemma countable_of_sub (hM : M ⊨ ZFC) {A B : M} (hAB : Sub A B) (hB : Countable_M B) :
    Countable_M A := inj_trans (injects_of_sub hM hAB).choose_spec hB.choose_spec hM
lemma countable_of_inj (hM : M ⊨ ZFC) {A B : M} (hAB : Injects A B) (hB : Countable_M B) :
    Countable_M A := inj_trans hAB.choose_spec hB.choose_spec hM

lemma countable_sing (hM : M ⊨ ZFC) (a : M) : Countable_M (sing hM a) := by
  obtain ⟨f, hf, hfv⟩ := mk_fun_of_graph hM (sing hM a) om (eqF (varT 1) empT) Fin.elim0
    (fun _ y => y = emp) (fun x y => by
      simp only [realize_eqF, realize_empT, realize_varT_lt (show (1:ℕ) < 2 by omega)]
      change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) Fin.elim0 x) y (Fin.last 1) = emp ↔ y = emp
      rw [Fin.snoc_last])
    (fun _ _ => ⟨emp, rfl, fun _ h => h⟩)
    (fun _ _ _ hy => hy ▸ om_zero hM)
  have hff := ((mem_funSpace_iff hM _ _ f).mp hf).2
  exact ⟨f, hff, fun i hi j hj _ _ _ _ => by
    rw [mem_sing_iff] at hi hj; exact hi.trans hj.symm⟩

/-! ### Universal Godel pairing for any ordinal kappa closed under finite/smaller squares -/

/-- Strict Godel well-order on prod kappa kappa:
    (a,b) < (c,d) iff max(a,b) < max(c,d) or (max(a,b) = max(c,d) and (a < c or (a = c and b < d))). -/
lemma goedel_order_exists (hM : M ⊨ ZFC) (κ : M) (hκ : IsOrd κ) :
    ∃ R : M, Sub R (prod hM (prod hM κ κ) (prod hM κ κ)) ∧
      (∀ x y : M, Mem x (prod hM κ κ) → Mem y (prod hM κ κ) →
        x = y ∨ Mem (pair x y) R ∨ Mem (pair y x) R) ∧
      (∀ S : M, Sub S (prod hM κ κ) → S ≠ emp →
        ∃ m : M, Mem m S ∧ ∀ w : M, Mem w S → ¬ Mem (pair w m) R) ∧
      (∀ a b c d : M, Mem a κ → Mem b κ → Mem c κ → Mem d κ →
        (Mem (pair (pair a b) (pair c d)) R ↔
          Mem (binUnion hM a b) (binUnion hM c d) ∨
          (binUnion hM a b = binUnion hM c d ∧ (Mem a c ∨ (a = c ∧ Mem b d))))) := by
  let isMax (a b m : ℕ) : Fm :=
    allF fun z => iffF (memF (varT z) (varT m)) (orF (memF (varT z) (varT a)) (memF (varT z) (varT b)))
  let φ : Fm :=
    exIn (varT 0) fun a => exIn (varT 0) fun b =>
    exIn (varT 0) fun c => exIn (varT 0) fun d =>
      andF (andF (eqF (varT 1) (pairT (varT a) (varT b))) (eqF (varT 2) (pairT (varT c) (varT d))))
        (exIn (varT 0) fun m₁ => exIn (varT 0) fun m₂ =>
          andF (andF (isMax a b m₁) (isMax c d m₂))
            (orF (memF (varT m₁) (varT m₂))
              (andF (eqF (varT m₁) (varT m₂))
                (orF (memF (varT a) (varT c)) (andF (eqF (varT a) (varT c)) (memF (varT b) (varT d)))))))
  obtain ⟨R, hR⟩ := sep_prod_exists hM (prod hM κ κ) (prod hM κ κ) φ ![κ]
    (fun x y => ∃ a, Mem a κ ∧ ∃ b, Mem b κ ∧ ∃ c, Mem c κ ∧ ∃ d, Mem d κ ∧
      x = pair a b ∧ y = pair c d ∧
      (Mem (binUnion hM a b) (binUnion hM c d) ∨
        (binUnion hM a b = binUnion hM c d ∧ (Mem a c ∨ (a = c ∧ Mem b d)))))
    (fun x y => by
      simp [φ, isMax, exIn,
        show (0:ℕ) < 10 by omega, show (1:ℕ) < 10 by omega, show (2:ℕ) < 10 by omega,
        show (3:ℕ) < 10 by omega, show (4:ℕ) < 10 by omega, show (5:ℕ) < 10 by omega,
        show (6:ℕ) < 10 by omega, show (7:ℕ) < 10 by omega, show (8:ℕ) < 10 by omega,
        show (9:ℕ) < 10 by omega,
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
        snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
        snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_eq]
      constructor
      · rintro ⟨a, ha, b, hb, c, hc, d, hd, ⟨hx, hy⟩, m₁, _, m₂, _, ⟨hm₁, hm₂⟩, hord⟩
        have hm1e : m₁ = binUnion hM a b := ax_ext hM _ _ fun z => (hm₁ z).trans (mem_binUnion_iff hM a b z).symm
        have hm2e : m₂ = binUnion hM c d := ax_ext hM _ _ fun z => (hm₂ z).trans (mem_binUnion_iff hM c d z).symm
        rw [hm1e, hm2e] at hord
        exact ⟨a, ha, b, hb, c, hc, d, hd, hx, hy, hord⟩
      · rintro ⟨a, ha, b, hb, c, hc, d, hd, hx, hy, hord⟩
        have hm1k : Mem (binUnion hM a b) κ := by
          rcases ord_max hM (ord_mem_isOrd hM hκ ha) (ord_mem_isOrd hM hκ hb) with ⟨_, he⟩ | ⟨_, he⟩
          · exact he.symm ▸ hb
          · exact he.symm ▸ ha
        have hm2k : Mem (binUnion hM c d) κ := by
          rcases ord_max hM (ord_mem_isOrd hM hκ hc) (ord_mem_isOrd hM hκ hd) with ⟨_, he⟩ | ⟨_, he⟩
          · exact he.symm ▸ hd
          · exact he.symm ▸ hc
        exact ⟨a, ha, b, hb, c, hc, d, hd, ⟨hx, hy⟩,
          binUnion hM a b, hm1k, binUnion hM c d, hm2k,
          ⟨fun z => mem_binUnion_iff hM a b z, fun z => mem_binUnion_iff hM c d z⟩, hord⟩)
  have hiff : ∀ a b c d : M, Mem a κ → Mem b κ → Mem c κ → Mem d κ →
      (Mem (pair (pair a b) (pair c d)) R ↔
        Mem (binUnion hM a b) (binUnion hM c d) ∨
        (binUnion hM a b = binUnion hM c d ∧ (Mem a c ∨ (a = c ∧ Mem b d)))) := by
    intro a b c d ha hb hc hd
    rw [hR]; constructor
    · rintro ⟨_, _, _, _, he, a', _, b', _, c', _, d', _, hx', hy', hord⟩
      obtain ⟨h1, h2⟩ := (ax_pair_inj hM _ _ _ _).mp he
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp (h1.trans hx')
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM c d c' d').mp (h2.trans hy')
      exact hord
    · intro hord
      exact ⟨pair a b, pair c d, (pair_mem_prod_iff hM κ κ a b).mpr ⟨ha, hb⟩,
        (pair_mem_prod_iff hM κ κ c d).mpr ⟨hc, hd⟩, rfl, a, ha, b, hb, c, hc, d, hd, rfl, rfl, hord⟩
  refine ⟨R, fun z hz => by
    obtain ⟨x, y, hx, hy, rfl, _⟩ := (hR z).mp hz
    exact (pair_mem_prod_iff hM _ _ x y).mpr ⟨hx, hy⟩, ?_, ?_, hiff⟩
  · intro x y hx hy
    obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM κ κ x).mp hx
    obtain ⟨c, d, hc, hd, rfl⟩ := (mem_prod_iff hM κ κ y).mp hy
    have hm1 : Mem (binUnion hM a b) κ := by
      rcases ord_max hM (ord_mem_isOrd hM hκ ha) (ord_mem_isOrd hM hκ hb) with ⟨_, he⟩ | ⟨_, he⟩ <;>
      [exact he.symm ▸ hb; exact he.symm ▸ ha]
    have hm2 : Mem (binUnion hM c d) κ := by
      rcases ord_max hM (ord_mem_isOrd hM hκ hc) (ord_mem_isOrd hM hκ hd) with ⟨_, he⟩ | ⟨_, he⟩ <;>
      [exact he.symm ▸ hd; exact he.symm ▸ hc]
    rcases ord_trichotomy hκ hm1 hm2 with hm_eq | hm_lt | hm_gt
    · rcases ord_trichotomy hκ ha hc with rfl | hac | hca
      · rcases ord_trichotomy hκ hb hd with rfl | hbd | hdb
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ((hiff a b a d ha hb ha hd).mpr (Or.inr ⟨hm_eq, Or.inr ⟨rfl, hbd⟩⟩)))
        · exact Or.inr (Or.inr ((hiff a d a b ha hd ha hb).mpr (Or.inr ⟨hm_eq.symm, Or.inr ⟨rfl, hdb⟩⟩)))
      · exact Or.inr (Or.inl ((hiff a b c d ha hb hc hd).mpr (Or.inr ⟨hm_eq, Or.inl hac⟩)))
      · exact Or.inr (Or.inr ((hiff c d a b hc hd ha hb).mpr (Or.inr ⟨hm_eq.symm, Or.inl hca⟩)))
    · exact Or.inr (Or.inl ((hiff a b c d ha hb hc hd).mpr (Or.inl hm_lt)))
    · exact Or.inr (Or.inr ((hiff c d a b hc hd ha hb).mpr (Or.inl hm_gt)))
  · intro S hS hSne
    -- Minimum in 3 steps: min m = max(a,b), then min a, then min b!
    let isMax (a b m : ℕ) : Fm :=
      allF fun z => iffF (memF (varT z) (varT m)) (orF (memF (varT z) (varT a)) (memF (varT z) (varT b)))
    obtain ⟨Ms, hMs⟩ := sep_Fm hM
      (exIn (varT 0) fun a => exIn (varT 0) fun b =>
        andF (memF (pairT (varT a) (varT b)) (varT 1)) (isMax a b 2))
      ![κ, S] κ
      (fun m => ∃ a b : M, Mem a κ ∧ Mem b κ ∧ Mem (pair a b) S ∧ m = binUnion hM a b)
      (fun m => by
        simp [isMax, exIn,
          show (0:ℕ) < 6 by omega, show (1:ℕ) < 6 by omega, show (2:ℕ) < 6 by omega,
          show (3:ℕ) < 6 by omega, show (4:ℕ) < 6 by omega, show (5:ℕ) < 6 by omega,
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_eq]
        exact exists_congr fun a => and_congr_right fun ha =>
          exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ =>
          ⟨fun h => ax_ext hM m (binUnion hM a b) fun z => (h z).trans (mem_binUnion_iff hM a b z).symm,
           fun he z => by rw [he]; exact mem_binUnion_iff hM a b z⟩)
    have hMs_ne : Ms ≠ emp := by
      have hex : ∃ p : M, Mem p S := by by_contra h; push Not at h; exact hSne ((eq_emp_iff hM S).mpr h)
      obtain ⟨p, hp⟩ := hex
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM κ κ p).mp (hS p hp)
      have hmκ : Mem (binUnion hM a b) κ := by
        rcases ord_max hM (ord_mem_isOrd hM hκ ha) (ord_mem_isOrd hM hκ hb) with ⟨_, he⟩ | ⟨_, he⟩ <;>
        [exact he.symm ▸ hb; exact he.symm ▸ ha]
      exact fun h => ax_emptyset hM _ (h ▸ (hMs _).mpr ⟨hmκ, a, b, ha, hb, hp, rfl⟩)
    obtain ⟨m₀, hm₀, hm₀_min⟩ := ord_min hM hκ (fun z hz => ((hMs z).mp hz).1) hMs_ne
    obtain ⟨As, hAs⟩ := sep_Fm hM
      (exIn (varT 0) fun b => andF (memF (pairT (varT 3) (varT b)) (varT 1)) (isMax 3 b 2))
      ![κ, S, m₀] κ
      (fun a => ∃ b : M, Mem b κ ∧ Mem (pair a b) S ∧ m₀ = binUnion hM a b)
      (fun a => by
        simp [isMax, exIn,
          show (0:ℕ) < 6 by omega, show (1:ℕ) < 6 by omega, show (2:ℕ) < 6 by omega,
          show (3:ℕ) < 6 by omega, show (4:ℕ) < 6 by omega, show (5:ℕ) < 6 by omega,
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_eq]
        exact exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
          ⟨fun h => ax_ext hM m₀ (binUnion hM a b) fun z => (h z).trans (mem_binUnion_iff hM a b z).symm,
           fun he z => by rw [he]; exact mem_binUnion_iff hM a b z⟩)
    have hAs_ne : As ≠ emp := by
      obtain ⟨_, a, b, ha, hb, hp, hm⟩ := (hMs m₀).mp hm₀
      exact fun h => ax_emptyset hM a (h ▸ (hAs a).mpr ⟨ha, b, hb, hp, hm⟩)
    obtain ⟨a₀, ha₀, ha₀_min⟩ := ord_min hM hκ (fun z hz => ((hAs z).mp hz).1) hAs_ne
    obtain ⟨Bs, hBs⟩ := sep_Fm hM
      (andF (memF (pairT (varT 1) (varT 3)) (varT 0)) (isMax 1 3 2))
      ![S, a₀, m₀] κ
      (fun b => Mem (pair a₀ b) S ∧ m₀ = binUnion hM a₀ b)
      (fun b => by
        simp only [isMax, realize_andF, realize_memF, realize_pairT, realize_allF,
          realize_iffF, realize_orF,
          realize_varT_lt (show (0:ℕ) < 4 by omega),
          realize_varT_lt (show (1:ℕ) < 4 by omega),
          realize_varT_lt (show (3:ℕ) < 4 by omega),
          realize_varT_lt (show (1:ℕ) < 5 by omega),
          realize_varT_lt (show (2:ℕ) < 5 by omega),
          realize_varT_lt (show (3:ℕ) < 5 by omega),
          realize_varT_lt (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        exact and_congr_right fun _ =>
          ⟨fun h => ax_ext hM m₀ (binUnion hM a₀ b) fun z => (h z).trans (mem_binUnion_iff hM a₀ b z).symm,
           fun he z => by rw [he]; exact mem_binUnion_iff hM a₀ b z⟩)
    have hBs_ne : Bs ≠ emp := by
      obtain ⟨_, b, hb, hp, hm⟩ := (hAs a₀).mp ha₀
      exact fun h => ax_emptyset hM b (h ▸ (hBs b).mpr ⟨hb, hp, hm⟩)
    obtain ⟨b₀, hb₀, hb₀_min⟩ := ord_min hM hκ (fun z hz => ((hBs z).mp hz).1) hBs_ne
    obtain ⟨hb₀κ, hp₀, hm₀_eq⟩ := (hBs b₀).mp hb₀
    have ha₀κ := ((hAs a₀).mp ha₀).1
    refine ⟨pair a₀ b₀, hp₀, fun w hw hlt => ?_⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM κ κ w).mp (hS w hw)
    have hmκ : Mem (binUnion hM a b) κ := by
      rcases ord_max hM (ord_mem_isOrd hM hκ ha) (ord_mem_isOrd hM hκ hb) with ⟨_, he⟩ | ⟨_, he⟩ <;>
      [exact he.symm ▸ hb; exact he.symm ▸ ha]
    rcases (hiff a b a₀ b₀ ha hb ha₀κ hb₀κ).mp hlt with hmlt | ⟨hmeq, halt | ⟨haeq, hblt⟩⟩
    · exact hm₀_min _ ((hMs _).mpr ⟨hmκ, a, b, ha, hb, hw, rfl⟩) (hm₀_eq ▸ hmlt)
    · exact ha₀_min a ((hAs a).mpr ⟨ha, b, hb, hw, hm₀_eq.trans hmeq.symm⟩) halt
    · exact hb₀_min b ((hBs b).mpr ⟨hb, haeq ▸ hw, hm₀_eq.trans (hmeq.symm.trans (haeq ▸ rfl))⟩) hblt

/-- Universal squaring theorem: if kappa is a limit ordinal, omegaK = hartogs(kappa x kappa),
    and for every m in kappa, kappa does not inject into prod m m,
    then prod kappa kappa injects into kappa. -/
theorem ord_prod_self_inj (hM : M ⊨ ZFC) (κ ωK : M)
    (hκ : IsOrd κ) (hωK : IsHartogs (prod hM κ κ) ωK)
    (hlim : ∀ m : M, Mem m κ → Mem (succ hM m) κ)
    (hnb : ∀ m : M, Mem m κ → ¬ Injects κ (prod hM m m)) :
    Injects (prod hM κ κ) κ := by
  obtain ⟨R, hR_sub, hR_trich, hR_wf, hR_iff⟩ := goedel_order_exists hM κ hκ
  obtain ⟨α, e, hαω, hα_ord, he_bij, he_iso⟩ :=
    mostowski_collapse hM (prod hM κ κ) R ωK hωK hR_sub hR_trich hR_wf
  have hsub : Sub α κ := by
    by_contra hns
    rcases ord_trichotomy_all hM hκ hα_ord with rfl | hκα | hακ
    · exact hns (sub_refl κ)
    · obtain ⟨a, b, ha, hb, heκ⟩ := (mem_prod_iff hM κ κ (val e κ)).mp (val_mem_cod he_bij.1.1 hκα)
      let m0 := binUnion hM a b
      have hm0κ : Mem m0 κ := by
        rcases ord_max hM (ord_mem_isOrd hM hκ ha) (ord_mem_isOrd hM hκ hb) with ⟨_, he⟩ | ⟨_, he⟩
        · exact show Mem (binUnion hM a b) κ from he.symm ▸ hb
        · exact show Mem (binUnion hM a b) κ from he.symm ▸ ha
      let m := succ hM m0
      have hmκ : Mem m κ := hlim m0 hm0κ
      have he_into : FuncOn (binInter hM e (prod hM κ (prod hM m m))) κ (prod hM m m) := by
        intro i hi
        have hiα := ord_trans hα_ord hκα i hi
        have hRi := (he_iso i κ hiα hκα).mp hi
        obtain ⟨c, d, hc, hd, hei⟩ := (mem_prod_iff hM κ κ (val e i)).mp (val_mem_cod he_bij.1.1 hiα)
        rw [hei, heκ] at hRi
        have hle := (hR_iff c d a b hc hd ha hb).mp hRi
        have hmcd : Sub (binUnion hM c d) m0 := by
          rcases hle with hlt | ⟨heq, _⟩
          · exact ord_trans (ord_mem_isOrd hM hκ hm0κ) hlt
          · exact heq ▸ sub_refl m0
        have hcm : Mem c m := (mem_succ_iff hM m0 c).mpr <|
          (ord_sub_iff hM (ord_mem_isOrd hM hκ hc) (ord_mem_isOrd hM hκ hm0κ)).mp
            (sub_trans (fun z hz => (mem_binUnion_iff hM c d z).mpr (Or.inl hz)) hmcd) |>.symm
        have hdm : Mem d m := (mem_succ_iff hM m0 d).mpr <|
          (ord_sub_iff hM (ord_mem_isOrd hM hκ hd) (ord_mem_isOrd hM hκ hm0κ)).mp
            (sub_trans (fun z hz => (mem_binUnion_iff hM c d z).mpr (Or.inr hz)) hmcd) |>.symm
        have hpair : Mem (pair c d) (prod hM m m) := (pair_mem_prod_iff hM m m c d).mpr ⟨hcm, hdm⟩
        refine ⟨pair c d, hpair, (mem_binInter_iff hM e (prod hM κ (prod hM m m)) _).mpr
          ⟨hei ▸ app_val_of_funcOn he_bij.1.1 hiα, (pair_mem_prod_iff hM κ (prod hM m m) i _).mpr ⟨hi, hpair⟩⟩,
          fun y hy => he_bij.1.1 i hiα |>.choose_spec.2.2 y ((mem_binInter_iff hM _ _ _).mp hy).1 |>.trans
            ((he_bij.1.1 i hiα).choose_spec.2.2 (pair c d) (hei ▸ app_val_of_funcOn he_bij.1.1 hiα)).symm⟩
      have hinj_m : Injects κ (prod hM m m) :=
        ⟨binInter hM e (prod hM κ (prod hM m m)), he_into, fun i hi j hj x _ hix hjx =>
          he_bij.1.2 i (ord_trans hα_ord hκα i hi) j (ord_trans hα_ord hκα j hj) x
            (((mem_prod_iff hM _ _ x).mp ((pair_mem_prod_iff hM _ _ _ _).mp
                ((mem_binInter_iff hM _ _ _).mp hix).2).2 |> fun ⟨c, d, hc, hd, he⟩ =>
                  he ▸ (pair_mem_prod_iff hM κ κ c d).mpr ⟨ord_trans hκ hmκ c hc, ord_trans hκ hmκ d hd⟩))
            ((mem_binInter_iff hM _ _ _).mp hix).1 ((mem_binInter_iff hM _ _ _).mp hjx).1⟩
      exact hnb m hmκ hinj_m
    · exact hns (ord_trans hκ hακ)
  obtain ⟨g, _, hg_bij, _, _⟩ := inv_func_on_exists hM he_bij
  exact inj_trans hg_bij.1 (injects_of_sub hM hsub).choose_spec hM

theorem ord_prod_self_inj_of_beta (hM : M ⊨ ZFC) (κ β ωK : M)
    (hκ : IsOrd κ) (hωK : IsHartogs (prod hM κ κ) ωK)
    (hlim : ∀ m : M, Mem m κ → Mem (succ hM m) κ)
    (hnb : ¬ Injects κ β)
    (hsq : ∀ m : M, Mem m κ → Injects (prod hM m m) β) :
    Injects (prod hM κ κ) κ :=
  ord_prod_self_inj hM κ ωK hκ hωK hlim fun m hm h =>
    hnb (inj_trans h.choose_spec (hsq m hm).choose_spec hM)

/-- Finite pigeonhole principle inside M: succ n does not inject into n. -/
theorem pigeonhole_om (hM : M ⊨ ZFC) {n : M} (hn : Mem n om) : ¬ Injects (succ hM n) n := by
  let isSucc (k sk : ℕ) : Fm :=
    allF fun z => iffF (memF (varT z) (varT sk)) (orF (memF (varT z) (varT k)) (eqF (varT z) (varT k)))
  let injFm : Fm :=
    exF fun sn => andF (isSucc 0 sn)
      (exF fun f => andF (functionOn (varT f) (varT sn) (varT 0))
        (allIn (varT sn) fun i => allIn (varT sn) fun j => allIn (varT 0) fun x =>
          impF (andF (app (varT f) (varT i) (varT x)) (app (varT f) (varT j) (varT x)))
            (eqF (varT i) (varT j))))
  exact om_induct_in hM (notF injFm) Fin.elim0 (fun n => ¬ Injects (succ hM n) n)
    (fun n _ => by
      simp only [injFm, isSucc, functionOn, allIn, exIn, Injects, FuncOn, InjOn_M,
        Nat.zero_add, Nat.add_assoc, Nat.reduceAdd,
        realize_notF, realize_exF, realize_allF, realize_andF, realize_iffF,
        realize_orF, realize_impF, realize_memF, realize_eqF, realize_app,
        realize_varT_lt (show (0:ℕ) < 2 by omega),
        realize_varT_lt (show (1:ℕ) < 2 by omega),
        realize_varT_lt (show (0:ℕ) < 3 by omega),
        realize_varT_lt (show (1:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        realize_varT_lt (show (0:ℕ) < 4 by omega),
        realize_varT_lt (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (0:ℕ) < 5 by omega),
        realize_varT_lt (show (1:ℕ) < 5 by omega),
        realize_varT_lt (show (2:ℕ) < 5 by omega),
        realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (0:ℕ) < 6 by omega),
        realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 6 by omega),
        realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (0:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega),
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
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq]
      exact ⟨fun h ⟨f, hf, hinj⟩ => h ⟨succ hM n, fun z => mem_succ_iff hM n z, f, hf,
          fun i hi j hj x hx ⟨h1, h2⟩ => hinj i hi j hj x hx h1 h2⟩,
        fun h ⟨sn, hsn, f, hf, hinj⟩ => by
          have hsne : sn = succ hM n := ax_ext hM sn _ fun z => (hsn z).trans (mem_succ_iff hM n z).symm
          subst hsne
          exact h ⟨f, hf, fun i hi j hj x hx h1 h2 => hinj i hi j hj x hx ⟨h1, h2⟩⟩⟩)
    (fun ⟨f, hf, _⟩ => by
      obtain ⟨x, hx, _⟩ := hf emp ((mem_succ_iff hM emp emp).mpr (Or.inr rfl))
      exact ax_emptyset hM x hx)
    (fun n hn ih ⟨f, hf, hinj⟩ => by
      have hsn_mem : Mem (succ hM n) (succ hM (succ hM n)) := (mem_succ_iff hM _ _).mpr (Or.inr rfl)
      let x := val f (succ hM n)
      have hx : Mem x (succ hM n) := val_mem_cod hf hsn_mem
      have hne_last : ∀ i : M, Mem i (succ hM n) → val f i ≠ x := fun i hi he =>
        not_mem_self hM (succ hM n) ((hinj i ((mem_succ_iff hM _ _).mpr (Or.inl hi))
          (succ hM n) hsn_mem x hx (he ▸ app_val_of_funcOn hf ((mem_succ_iff hM _ _).mpr (Or.inl hi)))
          (app_val_of_funcOn hf hsn_mem)) ▸ hi)
      let φ : Fm := exF fun y => andF (app (varT 0) (varT 3) (varT y))
        (orF (andF (eqF (varT y) (varT 1)) (eqF (varT 4) (varT 2)))
             (andF (notF (eqF (varT y) (varT 1))) (eqF (varT 4) (varT y))))
      obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (succ hM n) n φ ![f, n, x]
        (fun i z => ∃ y : M, App f i y ∧ ((y = n ∧ z = x) ∨ (y ≠ n ∧ z = y)))
        (fun i z => by
          simp [φ,
            show (0:ℕ) < 6 by omega, show (1:ℕ) < 6 by omega, show (2:ℕ) < 6 by omega,
            show (3:ℕ) < 6 by omega, show (4:ℕ) < 6 by omega, show (5:ℕ) < 6 by omega,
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
            snoc_eq])
        (fun i hi => by
          have hi' := (mem_succ_iff hM (succ hM n) i).mpr (Or.inl hi)
          by_cases hyn : val f i = n
          · refine ⟨x, ⟨val f i, app_val_of_funcOn hf hi', Or.inl ⟨hyn, rfl⟩⟩, ?_⟩
            rintro z ⟨y, hy, ⟨_, rfl⟩ | ⟨hne, rfl⟩⟩
            · rfl
            · exact (hne ((val_eq_of_app hf hi' hy).symm.trans hyn)).elim
          · refine ⟨val f i, ⟨val f i, app_val_of_funcOn hf hi', Or.inr ⟨hyn, rfl⟩⟩, ?_⟩
            rintro z ⟨y, hy, ⟨he, _⟩ | ⟨_, rfl⟩⟩
            · exact (hyn ((val_eq_of_app hf hi' hy).trans he)).elim
            · exact (val_eq_of_app hf hi' hy).symm)
        (fun i z hi ⟨y, hy, hcase⟩ => by
          have hi' := (mem_succ_iff hM (succ hM n) i).mpr (Or.inl hi)
          have hy_eq := val_eq_of_app hf hi' hy
          rcases hcase with ⟨hyn, rfl⟩ | ⟨hne, rfl⟩
          · have hx_ne : x ≠ n := fun h => hne_last i hi (by rw [hy_eq, hyn, h])
            exact ((mem_succ_iff hM n x).mp hx).resolve_right hx_ne
          · exact ((mem_succ_iff hM n _).mp (hy_eq ▸ val_mem_cod hf hi')).resolve_right hne)
      have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
      apply ih
      refine ⟨g, hgf, fun i hi j hj z hz hiz hjz => ?_⟩
      obtain ⟨yi, hyi, hci⟩ := hgv i hi
      obtain ⟨yj, hyj, hcj⟩ := hgv j hj
      have hi' := (mem_succ_iff hM (succ hM n) i).mpr (Or.inl hi)
      have hj' := (mem_succ_iff hM (succ hM n) j).mpr (Or.inl hj)
      have hgi := (val_eq_of_app hgf hi hiz).symm
      have hgj := (val_eq_of_app hgf hj hjz).symm
      have hyie := (val_eq_of_app hf hi' hyi).symm
      have hyje := (val_eq_of_app hf hj' hyj).symm
      rcases hci with ⟨hyin, h1⟩ | ⟨hni, h1⟩ <;> rcases hcj with ⟨hyjn, h2⟩ | ⟨hnj, h2⟩
      · exact hinj i hi' j hj' n ((mem_succ_iff hM n n).mpr (Or.inr rfl)) (hyin ▸ hyi) (hyjn ▸ hyj)
      · exact (hne_last j hj (hyje.symm.trans (h2.symm.trans (hgj.symm.trans (hgi.trans h1))))).elim
      · exact (hne_last i hi (hyie.symm.trans (h1.symm.trans (hgi.symm.trans (hgj.trans h2))))).elim
      · have hze : yi = yj := h1.symm.trans (hgi.symm.trans (hgj.trans h2))
        exact hinj i hi' j hj' yi (hyie ▸ val_mem_cod hf hi') hyi (hze ▸ hyj))
    n hn

theorem om_not_inj_fin (hM : M ⊨ ZFC) {k : M} (hk : Mem k om) : ¬ Injects om k := by
  intro ⟨f, hf, hinj⟩
  have hsub : Sub (succ hM k) om :=
    ord_trans (om_isOrd hM) (om_succ_mem hM hk)
  exact pigeonhole_om hM hk (inj_trans (injects_of_sub hM hsub).choose_spec ⟨hf, hinj⟩ hM)

theorem fin_prod_inj_om (hM : M ⊨ ZFC) {m : M} (hm : Mem m om) :
    ∃ k : M, Mem k om ∧ Injects (prod hM m m) k := by
  let isProdInj (a : ℕ) : Fm :=
    exIn omT fun k => exF fun f =>
      andF (allIn (varT a) fun x => allIn (varT a) fun y =>
        exIn (varT k) fun z => andF (app (varT f) (pairT (varT x) (varT y)) (varT z))
          (allF fun w => impF (app (varT f) (pairT (varT x) (varT y)) (varT w)) (eqF (varT w) (varT z))))
        (allIn (varT a) fun x1 => allIn (varT a) fun y1 =>
          allIn (varT a) fun x2 => allIn (varT a) fun y2 =>
            allIn (varT k) fun z =>
              impF (andF (app (varT f) (pairT (varT x1) (varT y1)) (varT z))
                         (app (varT f) (pairT (varT x2) (varT y2)) (varT z)))
                (andF (eqF (varT x1) (varT x2)) (eqF (varT y1) (varT y2))))
  exact om_induct_in hM (isProdInj 0) Fin.elim0
    (fun m => ∃ k : M, Mem k om ∧ Injects (prod hM m m) k)
    (fun m _ => by
      simp only [isProdInj, exIn, allIn, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd,
        realize_exF, realize_allF, realize_andF,
        realize_impF, realize_memF, realize_eqF, realize_omT, realize_app, realize_pairT,
        realize_varT_lt (show (0:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (0:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (0:ℕ) < 6 by omega),
        realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 6 by omega),
        realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (0:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega),
        realize_varT_lt (show (0:ℕ) < 8 by omega),
        realize_varT_lt (show (1:ℕ) < 8 by omega),
        realize_varT_lt (show (2:ℕ) < 8 by omega),
        realize_varT_lt (show (3:ℕ) < 8 by omega),
        realize_varT_lt (show (4:ℕ) < 8 by omega),
        realize_varT_lt (show (5:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (1:ℕ) < 2 by omega),
        realize_varT_lt (show (0:ℕ) < 9 by omega),
        realize_varT_lt (show (1:ℕ) < 9 by omega),
        realize_varT_lt (show (2:ℕ) < 9 by omega),
        realize_varT_lt (show (3:ℕ) < 9 by omega),
        realize_varT_lt (show (4:ℕ) < 9 by omega),
        realize_varT_lt (show (5:ℕ) < 9 by omega),
        realize_varT_lt (show (6:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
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
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_eq]
      refine exists_congr fun k => and_congr_right fun hk => ?_
      constructor
      · rintro ⟨f, htot, hinj⟩
        refine ⟨f, ?_, ?_⟩
        · intro p hp
          obtain ⟨x, y, hx, hy, rfl⟩ := (mem_prod_iff hM m m p).mp hp
          exact htot x hx y hy
        · intro p hp q hq z hz hpz hqz
          obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (mem_prod_iff hM m m p).mp hp
          obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (mem_prod_iff hM m m q).mp hq
          obtain ⟨rfl, rfl⟩ := hinj x1 hx1 y1 hy1 x2 hx2 y2 hy2 z hz ⟨hpz, hqz⟩
          rfl
      · rintro ⟨f, hf, hinj⟩
        refine ⟨f, fun x hx y hy => hf (pair x y) ((pair_mem_prod_iff hM m m x y).mpr ⟨hx, hy⟩),
          fun x1 hx1 y1 hy1 x2 hx2 y2 hy2 z hz ⟨h1, h2⟩ =>
            (ax_pair_inj hM x1 y1 x2 y2).mp (hinj _ ((pair_mem_prod_iff hM m m x1 y1).mpr ⟨hx1, hy1⟩)
              _ ((pair_mem_prod_iff hM m m x2 y2).mpr ⟨hx2, hy2⟩) z hz h1 h2)⟩)
    ⟨emp, om_zero hM, emp, fun p hp => by
      obtain ⟨x, _, hx, _, _⟩ := (mem_prod_iff hM emp emp p).mp hp
      exact (ax_emptyset hM x hx).elim,
      fun p hp => by
      obtain ⟨x, _, hx, _, _⟩ := (mem_prod_iff hM emp emp p).mp hp
      exact (ax_emptyset hM x hx).elim⟩
    (fun m hm ⟨k, hk, e, he, he_inj⟩ => by
      let km := omAdd hM k m
      have hkm : Mem km om := omAdd_mem hM hk hm
      let K := omAdd hM km (succ hM m)
      have hK : Mem K om := omAdd_mem hM hkm (om_succ_mem hM hm)
      obtain ⟨fk, hfk, hfk_v⟩ := omAdd_fun_param hM k hk
      obtain ⟨fkm, hfkm, hfkm_v⟩ := omAdd_fun_param hM km hkm
      have hfk_f := ((mem_funSpace_iff hM om om fk).mp hfk).2
      have hfkm_f := ((mem_funSpace_iff hM om om fkm).mp hfkm).2
      let φ : Fm := exF fun a => exF fun b => andF (eqF (varT 4) (pairT (varT a) (varT b)))
        (orF (andF (memF (varT a) (varT 0)) (andF (memF (varT b) (varT 0)) (app (varT 1) (varT 4) (varT 5))))
          (orF (andF (memF (varT a) (varT 0)) (andF (eqF (varT b) (varT 0)) (app (varT 2) (varT a) (varT 5))))
               (andF (eqF (varT a) (varT 0)) (app (varT 3) (varT b) (varT 5)))))
      obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (prod hM (succ hM m) (succ hM m)) K φ ![m, e, fk, fkm]
        (fun p z => ∃ a b : M, p = pair a b ∧
          ((Mem a m ∧ Mem b m ∧ App e p z) ∨
           (Mem a m ∧ b = m ∧ App fk a z) ∨
           (a = m ∧ App fkm b z)))
        (fun p z => by
          simp [φ,
            show (0:ℕ) < 8 by omega, show (1:ℕ) < 8 by omega, show (2:ℕ) < 8 by omega,
            show (3:ℕ) < 8 by omega, show (4:ℕ) < 8 by omega, show (5:ℕ) < 8 by omega,
            show (6:ℕ) < 8 by omega, show (7:ℕ) < 8 by omega,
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
            snoc_eq])
        (fun p hp => by
          obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM (succ hM m) (succ hM m) p).mp hp
          have ha_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) a ha
          have hb_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) b hb
          rcases (mem_succ_iff hM m a).mp ha with ham | ham_e
          · rcases (mem_succ_iff hM m b).mp hb with hbm | hbm_e
            · have hp_m : Mem (pair a b) (prod hM m m) := (pair_mem_prod_iff hM m m a b).mpr ⟨ham, hbm⟩
              refine ⟨val e (pair a b), ⟨a, b, rfl, Or.inl ⟨ham, hbm, app_val_of_funcOn he hp_m⟩⟩, ?_⟩
              rintro z ⟨a', b', heq, hc⟩
              obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp heq
              rcases hc with ⟨_, _, hz⟩ | ⟨_, hbm_eq, _⟩ | ⟨ham_eq, _⟩
              · exact (val_eq_of_app he hp_m hz).symm
              · exact (not_mem_self hM m (hbm_eq ▸ hbm)).elim
              · exact (not_mem_self hM m (ham_eq ▸ ham)).elim
            · refine ⟨val fk a, ⟨a, b, rfl, Or.inr (Or.inl ⟨ham, hbm_e, app_val_of_funcOn hfk_f ha_om⟩)⟩, ?_⟩
              rintro z ⟨a', b', heq, hc⟩
              obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp heq
              rcases hc with ⟨_, hbm, _⟩ | ⟨_, _, hz⟩ | ⟨ham_eq, _⟩
              · exact (not_mem_self hM m (hbm_e ▸ hbm)).elim
              · exact (val_eq_of_app hfk_f ha_om hz).symm
              · exact (not_mem_self hM m (ham_eq ▸ ham)).elim
          · refine ⟨val fkm b, ⟨a, b, rfl, Or.inr (Or.inr ⟨ham_e, app_val_of_funcOn hfkm_f hb_om⟩)⟩, ?_⟩
            rintro z ⟨a', b', heq, hc⟩
            obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp heq
            rcases hc with ⟨ham, _, _⟩ | ⟨ham, _, _⟩ | ⟨_, hz⟩
            · exact (not_mem_self hM m (ham_e ▸ ham)).elim
            · exact (not_mem_self hM m (ham_e ▸ ham)).elim
            · exact (val_eq_of_app hfkm_f hb_om hz).symm)
        (fun p z hp ⟨a, b, heq, hc⟩ => by
          subst heq
          obtain ⟨ha, hb⟩ := (pair_mem_prod_iff hM (succ hM m) (succ hM m) a b).mp hp
          have ha_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) a ha
          have hb_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) b hb
          have hk_sub_km := omAdd_le_left hM hk hm
          have hkm_sub_K := omAdd_le_left hM hkm (om_succ_mem hM hm)
          rcases hc with ⟨ham, hbm, hz⟩ | ⟨ham, _, hz⟩ | ⟨_, hz⟩
          · exact hkm_sub_K z (hk_sub_km z (val_eq_of_app he ((pair_mem_prod_iff hM m m a b).mpr ⟨ham, hbm⟩) hz ▸
              val_mem_cod he ((pair_mem_prod_iff hM m m a b).mpr ⟨ham, hbm⟩)))
          · exact hkm_sub_K z (val_eq_of_app hfk_f ha_om hz ▸ hfk_v a ha_om ▸
              omAdd_mono_right hM hk ha_om hm ham)
          · exact val_eq_of_app hfkm_f hb_om hz ▸ hfkm_v b hb_om ▸
              omAdd_mono_right hM hkm hb_om (om_succ_mem hM hm) hb)
      have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
      refine ⟨K, hK, g, hgf, fun p hp q hq z hz hpz hqz => ?_⟩
      obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (mem_prod_iff hM _ _ p).mp hp
      obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (mem_prod_iff hM _ _ q).mp hq
      obtain ⟨a1', b1', he1, hc1⟩ := hgv (pair a1 b1) hp
      obtain ⟨a2', b2', he2, hc2⟩ := hgv (pair a2 b2) hq
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a1 b1 a1' b1').mp he1
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a2 b2 a2' b2').mp he2
      have h1e : val g (pair a1 b1) = z := val_eq_of_app hgf hp hpz
      have h2e : val g (pair a2 b2) = z := val_eq_of_app hgf hq hqz
      have ha1_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) a1 ha1
      have ha2_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) a2 ha2
      have hb1_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) b1 hb1
      have hb2_om := ord_trans (om_isOrd hM) (om_succ_mem hM hm) b2 hb2
      have hk_sub_km := omAdd_le_left hM hk hm
      rcases hc1 with ⟨ha1m, hb1m, hza1⟩ | ⟨ha1m, hb1e, hza1⟩ | ⟨ha1e, hza1⟩ <;>
      rcases hc2 with ⟨ha2m, hb2m, hza2⟩ | ⟨ha2m, hb2e, hza2⟩ | ⟨ha2e, hza2⟩
      · rw [h1e] at hza1; rw [h2e] at hza2
        exact he_inj _ ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩)
          _ ((pair_mem_prod_iff hM m m a2 b2).mpr ⟨ha2m, hb2m⟩) z
          (val_eq_of_app he ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩) hza1 ▸
            val_mem_cod he ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩))
          hza1 hza2
      · rw [h1e] at hza1; rw [h2e] at hza2
        have h1k : Mem z k := by
          rw [← val_eq_of_app he ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩) hza1]
          exact val_mem_cod he ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩)
        have h2ge : Sub k z := by
          rw [← val_eq_of_app hfk_f ha2_om hza2, hfk_v a2 ha2_om]
          exact omAdd_le_left hM hk ha2_om
        exact (not_mem_self hM z (h2ge _ h1k)).elim
      · rw [h1e] at hza1; rw [h2e] at hza2
        have h1k : Mem z km := by
          rw [← val_eq_of_app he ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩) hza1]
          exact hk_sub_km _ (val_mem_cod he ((pair_mem_prod_iff hM m m a1 b1).mpr ⟨ha1m, hb1m⟩))
        have h2ge : Sub km z := by
          rw [← val_eq_of_app hfkm_f hb2_om hza2, hfkm_v b2 hb2_om]
          exact omAdd_le_left hM hkm hb2_om
        exact (not_mem_self hM z (h2ge _ h1k)).elim
      · rw [h1e] at hza1; rw [h2e] at hza2
        have h2k : Mem z k := by
          rw [← val_eq_of_app he ((pair_mem_prod_iff hM m m a2 b2).mpr ⟨ha2m, hb2m⟩) hza2]
          exact val_mem_cod he ((pair_mem_prod_iff hM m m a2 b2).mpr ⟨ha2m, hb2m⟩)
        have h1ge : Sub k z := by
          rw [← val_eq_of_app hfk_f ha1_om hza1, hfk_v a1 ha1_om]
          exact omAdd_le_left hM hk ha1_om
        exact (not_mem_self hM z (h1ge _ h2k)).elim
      · rw [h1e] at hza1; rw [h2e] at hza2
        have he1' := (val_eq_of_app hfk_f ha1_om hza1).symm.trans (hfk_v a1 ha1_om)
        have he2' := (val_eq_of_app hfk_f ha2_om hza2).symm.trans (hfk_v a2 ha2_om)
        have haeq := omAdd_left_cancel hM hk ha1_om ha2_om (he1'.symm.trans he2')
        rw [haeq, hb1e, hb2e]
      · rw [h1e] at hza1; rw [h2e] at hza2
        have h1lt : Mem z km := by
          rw [← val_eq_of_app hfk_f ha1_om hza1, hfk_v a1 ha1_om]
          exact omAdd_mono_right hM hk ha1_om hm ha1m
        have h2ge : Sub km z := by
          rw [← val_eq_of_app hfkm_f hb2_om hza2, hfkm_v b2 hb2_om]
          exact omAdd_le_left hM hkm hb2_om
        exact (not_mem_self hM z (h2ge _ h1lt)).elim
      · rw [h1e] at hza1; rw [h2e] at hza2
        have h2k : Mem z km := by
          rw [← val_eq_of_app he ((pair_mem_prod_iff hM m m a2 b2).mpr ⟨ha2m, hb2m⟩) hza2]
          exact hk_sub_km _ (val_mem_cod he ((pair_mem_prod_iff hM m m a2 b2).mpr ⟨ha2m, hb2m⟩))
        have h1ge : Sub km z := by
          rw [← val_eq_of_app hfkm_f hb1_om hza1, hfkm_v b1 hb1_om]
          exact omAdd_le_left hM hkm hb1_om
        exact (not_mem_self hM z (h1ge _ h2k)).elim
      · rw [h1e] at hza1; rw [h2e] at hza2
        have h2lt : Mem z km := by
          rw [← val_eq_of_app hfk_f ha2_om hza2, hfk_v a2 ha2_om]
          exact omAdd_mono_right hM hk ha2_om hm ha2m
        have h1ge : Sub km z := by
          rw [← val_eq_of_app hfkm_f hb1_om hza1, hfkm_v b1 hb1_om]
          exact omAdd_le_left hM hkm hb1_om
        exact (not_mem_self hM z (h1ge _ h2lt)).elim
      · rw [h1e] at hza1; rw [h2e] at hza2
        have he1' := (val_eq_of_app hfkm_f hb1_om hza1).symm.trans (hfkm_v b1 hb1_om)
        have he2' := (val_eq_of_app hfkm_f hb2_om hza2).symm.trans (hfkm_v b2 hb2_om)
        have hbeq := omAdd_left_cancel hM hkm hb1_om hb2_om (he1'.symm.trans he2')
        rw [ha1e, ha2e, hbeq])
    m hm

theorem om_prod_self_inj (hM : M ⊨ ZFC) (ωO : M) (hωO : IsHartogs (prod hM om om) ωO) :
    Injects (prod hM om om) om :=
  ord_prod_self_inj hM om ωO (om_isOrd hM) hωO (fun _ hm => om_succ_mem hM hm) fun m hm hinj => by
    obtain ⟨k, hk, hmk⟩ := fin_prod_inj_om hM hm
    exact om_not_inj_fin hM hk (inj_trans hinj.choose_spec hmk.choose_spec hM)

end OmArith

end Erdos1170V2
