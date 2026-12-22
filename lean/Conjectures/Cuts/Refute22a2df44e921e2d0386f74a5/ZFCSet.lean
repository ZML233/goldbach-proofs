import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCBase

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Set algebra, ordinals, choice, transfinite recursion, Mostowski collapse,
and natural number arithmetic inside an arbitrary model M of ZFC.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section SetOps
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Basic set constructors -/

def one_M : M := pow (emp : M)

lemma mem_one_iff (hM : M ⊨ ZFC) (z : M) : Mem z (one_M : M) ↔ z = emp := by
  unfold one_M
  rw [ax_pow hM]
  constructor
  · intro hz; exact (eq_emp_iff hM z).mpr fun w hw => ax_emptyset hM w (hz w hw)
  · rintro rfl; exact emp_sub hM emp

lemma one_ne_emp (hM : M ⊨ ZFC) : (one_M : M) ≠ emp := fun h =>
  ax_emptyset hM emp (h ▸ (mem_one_iff hM emp).mpr rfl)

lemma upair_exists (hM : M ⊨ ZFC) (a b : M) :
    ∃ u : M, ∀ z : M, Mem z u ↔ z = a ∨ z = b := by
  obtain ⟨B, hB⟩ := repl_Fm hM
    (orF (andF (eqF (varT 2) empT) (eqF (varT 3) (varT 0)))
         (andF (notF (eqF (varT 2) empT)) (eqF (varT 3) (varT 1))))
    ![a, b] (pow (one_M : M))
    (fun x y => (x = emp ∧ y = a) ∨ (x ≠ emp ∧ y = b))
    (fun x y => by
      simp [show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega)])
    (fun x _ => by
      by_cases hx : x = emp
      · exact ⟨a, Or.inl ⟨hx, rfl⟩, fun y hy => hy.elim And.right (fun h => (h.1 hx).elim)⟩
      · exact ⟨b, Or.inr ⟨hx, rfl⟩, fun y hy => hy.elim (fun h => (hx h.1).elim) And.right⟩)
  refine ⟨B, fun z => (hB z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl)
    · exact ⟨emp, (ax_pow hM one_M emp).mpr (emp_sub hM one_M), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨one_M, (ax_pow hM one_M one_M).mpr (sub_refl _), Or.inr ⟨one_ne_emp hM, rfl⟩⟩

noncomputable def sing (hM : M ⊨ ZFC) (a : M) : M := (singleton_exists hM a).choose
lemma mem_sing_iff (hM : M ⊨ ZFC) (a z : M) : Mem z (sing hM a) ↔ z = a :=
  (singleton_exists hM a).choose_spec z

noncomputable def upair (hM : M ⊨ ZFC) (a b : M) : M := (upair_exists hM a b).choose
lemma mem_upair_iff (hM : M ⊨ ZFC) (a b z : M) : Mem z (upair hM a b) ↔ z = a ∨ z = b :=
  (upair_exists hM a b).choose_spec z

noncomputable def binUnion (hM : M ⊨ ZFC) (a b : M) : M := union (upair hM a b)
lemma mem_binUnion_iff (hM : M ⊨ ZFC) (a b z : M) :
    Mem z (binUnion hM a b) ↔ Mem z a ∨ Mem z b := by
  unfold binUnion
  rw [ax_union hM]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases (mem_upair_iff hM a b y).mp hy with rfl | rfl <;> [exact Or.inl hz; exact Or.inr hz]
  · rintro (hz | hz)
    · exact ⟨a, (mem_upair_iff hM a b a).mpr (Or.inl rfl), hz⟩
    · exact ⟨b, (mem_upair_iff hM a b b).mpr (Or.inr rfl), hz⟩

noncomputable def succ (hM : M ⊨ ZFC) (a : M) : M := binUnion hM a (sing hM a)
lemma mem_succ_iff (hM : M ⊨ ZFC) (a z : M) : Mem z (succ hM a) ↔ Mem z a ∨ z = a := by
  rw [succ, mem_binUnion_iff, mem_sing_iff]

lemma binInter_exists (hM : M ⊨ ZFC) (a b : M) :
    ∃ c : M, ∀ z : M, Mem z c ↔ Mem z a ∧ Mem z b :=
  sep_Fm hM (memF (varT 1) (varT 0)) ![b] a (fun z => Mem z b)
    (fun z => by simp [snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega)])

noncomputable def binInter (hM : M ⊨ ZFC) (a b : M) : M := (binInter_exists hM a b).choose
lemma mem_binInter_iff (hM : M ⊨ ZFC) (a b z : M) :
    Mem z (binInter hM a b) ↔ Mem z a ∧ Mem z b :=
  (binInter_exists hM a b).choose_spec z

lemma sdiff_exists (hM : M ⊨ ZFC) (a b : M) :
    ∃ c : M, ∀ z : M, Mem z c ↔ Mem z a ∧ ¬ Mem z b :=
  sep_Fm hM (notF (memF (varT 1) (varT 0))) ![b] a (fun z => ¬ Mem z b)
    (fun z => by simp [snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega)])

noncomputable def sdiff (hM : M ⊨ ZFC) (a b : M) : M := (sdiff_exists hM a b).choose
lemma mem_sdiff_iff (hM : M ⊨ ZFC) (a b z : M) :
    Mem z (sdiff hM a b) ↔ Mem z a ∧ ¬ Mem z b :=
  (sdiff_exists hM a b).choose_spec z

lemma insert_M_mem (hM : M ⊨ ZFC) (a s z : M) :
    Mem z (binUnion hM (sing hM a) s) ↔ z = a ∨ Mem z s := by
  rw [mem_binUnion_iff, mem_sing_iff]

lemma prod_exists (hM : M ⊨ ZFC) (A B : M) :
    ∃ P : M, ∀ z : M, Mem z P ↔ ∃ a b : M, Mem a A ∧ Mem b B ∧ z = pair a b := by
  have hrow : ∀ a : M, ∃ R : M, ∀ z : M, Mem z R ↔ ∃ b : M, Mem b B ∧ z = pair a b := fun a => by
    obtain ⟨R, hR⟩ := repl_Fm hM (eqF (varT 2) (pairT (varT 0) (varT 1))) ![a] B
      (fun b z => z = pair a b)
      (fun b z => by
        simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega)])
      (fun b _ => ⟨pair a b, rfl, fun _ hz => hz⟩)
    exact ⟨R, hR⟩
  -- Form the set of rows { {pair a b | b ∈ B} | a ∈ A } via collection + extensionality
  let ψ : Fm := allF fun z => iffF (memF (varT z) (varT 2))
    (exIn (varT 0) fun b => eqF (varT z) (pairT (varT 1) (varT b)))
  obtain ⟨Rows, hRows⟩ := repl_Fm hM ψ ![B] A
    (fun a R => ∀ z : M, Mem z R ↔ ∃ b : M, Mem b B ∧ z = pair a b)
    (fun a R => by
      simp only [ψ, allIn, exIn, realize_allF, realize_iffF, realize_memF, realize_exF,
        realize_andF, realize_eqF, realize_pairT,
        realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_eq]
      exact forall_congr' fun z => iff_congr Iff.rfl (exists_congr fun b => by simp))
    (fun a _ => by
      obtain ⟨R, hR⟩ := hrow a
      exact ⟨R, hR, fun R' hR' => ax_ext hM R' R fun z => (hR' z).trans (hR z).symm⟩)
  refine ⟨union Rows, fun z => ?_⟩
  rw [ax_union hM]
  constructor
  · rintro ⟨R, hR, hz⟩
    obtain ⟨a, ha, hRa⟩ := (hRows R).mp hR
    obtain ⟨b, hb, rfl⟩ := (hRa z).mp hz
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨R, hR⟩ := hrow a
    exact ⟨R, (hRows R).mpr ⟨a, ha, hR⟩, (hR (pair a b)).mpr ⟨b, hb, rfl⟩⟩

noncomputable def prod (hM : M ⊨ ZFC) (A B : M) : M := (prod_exists hM A B).choose
lemma mem_prod_iff (hM : M ⊨ ZFC) (A B z : M) :
    Mem z (prod hM A B) ↔ ∃ a b : M, Mem a A ∧ Mem b B ∧ z = pair a b :=
  (prod_exists hM A B).choose_spec z

lemma pair_mem_prod_iff (hM : M ⊨ ZFC) (A B a b : M) :
    Mem (pair a b) (prod hM A B) ↔ Mem a A ∧ Mem b B := by
  rw [mem_prod_iff]
  constructor
  · rintro ⟨a', b', ha', hb', he⟩
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp he
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, b, ha, hb, rfl⟩

/-! ### Functions inside M -/

def IsFunc (f : M) : Prop :=
  ∀ x y₁ y₂ : M, App f x y₁ → App f x y₂ → y₁ = y₂

def RelIn (f A B : M) : Prop :=
  ∀ z : M, Mem z f → ∃ a b : M, Mem a A ∧ Mem b B ∧ z = pair a b

lemma funcOn_of_sub_prod (hM : M ⊨ ZFC) {f A B : M}
    (hf : Sub f (prod hM A B)) (htot : ∀ a : M, Mem a A → ∃! b : M, App f a b) :
    FuncOn f A B := by
  intro a ha
  obtain ⟨b, hb, hu⟩ := htot a ha
  have hbp : Mem b B := ((pair_mem_prod_iff hM A B a b).mp (hf _ hb)).2
  exact ⟨b, hbp, hb, fun y hy => hu y hy⟩

lemma funcSpace_exists (hM : M ⊨ ZFC) (A B : M) :
    ∃ F : M, ∀ f : M, Mem f F ↔ Sub f (prod hM A B) ∧ FuncOn f A B := by
  let φ : Fm := functionOn (varT 2) (varT 0) (varT 1)
  obtain ⟨F, hF⟩ := sep_Fm hM φ ![A, B] (pow (prod hM A B)) (fun f => FuncOn f A B)
    (fun f => by
      simp [φ, realize_functionOn_var (show (2:ℕ) < 3 by omega) (show (0:ℕ) < 3 by omega)
        (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega)])
  exact ⟨F, fun f => (hF f).trans (and_congr_left fun _ => ax_pow hM (prod hM A B) f)⟩

noncomputable def funSpace (hM : M ⊨ ZFC) (A B : M) : M := (funcSpace_exists hM A B).choose
lemma mem_funSpace_iff (hM : M ⊨ ZFC) (A B f : M) :
    Mem f (funSpace hM A B) ↔ Sub f (prod hM A B) ∧ FuncOn f A B :=
  (funcSpace_exists hM A B).choose_spec f

noncomputable def val (f x : M) : M :=
  letI := Classical.propDecidable
  if h : ∃ y : M, App f x y then h.choose else emp

lemma app_val (f x : M) (h : ∃ y : M, App f x y) : App f x (val f x) := by
  letI := Classical.propDecidable
  simp only [val, h, ↓reduceDIte]
  exact h.choose_spec

lemma val_eq_of_app {f A B x y : M} (hf : FuncOn f A B) (hx : Mem x A) (hxy : App f x y) :
    val f x = y := by
  obtain ⟨b, _, hb, hu⟩ := hf x hx
  have h1 := app_val f x ⟨b, hb⟩
  exact (hu _ h1).trans (hu _ hxy).symm

lemma val_mem_cod {f A B x : M} (hf : FuncOn f A B) (hx : Mem x A) :
    Mem (val f x) B := by
  obtain ⟨b, hbB, hb, hu⟩ := hf x hx
  rw [val_eq_of_app hf hx hb]; exact hbB

lemma app_val_of_funcOn {f A B x : M} (hf : FuncOn f A B) (hx : Mem x A) :
    App f x (val f x) := by
  obtain ⟨b, _, hb, _⟩ := hf x hx
  exact app_val f x ⟨b, hb⟩

lemma fun_ext_graph (hM : M ⊨ ZFC) {f g A B : M}
    (hf : Mem f (funSpace hM A B)) (hg : Mem g (funSpace hM A B))
    (heq : ∀ x : M, Mem x A → val f x = val g x) : f = g := by
  obtain ⟨hfs, hff⟩ := (mem_funSpace_iff hM A B f).mp hf
  obtain ⟨hgs, hgf⟩ := (mem_funSpace_iff hM A B g).mp hg
  apply ax_ext hM
  intro z
  constructor
  · intro hz
    obtain ⟨a, b, ha, _, rfl⟩ := (mem_prod_iff hM A B z).mp (hfs z hz)
    have hbv : b = val f a := (val_eq_of_app hff ha hz).symm
    rw [hbv, heq a ha]
    exact app_val_of_funcOn hgf ha
  · intro hz
    obtain ⟨a, b, ha, _, rfl⟩ := (mem_prod_iff hM A B z).mp (hgs z hz)
    have hbv : b = val g a := (val_eq_of_app hgf ha hz).symm
    rw [hbv, ← heq a ha]
    exact app_val_of_funcOn hff ha

/-- Clean graph builder: given A, B and a definable total unique relation R x y (y ∈ B),
    builds f ∈ funSpace A B with ∀ x ∈ A, R x (val f x). -/
lemma mk_fun_of_graph (hM : M ⊨ ZFC) {n : ℕ} (A B : M) (φ : Fm)
    (ps : Fin n → M) (R : M → M → Prop)
    (hR : ∀ x y : M, (φ (n + 2)).Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) ↔ R x y)
    (htot : ∀ x : M, Mem x A → ∃! y : M, R x y)
    (hcod : ∀ x y : M, Mem x A → R x y → Mem y B) :
    ∃ f : M, Mem f (funSpace hM A B) ∧ ∀ x : M, Mem x A → R x (val f x) := by
  let ψ : L.BoundedFormula Empty (n + 2) :=
    ((Term.var (Sum.inr ⟨n + 1, by omega⟩)).bdEqual
      (pairT (varT n) (varT (n + 2)) (n + 3)) ⊓ (φ (n + 2)).liftAt 1 (n + 1)).ex
  have hψ : ∀ x z : M,
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) z) ↔ ∃ y : M, z = pair x y ∧ R x y := by
    intro x z
    simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      realize_pairT,
      realize_varT_lt (show n < n + 3 by omega),
      realize_varT_lt (show n + 2 < n + 3 by omega),
      snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
      snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
      snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
      snoc_eq]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [BoundedFormula.realize_liftAt (by omega : n + 1 ≤ n + 2)]
    have hcomp :
        (Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps x) z) y) ∘
          (fun i : Fin (n + 2) => if i.1 < n + 1 then Fin.castAdd 1 i else i.addNat 1) =
        Fin.snoc (Fin.snoc ps x) y := by
      funext i; simp only [Function.comp_apply]
      by_cases hi : i.1 < n + 1
      · simp only [hi, ↓reduceIte]
        have h1 : (Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps x) z) y) ⟨i.1, show i.1 < n + 3 by omega⟩ =
            Fin.snoc (α := fun _ => M) (Fin.snoc ps x) z ⟨i.1, show i.1 < n + 2 by omega⟩ :=
          snoc_lt (Fin.snoc (Fin.snoc ps x) z) y (show i.1 < n + 3 by omega) (show i.1 < n + 2 by omega)
        trans Fin.snoc (α := fun _ => M) (Fin.snoc ps x) z ⟨i.1, show i.1 < n + 2 by omega⟩
        · exact h1
        by_cases h0 : i.1 < n
        · have hl : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) z ⟨i.1, show i.1 < n + 2 by omega⟩ = ps ⟨i.1, h0⟩ := by
            rw [snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
                snoc_lt _ _ (show i.1 < n + 1 by omega) h0]
          have hr : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) y ⟨i.1, show i.1 < n + 2 by omega⟩ = ps ⟨i.1, h0⟩ := by
            rw [snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
                snoc_lt _ _ (show i.1 < n + 1 by omega) h0]
          exact hl.trans hr.symm
        · have he : i.1 = n := by omega
          have hl : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) z ⟨i.1, show i.1 < n + 2 by omega⟩ = x := by
            rw [show (⟨i.1, show i.1 < n + 2 by omega⟩ : Fin (n + 2)) = ⟨n, show n < n + 2 by omega⟩ from Fin.ext he,
                snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega), snoc_eq]
          have hr : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) y i = x := by
            rw [show i = ⟨n, show n < n + 2 by omega⟩ from Fin.ext he,
                snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega), snoc_eq]
          exact hl.trans hr.symm
      · have he : i.1 = n + 1 := by omega
        simp only [hi, ↓reduceIte]
        rw [show i.addNat 1 = ⟨n + 2, by omega⟩ from Fin.ext (by simp [he]),
            show i = ⟨n + 1, by omega⟩ from Fin.ext he, snoc_eq, snoc_eq]
    exact (Iff.of_eq (congrArg ((φ (n + 2)).Realize Empty.elim) hcomp)).trans (hR x y)
  obtain ⟨f, hf⟩ := repl_exists hM ψ ps A fun x hx => by
    obtain ⟨y, hy, hu⟩ := htot x hx
    refine ⟨pair x y, (hψ x (pair x y)).mpr ⟨y, rfl, hy⟩, fun z hz => ?_⟩
    obtain ⟨y', rfl, hy'⟩ := (hψ x z).mp hz
    exact congrArg (pair x) (hu y' hy')
  have hmem : ∀ z : M, Mem z f ↔ ∃ x y : M, Mem x A ∧ R x y ∧ z = pair x y := by
    intro z; rw [hf]; constructor
    · rintro ⟨x, hx, hz⟩
      obtain ⟨y, rfl, hy⟩ := (hψ x z).mp hz
      exact ⟨x, y, hx, hy, rfl⟩
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨x, hx, (hψ x (pair x y)).mpr ⟨y, rfl, hy⟩⟩
  have hff : FuncOn f A B := by
    intro x hx
    obtain ⟨y, hy, hu⟩ := htot x hx
    refine ⟨y, hcod x y hx hy, (hmem (pair x y)).mpr ⟨x, y, hx, hy, rfl⟩, fun y' hy' => ?_⟩
    obtain ⟨x', y'', _, hy'', he⟩ := (hmem (pair x y')).mp hy'
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM x y' x' y'').mp he
    exact hu y' hy''
  refine ⟨f, (mem_funSpace_iff hM A B f).mpr ⟨?_, hff⟩, fun x hx => ?_⟩
  · intro z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (hmem z).mp hz
    exact (pair_mem_prod_iff hM A B x y).mpr ⟨hx, hcod x y hx hy⟩
  · obtain ⟨y, hy, hu⟩ := htot x hx
    have hval := val_eq_of_app hff hx ((hmem (pair x y)).mpr ⟨x, y, hx, hy, rfl⟩)
    exact hval ▸ hy

lemma sep_prod_exists (hM : M ⊨ ZFC) {n : ℕ} (A B : M) (φ : Fm)
    (ps : Fin n → M) (R : M → M → Prop)
    (hR : ∀ x y : M, (φ (n + 2)).Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) ↔ R x y) :
    ∃ S : M, ∀ z : M, Mem z S ↔ ∃ x y : M, Mem x A ∧ Mem y B ∧ z = pair x y ∧ R x y := by
  let ψ : L.BoundedFormula Empty (n + 1) :=
    ((Term.var (Sum.inr ⟨n, by omega⟩)).bdEqual
      (pairT (varT (n + 1)) (varT (n + 2)) (n + 3)) ⊓ (φ (n + 2)).liftAt 1 n).ex.ex
  have hψ : ∀ z : M,
      ψ.Realize Empty.elim (Fin.snoc ps z) ↔ ∃ x y : M, z = pair x y ∧ R x y := by
    intro z
    simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      realize_pairT,
      realize_varT_lt (show n + 1 < n + 3 by omega),
      realize_varT_lt (show n + 2 < n + 3 by omega),
      snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
      snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
      snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
      snoc_eq]
    refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
    rw [BoundedFormula.realize_liftAt (by omega : n ≤ n + 2)]
    have hcomp :
        (Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps z) x) y) ∘
          (fun i : Fin (n + 2) => if i.1 < n then Fin.castAdd 1 i else i.addNat 1) =
        Fin.snoc (Fin.snoc ps x) y := by
      funext i; simp only [Function.comp_apply]
      by_cases hi : i.1 < n
      · simp only [hi, ↓reduceIte]
        have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps z) x) y ⟨i.1, by omega⟩ =
            ps ⟨i.1, hi⟩ := by
          rw [snoc_lt _ _ (show i.1 < n + 3 by omega) (show i.1 < n + 2 by omega),
              snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
              snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
        have h2 : Fin.snoc (α := fun _ => M) (Fin.snoc ps x) y ⟨i.1, by omega⟩ =
            ps ⟨i.1, hi⟩ := by
          rw [snoc_lt _ _ (show i.1 < n + 2 by omega) (show i.1 < n + 1 by omega),
              snoc_lt _ _ (show i.1 < n + 1 by omega) hi]
        exact h1.trans h2.symm
      · by_cases h1 : i.1 = n
        · simp only [hi, ↓reduceIte]
          rw [show i.addNat 1 = ⟨n + 1, by omega⟩ from Fin.ext (by simp [h1]),
              show i = ⟨n, by omega⟩ from Fin.ext h1,
              snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
              snoc_eq,
              snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
              snoc_eq]
        · have h2 : i.1 = n + 1 := by omega
          simp only [hi, ↓reduceIte]
          rw [show i.addNat 1 = ⟨n + 2, by omega⟩ from Fin.ext (by simp [h2]),
              show i = ⟨n + 1, by omega⟩ from Fin.ext h2, snoc_eq, snoc_eq]
    exact (Iff.of_eq (congrArg ((φ (n + 2)).Realize Empty.elim) hcomp)).trans (hR x y)
  obtain ⟨S, hS⟩ := sep_exists hM ψ ps (prod hM A B)
  refine ⟨S, fun z => (hS z).trans ?_⟩
  rw [mem_prod_iff, hψ]
  constructor
  · rintro ⟨⟨x, y, hx, hy, rfl⟩, ⟨x', y', he, hr⟩⟩
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM x y x' y').mp he
    exact ⟨x, y, hx, hy, rfl, hr⟩
  · rintro ⟨x, y, hx, hy, rfl, hr⟩
    exact ⟨⟨x, y, hx, hy, rfl⟩, ⟨x, y, rfl, hr⟩⟩

/-! ### Range, image, preimage, restriction, composition, inverse, disjoint union, indexed union -/

lemma ran_exists (hM : M ⊨ ZFC) (f A B : M) (hf : FuncOn f A B) :
    ∃ R : M, ∀ y : M, Mem y R ↔ ∃ x : M, Mem x A ∧ App f x y := by
  obtain ⟨R, hR⟩ := repl_Fm hM (app (varT 0) (varT 1) (varT 2)) ![f] A (fun x y => App f x y)
    (fun x y => by
      simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega)])
    (fun x hx => by
      obtain ⟨y, _, hy, hu⟩ := hf x hx
      exact ⟨y, hy, hu⟩)
  exact ⟨R, hR⟩

noncomputable def ran (hM : M ⊨ ZFC) {f A B : M} (hf : FuncOn f A B) : M :=
  (ran_exists hM f A B hf).choose
lemma mem_ran_iff (hM : M ⊨ ZFC) {f A B : M} (hf : FuncOn f A B) (y : M) :
    Mem y (ran hM hf) ↔ ∃ x : M, Mem x A ∧ val f x = y := by
  unfold ran
  rw [(ran_exists hM f A B hf).choose_spec]
  exact exists_congr fun x => and_congr_right fun hx =>
    ⟨fun hy => val_eq_of_app hf hx hy, fun he => he ▸ app_val_of_funcOn hf hx⟩

lemma image_exists (hM : M ⊨ ZFC) {f A B : M} (hf : FuncOn f A B) (S : M) (hS : Sub S A) :
    ∃ R : M, ∀ y : M, Mem y R ↔ ∃ x : M, Mem x S ∧ val f x = y := by
  have hfS : FuncOn f S B := fun x hx => hf x (hS x hx)
  exact ⟨ran hM hfS, mem_ran_iff hM hfS⟩

lemma preimage_exists (hM : M ⊨ ZFC) (f A B T : M) (hf : FuncOn f A B) :
    ∃ S : M, ∀ x : M, Mem x S ↔ Mem x A ∧ Mem (val f x) T := by
  obtain ⟨S, hS⟩ := sep_Fm hM (exIn (varT 1) fun y => app (varT 0) (varT 2) (varT y)) ![f, T] A
    (fun x => ∃ y : M, Mem y T ∧ App f x y)
    (fun x => by
      simp [exIn,
        show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega)])
  refine ⟨S, fun x => (hS x).trans (and_congr_right fun hx => ?_)⟩
  constructor
  · rintro ⟨y, hyT, hxy⟩
    rwa [val_eq_of_app hf hx hxy]
  · intro hT; exact ⟨val f x, hT, app_val_of_funcOn hf hx⟩

lemma restrict_exists (hM : M ⊨ ZFC) (f A B S : M) (hf : FuncOn f A B) (hS : Sub S A) :
    ∃ g : M, Mem g (funSpace hM S B) ∧ ∀ x : M, Mem x S → val g x = val f x := by
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM S B (app (varT 0) (varT 1) (varT 2)) ![f]
    (fun x y => App f x y)
    (fun x y => by
      simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega)])
    (fun x hx => by
      obtain ⟨y, _, hy, hu⟩ := hf x (hS x hx)
      exact ⟨y, hy, hu⟩)
    (fun x y hx hy => by
      obtain ⟨y', hy'B, _, hu⟩ := hf x (hS x hx)
      rwa [hu y hy])
  exact ⟨g, hg, fun x hx => val_eq_of_app (hf) (hS x hx) (hgv x hx) |>.symm⟩

lemma restrict_sub_exists (hM : M ⊨ ZFC) (f S : M) (B : M) :
    ∃ g : M, ∀ z : M, Mem z g ↔ Mem z f ∧ Mem z (prod hM S B) :=
  ⟨binInter hM f (prod hM S B), mem_binInter_iff hM f (prod hM S B)⟩

lemma id_func_exists (hM : M ⊨ ZFC) (A : M) :
    ∃ e : M, Mem e (funSpace hM A A) ∧ ∀ x : M, Mem x A → val e x = x := by
  obtain ⟨e, he, hev⟩ := mk_fun_of_graph hM A A (eqF (varT 1) (varT 0)) Fin.elim0
    (fun x y => y = x)
    (fun x y => by
      simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega]
      have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc Fin.elim0 x) y 1 = y :=
        Fin.snoc_last (α := fun _ => M) y (Fin.snoc Fin.elim0 x)
      have h0 : Fin.snoc (α := fun _ => M) Fin.elim0 x 0 = x :=
        Fin.snoc_last (α := fun _ => M) x Fin.elim0
      rw [h1, h0])
    (fun x _ => ⟨x, rfl, fun _ h => h⟩)
    (fun _ _ hx hy => hy ▸ hx)
  exact ⟨e, he, hev⟩

lemma comp_exists (hM : M ⊨ ZFC) {f g A B C : M}
    (hf : FuncOn f A B) (hg : FuncOn g B C) :
    ∃ h : M, Mem h (funSpace hM A C) ∧ ∀ x : M, Mem x A → val h x = val g (val f x) := by
  let φ : Fm := exF fun y => andF (app (varT 0) (varT 2) (varT y)) (app (varT 1) (varT y) (varT 3))
  obtain ⟨h, hh, hhv⟩ := mk_fun_of_graph hM A C φ ![f, g]
    (fun x z => ∃ y : M, App f x y ∧ App g y z)
    (fun x z => by
      simp [φ, show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega)])
    (fun x hx => by
      obtain ⟨y, hyB, hxy, huy⟩ := hf x hx
      obtain ⟨z, _, hyz, huz⟩ := hg y hyB
      refine ⟨z, ⟨y, hxy, hyz⟩, fun z' ⟨y', hxy', hyz'⟩ => ?_⟩
      have : y' = y := huy y' hxy'
      exact huz z' (this ▸ hyz'))
    (fun x z hx ⟨y, hxy, hyz⟩ => by
      obtain ⟨y', hy'B, _, huy⟩ := hf x hx
      have hye : y = y' := huy y hxy
      obtain ⟨z', hz'C, _, huz⟩ := hg y' hy'B
      rwa [huz z (hye ▸ hyz)])
  refine ⟨h, hh, fun x hx => ?_⟩
  obtain ⟨y, hxy, hyz⟩ := hhv x hx
  have h1 := val_eq_of_app hf hx hxy
  have h2 := val_eq_of_app hg (val_mem_cod hf hx) (by rwa [h1])
  exact h2.symm

def BijOn_M (f A B : M) : Prop :=
  InjOn_M f A B ∧ ∀ y : M, Mem y B → ∃ x : M, Mem x A ∧ App f x y

lemma bij_of_inj_surj {f A B : M} (hf : InjOn_M f A B)
    (hsurj : ∀ y : M, Mem y B → ∃ x : M, Mem x A ∧ val f x = y) : BijOn_M f A B :=
  ⟨hf, fun y hy => by obtain ⟨x, hx, rfl⟩ := hsurj y hy; exact ⟨x, hx, app_val_of_funcOn hf.1 hx⟩⟩

lemma inj_trans {f g A B C : M} (hf : InjOn_M f A B) (hg : InjOn_M g B C) (hM : M ⊨ ZFC) :
    Injects A C := by
  obtain ⟨h, hh, hhv⟩ := comp_exists hM hf.1 hg.1
  have hhf := ((mem_funSpace_iff hM A C h).mp hh).2
  refine ⟨h, hhf, fun i hi j hj z _ hiz hjz => ?_⟩
  have h1 := val_eq_of_app hhf hi hiz
  have h2 := val_eq_of_app hhf hj hjz
  have h3 : val g (val f i) = val g (val f j) := by rw [← hhv i hi, ← hhv j hj, h1, h2]
  have h4 : val f i = val f j :=
    hg.2 (val f i) (val_mem_cod hf.1 hi) (val f j) (val_mem_cod hf.1 hj)
      (val g (val f i)) (val_mem_cod hg.1 (val_mem_cod hf.1 hi))
      (app_val_of_funcOn hg.1 (val_mem_cod hf.1 hi))
      (by rw [h3]; exact app_val_of_funcOn hg.1 (val_mem_cod hf.1 hj))
  exact hf.2 i hi j hj (val f i) (val_mem_cod hf.1 hi)
    (app_val_of_funcOn hf.1 hi) (by rw [h4]; exact app_val_of_funcOn hf.1 hj)

lemma injects_refl (hM : M ⊨ ZFC) (A : M) : Injects A A := by
  obtain ⟨e, he, hev⟩ := id_func_exists hM A
  have hef := ((mem_funSpace_iff hM A A e).mp he).2
  refine ⟨e, hef, fun i hi j hj x _ hix hjx => ?_⟩
  have h1 := (hev i hi).symm.trans (val_eq_of_app hef hi hix)
  have h2 := (hev j hj).symm.trans (val_eq_of_app hef hj hjx)
  exact h1.trans h2.symm

lemma injects_of_sub (hM : M ⊨ ZFC) {A B : M} (hAB : Sub A B) : Injects A B := by
  obtain ⟨e, he, hev⟩ := mk_fun_of_graph hM A B (eqF (varT 1) (varT 0)) Fin.elim0
    (fun x y => y = x)
    (fun x y => by
      simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega]
      have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc Fin.elim0 x) y 1 = y :=
        Fin.snoc_last (α := fun _ => M) y (Fin.snoc Fin.elim0 x)
      have h0 : Fin.snoc (α := fun _ => M) Fin.elim0 x 0 = x :=
        Fin.snoc_last (α := fun _ => M) x Fin.elim0
      rw [h1, h0])
    (fun x _ => ⟨x, rfl, fun _ h => h⟩)
    (fun _ _ hx hy => hy ▸ hAB _ hx)
  have hef := ((mem_funSpace_iff hM A B e).mp he).2
  refine ⟨e, hef, fun i hi j hj x _ hix hjx => ?_⟩
  exact ((hev i hi).symm.trans (val_eq_of_app hef hi hix)).trans
    ((hev j hj).symm.trans (val_eq_of_app hef hj hjx)).symm

lemma inv_func_on_exists (hM : M ⊨ ZFC) {f A B : M} (hf : BijOn_M f A B) :
    ∃ g : M, Mem g (funSpace hM B A) ∧ BijOn_M g B A ∧
      (∀ x : M, Mem x A → val g (val f x) = x) ∧
      (∀ y : M, Mem y B → val f (val g y) = y) := by
  let φ : Fm := andF (memF (varT 2) (varT 1)) (app (varT 0) (varT 2) (varT 1 |> fun _ => varT 1))
  -- Wait: varT 1 is A, varT 2 is y, varT 3 is x
  let ψ : Fm := andF (memF (varT 3) (varT 1)) (app (varT 0) (varT 3) (varT 2))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM B A ψ ![f, A]
    (fun y x => Mem x A ∧ App f x y)
    (fun y x => by
      simp [ψ, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega)])
    (fun y hy => by
      obtain ⟨x, hxA, hxy⟩ := hf.2 y hy
      exact ⟨x, ⟨hxA, hxy⟩, fun x' ⟨hx'A, hx'y⟩ => hf.1.2 x' hx'A x hxA y hy hx'y hxy⟩)
    (fun _ _ _ h => h.1)
  have hgf := ((mem_funSpace_iff hM B A g).mp hg).2
  have hfg : ∀ y : M, Mem y B → val f (val g y) = y := fun y hy => by
    obtain ⟨hxA, hxy⟩ := hgv y hy
    exact val_eq_of_app hf.1.1 hxA hxy
  have hgf_eq : ∀ x : M, Mem x A → val g (val f x) = x := fun x hx => by
    have hfxB : Mem (val f x) B := val_mem_cod hf.1.1 hx
    obtain ⟨hgfxA, hpair⟩ := hgv (val f x) hfxB
    exact hf.1.2 _ hgfxA x hx (val f x) hfxB hpair (app_val_of_funcOn hf.1.1 hx)
  refine ⟨g, hg, ⟨⟨hgf, fun y₁ hy₁ y₂ hy₂ x _ h1 h2 => ?_⟩, fun x hx => ?_⟩, hgf_eq, hfg⟩
  · have e1 := val_eq_of_app hgf hy₁ h1
    have e2 := val_eq_of_app hgf hy₂ h2
    have e3 : val g y₁ = val g y₂ := e1.trans e2.symm
    rw [← hfg y₁ hy₁, ← hfg y₂ hy₂, e3]
  · exact ⟨val f x, val_mem_cod hf.1.1 hx, by
      have hp : App g (val f x) (val g (val f x)) :=
        app_val_of_funcOn hgf (val_mem_cod hf.1.1 hx)
      rw [hgf_eq x hx] at hp; exact hp⟩

lemma not_injects_pow (hM : M ⊨ ZFC) (A : M) : ¬ Injects (pow A) A := by
  rintro ⟨f, hf, hfinj⟩
  let φ : Fm := exIn (varT 1) fun x => andF (app (varT 0) (varT x) (varT 2)) (notF (memF (varT 2) (varT x)))
  obtain ⟨D, hD⟩ := sep_Fm hM φ ![f, pow A] A
    (fun a => ∃ x : M, Mem x (pow A) ∧ App f x a ∧ ¬ Mem a x)
    (fun a => by
      simp [φ, exIn,
        show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega)])
  have hDp : Mem D (pow A) := (ax_pow hM A D).mpr fun a ha => ((hD a).mp ha).1
  set d := val f D
  have hdA : Mem d A := val_mem_cod hf hDp
  have hfd : App f D d := app_val_of_funcOn hf hDp
  by_cases hmem : Mem d D
  · obtain ⟨_, x, hxp, hfx, hnd⟩ := (hD d).mp hmem
    have : x = D := hfinj x hxp D hDp d hdA hfx hfd
    exact hnd (this ▸ hmem)
  · exact hmem ((hD d).mpr ⟨hdA, D, hDp, hfd, hmem⟩)

/-! ### Disjoint union and indexed union -/

noncomputable def two_M (hM : M ⊨ ZFC) : M := upair hM emp (one_M : M)
lemma mem_two_iff (hM : M ⊨ ZFC) (z : M) : Mem z (two_M hM) ↔ z = emp ∨ z = one_M :=
  mem_upair_iff hM emp one_M z

noncomputable def sum_M (hM : M ⊨ ZFC) (A B : M) : M :=
  binUnion hM (prod hM (sing hM emp) A) (prod hM (sing hM one_M) B)

lemma mem_sum_iff (hM : M ⊨ ZFC) (A B z : M) :
    Mem z (sum_M hM A B) ↔
      (∃ a : M, Mem a A ∧ z = pair emp a) ∨ (∃ b : M, Mem b B ∧ z = pair one_M b) := by
  rw [sum_M, mem_binUnion_iff, mem_prod_iff, mem_prod_iff]
  constructor
  · rintro (⟨t, a, ht, ha, rfl⟩ | ⟨t, b, ht, hb, rfl⟩)
    · rw [mem_sing_iff] at ht; exact Or.inl ⟨a, ha, ht ▸ rfl⟩
    · rw [mem_sing_iff] at ht; exact Or.inr ⟨b, hb, ht ▸ rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨emp, a, (mem_sing_iff hM emp emp).mpr rfl, ha, rfl⟩
    · exact Or.inr ⟨one_M, b, (mem_sing_iff hM one_M one_M).mpr rfl, hb, rfl⟩

lemma iUnion_exists (hM : M ⊨ ZFC) (I : M) (g : M → M) (B : M) (hB : ∀ i : M, Mem i I → Sub (g i) B)
    (φ : Fm) {n : ℕ} (ps : Fin n → M)
    (hφ : ∀ i x : M, (φ (n + 2)).Realize Empty.elim (Fin.snoc (Fin.snoc ps i) x) ↔ x = g i) :
    ∃ U : M, ∀ z : M, Mem z U ↔ ∃ i : M, Mem i I ∧ Mem z (g i) := by
  obtain ⟨S, hS⟩ := repl_Fm hM φ ps I (fun i x => x = g i) hφ
    (fun i _ => ⟨g i, rfl, fun _ h => h⟩)
  refine ⟨union S, fun z => ?_⟩
  rw [ax_union hM]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨i, hi, rfl⟩ := (hS x).mp hx
    exact ⟨i, hi, hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨g i, (hS (g i)).mpr ⟨i, hi, rfl⟩, hz⟩

lemma iUnion_fun_exists (hM : M ⊨ ZFC) (I F : M) (f : M) (hf : FuncOn f I F) :
    ∃ U : M, ∀ z : M, Mem z U ↔ ∃ i : M, Mem i I ∧ Mem z (val f i) := by
  obtain ⟨S, hS⟩ := ran_exists hM f I F hf
  refine ⟨union S, fun z => ?_⟩
  rw [ax_union hM]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨i, hi, hiy⟩ := (hS y).mp hy
    rw [← val_eq_of_app hf hi hiy] at hz
    exact ⟨i, hi, hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨val f i, (hS (val f i)).mpr ⟨i, hi, app_val_of_funcOn hf hi⟩, hz⟩

/-! ### Axiom of Choice from Zorn's Lemma -/

lemma axiom_of_choice (hM : M ⊨ ZFC) (F : M) (hne : ∀ A : M, Mem A F → A ≠ emp) :
    ∃ g : M, FuncOn g F (union F) ∧ Sub g (prod hM F (union F)) ∧
      ∀ A : M, Mem A F → Mem (val g A) A := by
  let U := union F
  let P0 := prod hM F U
  -- X = {p ∈ pow P0 | IsFunc p ∧ ∀ A ∈ F, ∀ y, App p A y → Mem y A}
  let φ : Fm := andF
    (allF fun x => allF fun y₁ => allF fun y₂ =>
      impF (andF (app (varT 1) (varT x) (varT y₁)) (app (varT 1) (varT x) (varT y₂)))
           (eqF (varT y₁) (varT y₂)))
    (allIn (varT 0) fun A => allF fun y =>
      impF (app (varT 1) (varT A) (varT y)) (memF (varT y) (varT A)))
  obtain ⟨X, hX⟩ := sep_Fm hM φ ![F] (pow P0)
    (fun p => IsFunc p ∧ ∀ A : M, Mem A F → ∀ y : M, App p A y → Mem y A)
    (fun p => by
      simp [φ, IsFunc, allIn,
        show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
        show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega)])
  have hmemX : ∀ p : M, Mem p X ↔
      Sub p P0 ∧ IsFunc p ∧ ∀ A : M, Mem A F → ∀ y : M, App p A y → Mem y A :=
    fun p => (hX p).trans (and_congr_left fun _ => ax_pow hM P0 p)
  have hempX : Mem emp X := (hmemX emp).mpr
    ⟨emp_sub hM P0, fun _ _ _ h => (ax_emptyset hM _ h).elim,
      fun _ _ _ h => (ax_emptyset hM _ h).elim⟩
  have hXne : X ≠ emp := fun h => ax_emptyset hM emp (h ▸ hempX)
  have hchain : ∀ C : M, Sub C X →
      (∀ w₁ : M, Mem w₁ C → ∀ w₂ : M, Mem w₂ C → Sub w₁ w₂ ∨ Sub w₂ w₁) →
      Mem (union C) X := by
    intro C hCX htot
    rw [hmemX]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hwC, hzw⟩ := (ax_union hM C z).mp hz
      exact ((hmemX w).mp (hCX w hwC)).1 z hzw
    · intro x y₁ y₂ h1 h2
      obtain ⟨w₁, hw₁, hx₁⟩ := (ax_union hM C (pair x y₁)).mp h1
      obtain ⟨w₂, hw₂, hx₂⟩ := (ax_union hM C (pair x y₂)).mp h2
      rcases htot w₁ hw₁ w₂ hw₂ with hsub | hsub
      · exact ((hmemX w₂).mp (hCX w₂ hw₂)).2.1 x y₁ y₂ (hsub _ hx₁) hx₂
      · exact ((hmemX w₁).mp (hCX w₁ hw₁)).2.1 x y₁ y₂ hx₁ (hsub _ hx₂)
    · intro A hAF y hAy
      obtain ⟨w, hwC, hAw⟩ := (ax_union hM C (pair A y)).mp hAy
      exact ((hmemX w).mp (hCX w hwC)).2.2 A hAF y hAw
  obtain ⟨m, hmX, hmax⟩ := ax_zorn hM X hXne hchain
  obtain ⟨hmP0, hmF, hmCh⟩ := (hmemX m).mp hmX
  have htot : ∀ A : M, Mem A F → ∃ y : M, App m A y := by
    intro A hAF
    by_contra hno
    push Not at hno
    have hAne : A ≠ emp := hne A hAF
    have hex : ∃ y : M, Mem y A := by
      by_contra h; push Not at h; exact hAne ((eq_emp_iff hM A).mpr h)
    obtain ⟨y, hyA⟩ := hex
    let m' := binUnion hM m (sing hM (pair A y))
    have hm'_mem : Mem m' X := (hmemX m').mpr (by
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases (mem_binUnion_iff hM m (sing hM (pair A y)) z).mp hz with h1 | h2
        · exact hmP0 z h1
        · rw [mem_sing_iff] at h2; subst h2
          exact (pair_mem_prod_iff hM F U A y).mpr ⟨hAF, (ax_union hM F y).mpr ⟨A, hAF, hyA⟩⟩
      · intro x y₁ y₂ h1 h2
        rcases (mem_binUnion_iff hM m (sing hM (pair A y)) (pair x y₁)).mp h1 with ha1 | ha2
        · rcases (mem_binUnion_iff hM m (sing hM (pair A y)) (pair x y₂)).mp h2 with hb1 | hb2
          · exact hmF x y₁ y₂ ha1 hb1
          · rw [mem_sing_iff] at hb2
            obtain ⟨rfl, _⟩ := (ax_pair_inj hM x y₂ A y).mp hb2
            exact (hno y₁ ha1).elim
        · rw [mem_sing_iff] at ha2
          obtain ⟨hxa, hy1y⟩ := (ax_pair_inj hM x y₁ A y).mp ha2
          rcases (mem_binUnion_iff hM m (sing hM (pair A y)) (pair x y₂)).mp h2 with hb1 | hb2
          · exact (hno y₂ (hxa ▸ hb1)).elim
          · rw [mem_sing_iff] at hb2
            exact hy1y.trans ((ax_pair_inj hM x y₂ A y).mp hb2).2.symm
      · intro A' hA'F y' hA'y'
        rcases (mem_binUnion_iff hM m (sing hM (pair A y)) (pair A' y')).mp hA'y' with h1 | h2
        · exact hmCh A' hA'F y' h1
        · rw [mem_sing_iff] at h2
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM A' y' A y).mp h2
          exact hyA)
    have hsub : Sub m m' := fun z hz => (mem_binUnion_iff hM m (sing hM (pair A y)) z).mpr (Or.inl hz)
    have heq : m = m' := hmax m' hm'_mem hsub
    have hmem_m : Mem (pair A y) m := by
      rw [heq]; exact (mem_binUnion_iff hM m (sing hM (pair A y)) (pair A y)).mpr
        (Or.inr ((mem_sing_iff hM (pair A y) (pair A y)).mpr rfl))
    exact hno y hmem_m
  have hmFunc : FuncOn m F U := fun A hAF => by
    obtain ⟨y, hAy⟩ := htot A hAF
    exact ⟨y, (ax_union hM F y).mpr ⟨A, hAF, hmCh A hAF y hAy⟩, hAy,
      fun y' hAy' => hmF A y' y hAy' hAy⟩
  exact ⟨m, hmFunc, hmP0, fun A hAF => hmCh A hAF (val m A) (app_val_of_funcOn hmFunc hAF)⟩

lemma choice_fn (hM : M ⊨ ZFC) (A : M) :
    ∃ c : M, Mem c (funSpace hM (sdiff hM (pow A) (sing hM emp)) A) ∧
      ∀ S : M, Mem S (pow A) → S ≠ emp → Mem (val c S) S := by
  let F := sdiff hM (pow A) (sing hM emp)
  obtain ⟨g, hgF, hgSub, hgMem⟩ := axiom_of_choice hM F fun S hS => by
    have := ((mem_sdiff_iff hM (pow A) (sing hM emp) S).mp hS).2
    rwa [mem_sing_iff] at this
  refine ⟨g, (mem_funSpace_iff hM F A g).mpr ⟨?_, ?_⟩, fun S hSp hSne => ?_⟩
  · intro z hz
    obtain ⟨S, y, hSF, _, rfl⟩ := (mem_prod_iff hM F (union F) z).mp (hgSub z hz)
    have hSp : Sub S A := (ax_pow hM A S).mp ((mem_sdiff_iff hM (pow A) (sing hM emp) S).mp hSF).1
    have hval := val_eq_of_app hgF hSF hz
    have hyS : Mem y S := hval ▸ hgMem S hSF
    exact (pair_mem_prod_iff hM F A S y).mpr ⟨hSF, hSp y hyS⟩
  · intro S hSF
    have hSp : Sub S A := (ax_pow hM A S).mp ((mem_sdiff_iff hM (pow A) (sing hM emp) S).mp hSF).1
    obtain ⟨y, _, hy, hu⟩ := hgF S hSF
    have hyS : Mem y S := (val_eq_of_app hgF hSF hy) ▸ hgMem S hSF
    exact ⟨y, hSp y hyS, hy, hu⟩
  · have hSF : Mem S F := (mem_sdiff_iff hM (pow A) (sing hM emp) S).mpr
      ⟨hSp, by rwa [mem_sing_iff]⟩
    exact hgMem S hSF

end SetOps

end Erdos1170V2
