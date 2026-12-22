import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCCard

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Finite words below the second uncountable cardinal inside an arbitrary model M of ZFC.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Words1170
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Reusable formula embedding helper -/

def embedAt {k m : ℕ} (φ : L.BoundedFormula Empty k) (idx : Fin k → Fin m) :
    L.BoundedFormula Empty m :=
  substBound (fun i => .var (Sum.inr (idx i))) φ

def embedFm {k m : ℕ} (φ : L.BoundedFormula Empty k) (idx : Fin k → Fin m) : Fm :=
  fun r => if hr : m = r then hr ▸ embedAt φ idx else ⊥

lemma realize_embedAt {k m : ℕ} (φ : L.BoundedFormula Empty k) (idx : Fin k → Fin m)
    (xs : Fin m → M) :
    (embedAt φ idx).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i => xs (idx i)) := by
  exact realize_substBound (fun i => .var (Sum.inr (idx i))) φ xs

lemma realize_embedFm {k m : ℕ} (φ : L.BoundedFormula Empty k) (idx : Fin k → Fin m)
    (xs : Fin m → M) :
    (embedFm φ idx m).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i => xs (idx i)) := by
  simp only [embedFm, ↓reduceDIte, realize_embedAt]

/-! ### Reusable helpers: choice selector and pickLarge -/

/-- Given an L-definable relation φ(ps, i, x) with ∀ i ∈ I, ∃ x ∈ U, P i x,
    produce a set-function g : I → U satisfying ∀ i ∈ I, P i (val g i). -/
lemma choose_witness_fun (hM : M ⊨ ZFC) {n : ℕ} (I U : M)
    (φ : L.BoundedFormula Empty (n + 2)) (ps : Fin n → M) (P : M → M → Prop)
    (hφ : ∀ i x : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps i) x) ↔ P i x)
    (hex : ∀ i : M, Mem i I → ∃ x : M, Mem x U ∧ P i x) :
    ∃ g : M, FuncOn g I U ∧ ∀ i : M, Mem i I → P i (val g i) := by
  obtain ⟨ch, hch, hch_spec⟩ := choice_fn hM U
  have hch_f := ((mem_funSpace_iff hM _ U ch).mp hch).2
  let idxFib : Fin (n + 2) → Fin (n + 4) := fun j =>
    if h0 : j.1 < n then ⟨j.1, by omega⟩
    else if j.1 = n then ⟨n + 1, by omega⟩
    else ⟨n + 3, by omega⟩
  let fibFm : Fm :=
    allF fun x => iffF (memF (varT x) (varT (n + 2)))
      (andF (memF (varT x) (varT n)) (embedFm φ idxFib))
  let isFib (i T : M) : Prop := ∀ x : M, Mem x T ↔ Mem x U ∧ P i x
  obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM I (pow U) fibFm
    (Fin.snoc ps U) isFib
    (fun i T => by
      simp only [fibFm, realize_allF, realize_iffF, realize_andF, realize_memF, realize_embedFm,
        realize_varT_lt (show n < n + 4 by omega), realize_varT_lt (show n + 2 < n + 4 by omega),
        realize_varT_lt (show n + 3 < n + 4 by omega),
        snoc_lt _ _ (show n < n + 4 by omega) (show n < n + 3 by omega),
        snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
        snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
        snoc_lt _ _ (show n + 2 < n + 4 by omega) (show n + 2 < n + 3 by omega),
        snoc_eq]
      refine forall_congr' fun x => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
      let ys : Fin (n + 4) → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps U) i) T) x
      let ret : Fin (n + 2) → M := Fin.snoc (Fin.snoc ps i) x
      have harg : (fun j : Fin (n + 2) => ys (idxFib j)) = ret := by
        funext j; dsimp only [idxFib, ys, ret]; split_ifs with h0 h1
        · rw [snoc_lt _ _ (show j.1 < n + 4 by omega) (show j.1 < n + 3 by omega),
              snoc_lt _ _ (show j.1 < n + 3 by omega) (show j.1 < n + 2 by omega),
              snoc_lt _ _ (show j.1 < n + 2 by omega) (show j.1 < n + 1 by omega),
              snoc_lt _ _ (show j.1 < n + 1 by omega) h0,
              snoc_lt _ _ (show j.1 < n + 2 by omega) (show j.1 < n + 1 by omega),
              snoc_lt _ _ (show j.1 < n + 1 by omega) h0]
        · rw [snoc_lt _ _ (show n + 1 < n + 4 by omega) (show n + 1 < n + 3 by omega),
              snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega), snoc_eq,
              show j = ⟨n, by omega⟩ from Fin.ext h1,
              snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega), snoc_eq]
        · have hj2 : j.1 = n + 1 := by
            have := j.2; exact Nat.le_antisymm (Nat.le_of_lt_succ this)
              (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h0) (Ne.symm h1)))
          rw [snoc_eq, show j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext hj2, snoc_eq]
      exact (Iff.of_eq (congrArg (φ.Realize Empty.elim) harg)).trans (hφ i x))
    (fun i _ => by
      obtain ⟨T, hT⟩ := sep_Fm hM (fun k => if hk : n + 2 = k then hk ▸ φ else ⊥)
        (Fin.snoc ps i) U (P i)
        (fun x => by simp only [dif_pos rfl]; exact hφ i x)
      exact ⟨T, hT, fun T' hT' => ax_ext hM T' T fun x => (hT' x).trans (hT x).symm⟩)
    (fun _ T _ hT => (ax_pow hM U T).mpr fun x hx => ((hT x).mp hx).1)
  have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
  have hFne : ∀ i : M, Mem i I → val F i ≠ emp := fun i hi => by
    obtain ⟨x, hx, hpx⟩ := hex i hi
    exact fun he => ax_emptyset hM x (he ▸ (hFv i hi x).mpr ⟨hx, hpx⟩)
  let Fdom := sdiff hM (pow U) (sing hM emp)
  have hFto : FuncOn F I Fdom := fun i hi =>
    ⟨val F i, (mem_sdiff_iff hM _ _ _).mpr ⟨val_mem_cod hFf hi, by rw [mem_sing_iff]; exact hFne i hi⟩,
     app_val_of_funcOn hFf hi, fun y hy => (val_eq_of_app hFf hi hy).symm⟩
  obtain ⟨g, hg, hgv⟩ := comp_exists hM hFto hch_f
  have hgf := ((mem_funSpace_iff hM I U g).mp hg).2
  refine ⟨g, hgf, fun i hi => ?_⟩
  rw [hgv i hi]
  exact ((hFv i hi _).mp (hch_spec (val F i) (val_mem_cod hFf hi) (hFne i hi))).2

/-- Countable pigeonhole on nonsmall sets (port of WordConstruction.pickLarge). -/
lemma pickLarge (hM : M ⊨ ZFC) {ω₂ S I : M} (hSsub : Sub S ω₂) (hS : ¬ Small hM ω₂ S)
    (hI : Countable_M I)
    (φ : L.BoundedFormula Empty 3) (P : M → M → Prop)
    (hφ : ∀ a i : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![S] a) i) ↔ P a i)
    (hcov : ∀ a : M, Mem a S → ∃ i : M, Mem i I ∧ P a i) :
    ∃ i : M, Mem i I ∧ ∃ A : M, (∀ a : M, Mem a A ↔ Mem a S ∧ P a i) ∧ ¬ Small hM ω₂ A := by
  by_contra hno; push Not at hno
  let isFib (i A : M) : Prop := ∀ a : M, Mem a A ↔ Mem a S ∧ P a i
  let idxPick : Fin 3 → Fin 4 := ![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩]
  let fibFm : Fm :=
    allF fun a => iffF (memF (varT a) (varT 2))
      (andF (memF (varT a) (varT 0)) (embedFm φ idxPick))
  obtain ⟨Fam, hFam, hFv⟩ := mk_fun_of_graph hM I (pow ω₂) fibFm ![S] isFib
    (fun i A => by
      simp only [fibFm, realize_allF, realize_iffF, realize_andF, realize_memF, realize_embedFm,
        realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq]
      refine forall_congr' fun a => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
      let ys : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc ![S] i) A) a
      have heq : (fun j : Fin 3 => ys (idxPick j)) = Fin.snoc (Fin.snoc ![S] a) i := by
        funext j; fin_cases j <;> simp [ys, idxPick, snoc_lt, snoc_eq]
      exact (Iff.of_eq (congrArg (φ.Realize Empty.elim) heq)).trans (hφ a i))
    (fun i _ => by
      let idx3 : Fin 3 → Fin 3 := ![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
      obtain ⟨A, hA⟩ := sep_Fm hM (embedFm φ idx3) ![S, i] S (fun a => P a i)
        (fun a => by
          rw [realize_embedFm]
          let ys : Fin 3 → M := Fin.snoc ![S, i] a
          have heq : (fun j : Fin 3 => ys (idx3 j)) = Fin.snoc (Fin.snoc ![S] a) i := by
            funext j; fin_cases j <;> simp [ys, idx3, snoc_lt, snoc_eq]
          exact (Iff.of_eq (congrArg (φ.Realize Empty.elim) heq)).trans (hφ a i))
      exact ⟨A, hA, fun A' hA' => ax_ext hM A' A fun a => (hA' a).trans (hA a).symm⟩)
    (fun _ A _ hA => (ax_pow hM ω₂ A).mpr fun a ha => hSsub a ((hA a).mp ha).1)
  exact hS (smallCover hM hI ((mem_funSpace_iff hM _ _ Fam).mp hFam).2
    (fun i hi => hno i hi (val Fam i) (hFv i hi))
    (fun a ha => by obtain ⟨i, hi, hai⟩ := hcov a ha; exact ⟨i, hi, (hFv i hi a).mpr ⟨ha, hai⟩⟩))

/-! ### Reusable L-formulas for Words1170 -/

noncomputable def funcOnFm : L.BoundedFormula Empty 3 :=
  (allIn (varT 1) fun i => exIn (varT 2) fun x =>
    andF (app (varT 0) (varT i) (varT x))
      (allF fun y => impF (app (varT 0) (varT i) (varT y)) (eqF (varT y) (varT x)))) 3

lemma realize_funcOnFm (f d c : M) :
    funcOnFm.Realize Empty.elim ![f, d, c] ↔ FuncOn f d c := by
  exact realize_functionOn_var (M := M) (n := 3) (f := 0) (d := 1) (c := 2)
    (by omega) (by omega) (by omega) ![f, d, c]

noncomputable def injOnFm : L.BoundedFormula Empty 3 :=
  funcOnFm ⊓ (allIn (varT 1) fun i => allIn (varT 1) fun j => allIn (varT 2) fun y =>
    impF (andF (app (varT 0) (varT i) (varT y)) (app (varT 0) (varT j) (varT y)))
      (eqF (varT i) (varT j))) 3

lemma realize_injOnFm (f d c : M) :
    injOnFm.Realize Empty.elim ![f, d, c] ↔ InjOn_M f d c := by
  simp only [injOnFm, BoundedFormula.realize_inf, realize_funcOnFm, InjOn_M]
  refine and_congr_right fun _ => ?_
  simp [allIn,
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
    and_imp]

noncomputable def isCountableFm : L.BoundedFormula Empty 1 :=
  BoundedFormula.ex <|
    (allIn (varT 0) fun i => exIn omT fun x =>
      andF (app (varT 1) (varT i) (varT x))
        (allF fun y => impF (app (varT 1) (varT i) (varT y)) (eqF (varT y) (varT x)))) 2 ⊓
    (allIn (varT 0) fun i => allIn (varT 0) fun j => allIn omT fun y =>
      impF (andF (app (varT 1) (varT i) (varT y)) (app (varT 1) (varT j) (varT y)))
        (eqF (varT i) (varT j))) 2

lemma realize_isCountableFm (S : M) :
    isCountableFm.Realize Empty.elim ![S] ↔ Countable_M S := by
  simp only [isCountableFm, Countable_M, Injects, InjOn_M, FuncOn,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf]
  refine exists_congr fun f => and_congr ?_ ?_
  · simp [allIn, exIn,
      show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
      show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
      snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
      snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega)]
  · simp [allIn,
      show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
      show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
      snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
      snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      and_imp]

noncomputable def isThinFm : L.BoundedFormula Empty 2 :=
  (subsetF (varT 1) (varT 0)) 2 ⊓
  (allIn (varT 1) fun a => exF fun C =>
    andF (embedFm isCountableFm (![⟨3, by omega⟩] : Fin 1 → Fin 4))
      (allIn (varT 1) fun x => impF (memF (varT x) (varT a)) (memF (varT x) (varT C)))) 2

lemma realize_isThinFm (hM : M ⊨ ZFC) (ω₂ U : M) :
    isThinFm.Realize Empty.elim ![ω₂, U] ↔ Thin hM ω₂ U := by
  simp only [isThinFm, Thin, BoundedFormula.realize_inf, realize_subsetF_var (show (1:ℕ) < 2 by omega) (show (0:ℕ) < 2 by omega)]
  refine and_congr_right fun _ => ?_
  have hr : ((allIn (varT 1) fun a => exF fun C =>
      andF (embedFm isCountableFm (![⟨3, by omega⟩] : Fin 1 → Fin 4))
        (allIn (varT 1) fun x => impF (memF (varT x) (varT a)) (memF (varT x) (varT C)))) 2).Realize
      Empty.elim ![ω₂, U] ↔
      ∀ a : M, Mem a U → ∃ C : M, Countable_M C ∧ ∀ x : M, Mem x U → Mem x a → Mem x C := by
    simp only [allIn, exF, Nat.reduceAdd,
      realize_allF, realize_impF, realize_exF, realize_andF, realize_memF,
      BoundedFormula.realize_ex, realize_embedFm, realize_isCountableFm,
      realize_varT_lt (show (1:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 3 by omega),
      realize_varT_lt (show (1:ℕ) < 5 by omega), realize_varT_lt (show (2:ℕ) < 5 by omega),
      realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_eq, Matrix.cons_val_one, Matrix.head_cons]
    refine forall_congr' fun a => imp_congr_right fun _ => exists_congr fun C => ?_
    let ys : Fin 4 → M := Fin.snoc (Fin.snoc ![ω₂, U] a) C
    have heq : (fun i : Fin 1 => ys ((![⟨3, by omega⟩] : Fin 1 → Fin 4) i)) = ![C] := by
      funext j; fin_cases j; simp [ys, snoc_eq]
    exact and_congr (by change isCountableFm.Realize _ (fun i => ys _) ↔ _; rw [heq]; exact realize_isCountableFm C) Iff.rfl
  rw [hr]
  refine forall_congr' fun a => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨C, hC, hsub⟩
    exact countable_of_sub hM (fun x hx => hsub x ((mem_binInter_iff hM U a x).mp hx).1 ((mem_binInter_iff hM U a x).mp hx).2) hC
  · intro hC
    exact ⟨binInter hM U a, hC, fun x hx hxa => (mem_binInter_iff hM U a x).mpr ⟨hx, hxa⟩⟩

noncomputable def isSmallFm : L.BoundedFormula Empty 2 :=
  (exF fun U =>
    andF (allIn omT fun n => exIn (powT (varT 0)) fun un =>
            andF (app (varT 2) (varT n) (varT un))
              (andF (allF fun w => impF (app (varT 2) (varT n) (varT w)) (eqF (varT w) (varT un)))
                    (embedFm isThinFm (![⟨0, by omega⟩, ⟨4, by omega⟩] : Fin 2 → Fin 5))))
         (allIn (varT 1) fun a => exIn omT fun n => exF fun un =>
            andF (app (varT 2) (varT n) (varT un)) (memF (varT a) (varT un)))) 2

lemma realize_isSmallFm (hM : M ⊨ ZFC) (ω₂ S : M) :
    isSmallFm.Realize Empty.elim ![ω₂, S] ↔ Small hM ω₂ S := by
  simp only [isSmallFm, Small, exF, allIn, exIn, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_allF, realize_impF,
    realize_memF, realize_omT, realize_powT, realize_eqF, realize_app, realize_embedFm,
    realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
    realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
    realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (2:ℕ) < 5 by omega),
    realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
    realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
    realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
    snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
    snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
    snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
    snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hth_eq : ∀ U n un : M,
      (fun i : Fin 2 => (Fin.snoc (Fin.snoc (Fin.snoc ![ω₂, S] U) n) un : Fin 5 → M)
        ((![⟨0, by omega⟩, ⟨4, by omega⟩] : Fin 2 → Fin 5) i)) = ![ω₂, un] := by
    intro U n un; funext i; fin_cases i <;> simp [snoc_lt, snoc_eq]
  constructor
  · rintro ⟨U, hU1, hU2⟩
    have hfun : FuncOn U om (pow ω₂) := fun n hn => by
      obtain ⟨un, hun, happ, huniq, _⟩ := hU1 n hn
      exact ⟨un, hun, happ, huniq⟩
    refine ⟨U, hfun, fun n hn => ?_, fun a ha => ?_⟩
    · obtain ⟨un, _, happ, _, hthin⟩ := hU1 n hn
      have hthin' : Thin hM ω₂ un :=
        (realize_isThinFm hM ω₂ un).mp (by rwa [hth_eq U n un] at hthin)
      have hv : un = val U n := (val_eq_of_app hfun hn happ).symm
      rwa [← hv]
    · obtain ⟨n, hn, un, happ, haun⟩ := hU2 a ha
      have hv : un = val U n := (val_eq_of_app hfun hn happ).symm
      exact ⟨n, hn, hv ▸ haun⟩
  · rintro ⟨U, hUf, hthin, hcov⟩
    refine ⟨U, fun n hn => ?_, fun a ha => ?_⟩
    · refine ⟨val U n, val_mem_cod hUf hn, app_val_of_funcOn hUf hn,
        fun w hw => (val_eq_of_app hUf hn hw).symm, ?_⟩
      rw [hth_eq U n (val U n)]; exact (realize_isThinFm hM ω₂ (val U n)).mpr (hthin n hn)
    · obtain ⟨n, hn, han⟩ := hcov a ha
      exact ⟨n, hn, val U n, app_val_of_funcOn hUf hn, han⟩

/-- 2-step application formula: val (val W t) a = w (given W, t, a, w at 0, 1, 2, 3). -/
noncomputable def val2EqFm : L.BoundedFormula Empty 4 :=
  (exF fun wt => andF (app (varT 0) (varT 1) (varT wt)) (app (varT wt) (varT 2) (varT 3))) 4

lemma realize_val2EqFm (W t a w : M) :
    val2EqFm.Realize Empty.elim ![W, t, a, w] ↔ ∃ wt : M, App W t wt ∧ App wt a w := by
  simp [val2EqFm, exF,
    show (0:ℕ) < 5 by omega, show (1:ℕ) < 5 by omega, show (2:ℕ) < 5 by omega,
    show (3:ℕ) < 5 by omega, show (4:ℕ) < 5 by omega,
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega)]

lemma val2_iff_eq {hM : M ⊨ ZFC} {C W dom₁ dom₂ t a w : M} (hW : FuncOn W dom₁ (funSpace hM dom₂ C))
    (ht : Mem t dom₁) (ha : Mem a dom₂) :
    (∃ wt : M, App W t wt ∧ App wt a w) ↔ w = val (val W t) a := by
  have hwt := ((mem_funSpace_iff hM dom₂ C (val W t)).mp (val_mem_cod hW ht)).2
  constructor
  · rintro ⟨wt, h1, h2⟩
    have : wt = val W t := (val_eq_of_app hW ht h1).symm
    subst this; exact (val_eq_of_app hwt ha h2).symm
  · rintro rfl
    exact ⟨val W t, app_val_of_funcOn hW ht, app_val_of_funcOn hwt ha⟩

/-- Word membership formula: v ∈ w (with v at 0, w at 1). -/
noncomputable def isWmemFm : L.BoundedFormula Empty 2 :=
  (exF fun n => exF fun f => andF (eqF (varT 1) (pairT (varT n) (varT f)))
    (exIn (varT n) fun k => app (varT f) (varT k) (varT 0))) 2

lemma realize_isWmemFm (hM : M ⊨ ZFC) {A v w : M} (hw : Mem w (wordsSet hM A)) :
    isWmemFm.Realize Empty.elim ![v, w] ↔ wmem hM (A := A) v w := by
  simp only [isWmemFm, exF, exIn, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_eqF, realize_pairT,
    realize_memF, realize_app,
    realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
    realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
    realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
    realize_varT_lt (show (4:ℕ) < 5 by omega),
    snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
    snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
    snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
    snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hwi := isWord_of_mem hM hw
  have hv0 : (![v, w] : Fin 2 → M) ⟨0, by omega⟩ = v := rfl
  have hv1 : (![v, w] : Fin 2 → M) ⟨1, by omega⟩ = w := rfl
  simp only [hv0, hv1]
  constructor
  · rintro ⟨n, f, he, k, hk, hfk⟩
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans he)
    exact ⟨k, hk, val_eq_of_app ((mem_funSpace_iff hM _ _ _).mp hwi.2.1).2 hk hfk⟩
  · rintro ⟨k, hk, hkv⟩
    refine ⟨wlen hM (A := A) w, wfn hM (A := A) w, hwi.2.2, k, hk, ?_⟩
    rw [← hkv]; exact app_val_of_funcOn ((mem_funSpace_iff hM _ _ _).mp hwi.2.1).2 hk

/-- Existence of the graph of addition on ω × ω. -/
lemma omAddGraph_exists (hM : M ⊨ ZFC) :
    ∃ addG : M, FuncOn addG (prod hM om om) om ∧
      ∀ a b : M, Mem a om → Mem b om → val addG (pair a b) = omAdd hM a b := by
  obtain ⟨ψ, hψ⟩ := omAdd_def_Fm hM
  let isAddFm : L.BoundedFormula Empty 3 :=
    (exIn omT fun a => exIn omT fun b =>
      andF (eqF (varT 1) (pairT (varT a) (varT b)))
        (embedFm (ψ 4) (![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩] : Fin 4 → Fin 5))) 3
  let P (z c : M) : Prop := ∃ a b : M, Mem a om ∧ Mem b om ∧ z = pair a b ∧ c = omAdd hM a b
  obtain ⟨addG, haddG, hval⟩ := mk_fun_of_graph hM (prod hM om om) om
    (fun k => if hk : 3 = k then hk ▸ isAddFm else ⊥) ![succFun hM] P
    (fun z c => by
      simp only [dif_pos rfl, isAddFm, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_exF, realize_andF, realize_memF, realize_omT,
        realize_eqF, realize_pairT, realize_embedFm,
        realize_varT_lt (show (1:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
        realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_eq, P]
      refine exists_congr fun a => ?_
      have hz1 : (Fin.snoc (Fin.snoc ![succFun hM] z) c : Fin 3 → M) ⟨1, by omega⟩ = z := by
        rw [snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq]
      rw [hz1]
      have harg : ∀ b : M,
          (fun j : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] z) c) a) b : Fin 5 → M)
            ((![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩] : Fin 4 → Fin 5) j)) =
          Fin.snoc (Fin.snoc (Fin.snoc ![succFun hM] a) b) c := by
        intro b; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      constructor
      · rintro ⟨ha, b, hb, hz, hp⟩
        exact ⟨b, ha, hb, hz, (hψ a b c ha hb).mp (by rwa [harg b] at hp)⟩
      · rintro ⟨b, ha, hb, hz, hp⟩
        exact ⟨ha, b, hb, hz, by rw [harg b]; exact (hψ a b c ha hb).mpr hp⟩)
    (fun z hz => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM om om z).mp hz
      refine ⟨omAdd hM a b, ⟨a, b, ha, hb, rfl, rfl⟩, fun c ⟨a', b', _, _, he, hc⟩ => ?_⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      exact hc)
    (fun _ c _ ⟨a, b, ha, hb, _, hc⟩ => hc ▸ omAdd_mem hM ha hb)
  have hf := ((mem_funSpace_iff hM _ _ addG).mp haddG).2
  refine ⟨addG, hf, fun a b ha hb => ?_⟩
  obtain ⟨a', b', _, _, he, hc⟩ := hval (pair a b) ((pair_mem_prod_iff hM om om a b).mpr ⟨ha, hb⟩)
  obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
  exact hc

/-- Word append formula: w = p ++ u (parameters: addG at 0, p at 1, u at 2, w at 3). -/
noncomputable def isAppendFm : L.BoundedFormula Empty 4 :=
  (exF fun np => exF fun fp => exF fun nu => exF fun fu => exF fun nw => exF fun fw =>
    andF (eqF (varT 1) (pairT (varT np) (varT fp)))
    (andF (eqF (varT 2) (pairT (varT nu) (varT fu)))
    (andF (eqF (varT 3) (pairT (varT nw) (varT fw)))
    (andF (app (varT 0) (pairT (varT np) (varT nu)) (varT nw))
    (andF (allIn (varT np) fun i => allF fun x =>
            impF (app (varT fp) (varT i) (varT x)) (app (varT fw) (varT i) (varT x)))
          (allIn (varT nu) fun j => allF fun x =>
            impF (app (varT fu) (varT j) (varT x))
              (exF fun m => andF (app (varT 0) (pairT (varT np) (varT j)) (varT m))
                (app (varT fw) (varT m) (varT x))))))))) 4

lemma realize_isAppendFm (hM : M ⊨ ZFC) {A addG p u w : M}
    (hadd : ∀ a b : M, Mem a om → Mem b om → val addG (pair a b) = omAdd hM a b)
    (haddF : FuncOn addG (prod hM om om) om)
    (hp : Mem p (wordsSet hM A)) (hu : Mem u (wordsSet hM A)) (hw : Mem w (wordsSet hM A)) :
    isAppendFm.Realize Empty.elim ![addG, p, u, w] ↔ w = appendWord hM (A := A) p u := by
  have hpi := isWord_of_mem hM hp
  have hui := isWord_of_mem hM hu
  have hwi := isWord_of_mem hM hw
  have hp_f := ((mem_funSpace_iff hM _ _ _).mp hpi.2.1).2
  have hu_f := ((mem_funSpace_iff hM _ _ _).mp hui.2.1).2
  have hw_f := ((mem_funSpace_iff hM _ _ _).mp hwi.2.1).2
  have hiff : isAppendFm.Realize Empty.elim ![addG, p, u, w] ↔
      ∃ np fp nu fu nw fw : M,
        p = pair np fp ∧ u = pair nu fu ∧ w = pair nw fw ∧
        App addG (pair np nu) nw ∧
        (∀ i : M, Mem i np → ∀ x : M, App fp i x → App fw i x) ∧
        (∀ j : M, Mem j nu → ∀ x : M, App fu j x →
          ∃ m : M, App addG (pair np j) m ∧ App fw m x) := by
    simp only [isAppendFm, exF, allIn, Nat.reduceAdd,
      BoundedFormula.realize_ex, realize_andF, realize_eqF, realize_pairT,
      realize_app, realize_allF, realize_impF, realize_memF,
      realize_varT_lt (show (0:ℕ) < 13 by omega), realize_varT_lt (show (1:ℕ) < 10 by omega),
      realize_varT_lt (show (2:ℕ) < 10 by omega), realize_varT_lt (show (3:ℕ) < 10 by omega),
      realize_varT_lt (show (4:ℕ) < 13 by omega), realize_varT_lt (show (5:ℕ) < 12 by omega),
      realize_varT_lt (show (6:ℕ) < 12 by omega), realize_varT_lt (show (7:ℕ) < 12 by omega),
      realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 13 by omega),
      realize_varT_lt (show (10:ℕ) < 13 by omega), realize_varT_lt (show (11:ℕ) < 13 by omega),
      realize_varT_lt (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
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
      snoc_lt _ _ (show (0:ℕ) < 13 by omega) (show (0:ℕ) < 12 by omega),
      snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega),
      snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
      snoc_lt _ _ (show (4:ℕ) < 13 by omega) (show (4:ℕ) < 12 by omega),
      snoc_lt _ _ (show (4:ℕ) < 12 by omega) (show (4:ℕ) < 11 by omega),
      snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
      snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
      snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
      snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
      snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
      snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
      snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
      snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_eq]
    have h0 : (![addG, p, u, w] : Fin 4 → M) ⟨0, by omega⟩ = addG := rfl
    have h1 : (![addG, p, u, w] : Fin 4 → M) ⟨1, by omega⟩ = p := rfl
    have h2 : (![addG, p, u, w] : Fin 4 → M) ⟨2, by omega⟩ = u := rfl
    have h3 : (![addG, p, u, w] : Fin 4 → M) ⟨3, by omega⟩ = w := rfl
    simp only [h0, h1, h2, h3, realize_app,
      realize_varT_lt (show (0:ℕ) < 10 by omega),
      realize_varT_lt (show (4:ℕ) < 10 by omega), realize_varT_lt (show (5:ℕ) < 10 by omega),
      realize_varT_lt (show (6:ℕ) < 10 by omega), realize_varT_lt (show (7:ℕ) < 10 by omega),
      realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
      snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
      snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_eq]
    simp [snoc_lt, snoc_eq]
  rw [hiff]
  set np := wlen hM (A := A) p
  set nu := wlen hM (A := A) u
  set nw := wlen hM (A := A) w
  have hap := appendWord_mem hM hp hu
  have hap_f := ((mem_funSpace_iff hM _ _ _).mp (isWord_of_mem hM hap).2.1).2
  have hlen_ap := wlen_append hM hp hu
  constructor
  · rintro ⟨np', fp', nu', fu', nw', fw', hep, heu, hew, hlen, hL, hR⟩
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hpi.2.2.symm.trans hep)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hui.2.2.symm.trans heu)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans hew)
    have hnw_eq : nw = omAdd hM np nu :=
      ((val_eq_of_app haddF ((pair_mem_prod_iff hM om om np nu).mpr ⟨hpi.1, hui.1⟩) hlen).symm).trans
        (hadd np nu hpi.1 hui.1)
    apply word_eq_of_mem hM hw hap (hnw_eq.trans hlen_ap.symm)
    intro i hi
    change Mem i nw at hi
    rw [hnw_eq] at hi
    rcases ord_trichotomy (om_isOrd hM) (ord_trans (om_isOrd hM) (omAdd_mem hM hpi.1 hui.1) i hi) hpi.1 with rfl | hlt | hgt
    · have hnu0 : Mem emp nu := by
        by_contra hne
        have : nu = emp := by
          rcases om_zero_or_succ hM hui.1 with he | ⟨q, hq, hsu⟩
          · exact he
          · refine (hne ?_).elim
            rw [hsu]
            rcases ord_trichotomy_all hM (ord_emp hM) (ord_mem_isOrd hM (om_isOrd hM) (om_succ_mem hM hq)) with he' | hl | hg
            · exact (succ_ne_emp hM q he'.symm).elim
            · exact hl
            · exact (ax_emptyset hM _ hg).elim
        rw [this, omAdd_zero hM hpi.1] at hi
        exact not_mem_self hM np hi
      obtain ⟨m, hm, hfm⟩ := hR emp hnu0 (val (wfn hM (A := A) u) emp) (app_val_of_funcOn hu_f hnu0)
      have hmj : m = np :=
        ((val_eq_of_app haddF ((pair_mem_prod_iff hM om om np emp).mpr ⟨hpi.1, om_zero hM⟩) hm).symm).trans
          ((hadd np emp hpi.1 (om_zero hM)).trans (omAdd_zero hM hpi.1))
      rw [hmj] at hfm
      have h1 := (val_eq_of_app hw_f (hnw_eq.symm ▸ hi) hfm).symm
      have h2 := wfn_append_right hM hp hu hnu0
      rw [omAdd_zero hM hpi.1] at h2
      exact h1.symm.trans h2.symm
    · have h1 := (val_eq_of_app hw_f (hnw_eq.symm ▸ hi)
        (hL i hlt _ (app_val_of_funcOn hp_f hlt))).symm
      exact h1.symm.trans (wfn_append_left hM hp hu hlt).symm
    · have hi_om := ord_trans (om_isOrd hM) (omAdd_mem hM hpi.1 hui.1) i hi
      obtain ⟨j, hj, hij⟩ := omAdd_exists_of_le hM hpi.1 hi_om (Or.inr hgt)
      have hjnu : Mem j nu := by
        rcases ord_trichotomy (om_isOrd hM) hj hui.1 with rfl | hlt | hgt'
        · rw [hij] at hi; exact (not_mem_self hM _ hi).elim
        · exact hlt
        · have := omAdd_mono_right hM hpi.1 hui.1 hj hgt'
          rw [hij] at this
          exact (not_mem_two_cycle hM _ _ ⟨hi, this⟩).elim
      obtain ⟨m, hm, hfm⟩ := hR j hjnu _ (app_val_of_funcOn hu_f hjnu)
      have hmi : m = i :=
        ((val_eq_of_app haddF ((pair_mem_prod_iff hM om om np j).mpr ⟨hpi.1, hj⟩) hm).symm).trans
          ((hadd np j hpi.1 hj).trans hij)
      rw [hmi] at hfm
      have h1 := (val_eq_of_app hw_f (hnw_eq.symm ▸ hi) hfm).symm
      have h2 := wfn_append_right hM hp hu hjnu
      rw [hij] at h2
      exact h1.symm.trans h2.symm
  · rintro rfl
    refine ⟨np, wfn hM (A := A) p, nu, wfn hM (A := A) u,
      wlen hM (A := A) (appendWord hM (A := A) p u),
      wfn hM (A := A) (appendWord hM (A := A) p u),
      hpi.2.2, hui.2.2, (isWord_of_mem hM hap).2.2, ?_, ?_, ?_⟩
    · rw [hlen_ap, ← hadd np nu hpi.1 hui.1]
      exact app_val_of_funcOn haddF ((pair_mem_prod_iff hM om om np nu).mpr ⟨hpi.1, hui.1⟩)
    · intro i hi x hx
      have hxv : x = val (wfn hM (A := A) p) i := (val_eq_of_app hp_f hi hx).symm
      rw [hxv, ← wfn_append_left hM hp hu hi]
      exact app_val_of_funcOn hap_f (hlen_ap.symm ▸ omAdd_le_left hM hpi.1 hui.1 i hi)
    · intro j hj x hx
      have hj_om := ord_trans (om_isOrd hM) hui.1 j hj
      have hxv : x = val (wfn hM (A := A) u) j := (val_eq_of_app hu_f hj hx).symm
      refine ⟨omAdd hM np j, ?_, ?_⟩
      · rw [← hadd np j hpi.1 hj_om]
        exact app_val_of_funcOn haddF ((pair_mem_prod_iff hM om om np j).mpr ⟨hpi.1, hj_om⟩)
      · rw [hxv, ← wfn_append_right hM hp hu hj]
        exact app_val_of_funcOn hap_f
          (by rw [hlen_ap]; exact omAdd_mono_right hM hpi.1 hj_om hui.1 hj)

/-! ### Numbering predecessors (key) and selecting pivots -/

lemma key_family_exists (hM : M ⊨ ZFC) {ω₁ ω₂ : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂) :
    ∃ K : M, FuncOn K ω₂ (pow (prod hM ω₂ ω₁)) ∧
      ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁ := by
  let isInjFm : L.BoundedFormula Empty 3 :=
    embedAt injOnFm (![⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 3)
  refine choose_witness_fun hM ω₂ (pow (prod hM ω₂ ω₁)) isInjFm ![ω₁]
    (fun t f => InjOn_M f t ω₁) ?_ ?_
  · intro t f
    rw [realize_embedAt]
    let ys : Fin 3 → M := Fin.snoc (Fin.snoc ![ω₁] t) f
    have harg : (fun j : Fin 3 => ys
          ((![⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 3) j)) =
        ![f, t, ω₁] := by
      funext j; fin_cases j <;> simp [ys, snoc_lt, snoc_eq]
    exact (Iff.of_eq (congrArg (injOnFm.Realize Empty.elim) harg)).trans (realize_injOnFm f t ω₁)
  · intro t ht
    obtain ⟨f, hf⟩ := hω₂.2.2 t ht
    obtain ⟨hfm, happ_iff, _⟩ := restrict_to_funSpace hM hf.1
    let f' := binInter hM f (prod hM t ω₁)
    refine ⟨f', (ax_pow hM _ f').mpr fun z hz => ?_, ?_⟩
    · obtain ⟨a, y, ha, hy, rfl⟩ := (mem_prod_iff hM t ω₁ z).mp ((mem_binInter_iff hM _ _ z).mp hz).2
      exact (pair_mem_prod_iff hM ω₂ ω₁ a y).mpr ⟨ord_trans hω₂.1 ht a ha, hy⟩
    · refine ⟨((mem_funSpace_iff hM t ω₁ f').mp hfm).2, fun i hi j hj y hy h1 h2 => ?_⟩
      exact hf.2 i hi j hj y hy ((happ_iff i y hi).mp h1) ((happ_iff j y hj).mp h2)

/-- Pivot relation: d ∈ t, a ≤ d, and ∀ d' ∈ t, a ≤ d' → key_t(d) ≤ key_t(d'). -/
def IsPivot (K t a d : M) : Prop :=
  Mem d t ∧ (a = d ∨ Mem a d) ∧
  ∀ d' : M, Mem d' t → (a = d' ∨ Mem a d') →
    val (val K t) d = val (val K t) d' ∨ Mem (val (val K t) d) (val (val K t) d')

/-- Formula for IsPivot (K at 0, t at 1, a at 2, d at 3). -/
noncomputable def isPivotFm : L.BoundedFormula Empty 4 :=
  (andF (memF (varT 3) (varT 1))
  (andF (orF (eqF (varT 2) (varT 3)) (memF (varT 2) (varT 3)))
    (allIn (varT 1) fun d' =>
      impF (orF (eqF (varT 2) (varT d')) (memF (varT 2) (varT d')))
        (exF fun kt => andF (app (varT 0) (varT 1) (varT kt))
          (exF fun kd => exF fun kd' =>
            andF (app (varT kt) (varT 3) (varT kd))
              (andF (app (varT kt) (varT d') (varT kd'))
                (orF (eqF (varT kd) (varT kd')) (memF (varT kd) (varT kd'))))))))) 4

lemma realize_isPivotFm (hM : M ⊨ ZFC) {K ω₁ ω₂ t a d : M}
    (hK : FuncOn K ω₂ (pow (prod hM ω₂ ω₁)))
    (hKi : ∀ s : M, Mem s ω₂ → InjOn_M (val K s) s ω₁)
    (ht : Mem t ω₂) :
    isPivotFm.Realize Empty.elim ![K, t, a, d] ↔ IsPivot K t a d := by
  have hiff : isPivotFm.Realize Empty.elim ![K, t, a, d] ↔
      Mem d t ∧ (a = d ∨ Mem a d) ∧
      ∀ d' : M, Mem d' t → (a = d' ∨ Mem a d') →
        ∃ kt : M, App K t kt ∧ ∃ kd kd' : M,
          App kt d kd ∧ App kt d' kd' ∧ (kd = kd' ∨ Mem kd kd') := by
    simp [isPivotFm, allIn, exF,
      show (0:ℕ) < 8 by omega, show (1:ℕ) < 8 by omega, show (2:ℕ) < 8 by omega,
      show (3:ℕ) < 8 by omega, show (4:ℕ) < 8 by omega, show (5:ℕ) < 8 by omega,
      show (6:ℕ) < 8 by omega, show (7:ℕ) < 8 by omega,
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega)]
  rw [hiff, IsPivot]
  refine and_congr_right fun hdt => and_congr_right fun _ =>
    forall_congr' fun d' => imp_congr_right fun hd't => imp_congr_right fun _ => ?_
  have hktf := (hKi t ht).1
  constructor
  · rintro ⟨kt, hkt, kd, kd', h1, h2, hle⟩
    have : kt = val K t := (val_eq_of_app hK ht hkt).symm; subst this
    have e1 : kd = val (val K t) d := (val_eq_of_app hktf hdt h1).symm
    have e2 : kd' = val (val K t) d' := (val_eq_of_app hktf hd't h2).symm
    rwa [← e1, ← e2]
  · intro hle
    exact ⟨val K t, app_val_of_funcOn hK ht, val (val K t) d, val (val K t) d',
      app_val_of_funcOn hktf hdt, app_val_of_funcOn hktf hd't, hle⟩

lemma pivot_exists_unique (hM : M ⊨ ZFC) {K ω₁ ω₂ t a : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ s : M, Mem s ω₂ → InjOn_M (val K s) s ω₁)
    (ht : Mem t ω₂) (ha : Mem a t) :
    ∃! d : M, IsPivot K t a d := by
  have hktf := (hKi t ht).1
  let B := sdiff hM t a
  have hBsub : Sub B t := fun z hz => ((mem_sdiff_iff hM t a z).mp hz).1
  obtain ⟨S, hS⟩ := image_exists hM hktf B hBsub
  have hSsub : Sub S ω₁ := fun y hy => by
    obtain ⟨d, hd, rfl⟩ := (hS y).mp hy
    exact val_mem_cod hktf (hBsub d hd)
  have hSne : S ≠ emp := by
    have haB : Mem a B := (mem_sdiff_iff hM t a a).mpr ⟨ha, not_mem_self hM a⟩
    exact fun h => ax_emptyset hM _ (h ▸ (hS _).mpr ⟨a, haB, rfl⟩)
  obtain ⟨m, hmS, hmin⟩ := ord_min hM hω₁.1 hSsub hSne
  obtain ⟨d, hdB, hdm⟩ := (hS m).mp hmS
  have hdt : Mem d t := hBsub d hdB
  have hnad : ¬ Mem d a := ((mem_sdiff_iff hM t a d).mp hdB).2
  have ht_ord := ord_mem_isOrd hM hω₂.1 ht
  have had : a = d ∨ Mem a d := by
    rcases ord_trichotomy ht_ord ha hdt with rfl | hlt | hgt
    · exact Or.inl rfl
    · exact Or.inr hlt
    · exact (hnad hgt).elim
  have hd_piv : IsPivot K t a d := ⟨hdt, had, fun d' hd't had' => by
    have hd'B : Mem d' B := (mem_sdiff_iff hM t a d').mpr ⟨hd't, by
      rcases had' with rfl | hlt
      · exact not_mem_self hM a
      · exact fun h => not_mem_two_cycle hM a d' ⟨hlt, h⟩⟩
    have hmem : Mem (val (val K t) d') S := (hS _).mpr ⟨d', hd'B, rfl⟩
    have hnm := hmin _ hmem
    rcases ord_trichotomy hω₁.1 (val_mem_cod hktf hdt) (val_mem_cod hktf hd't) with he | hlt | hgt
    · exact Or.inl he
    · exact Or.inr hlt
    · rw [hdm] at hgt; exact (hnm hgt).elim⟩
  refine ⟨d, hd_piv, fun d' hd' => ?_⟩
  have h1 := hd_piv.2.2 d' hd'.1 hd'.2.1
  have h2 := hd'.2.2 d hd_piv.1 hd_piv.2.1
  have heq : val (val K t) d = val (val K t) d' := by
    rcases h1 with e | h1
    · exact e
    · rcases h2 with e | h2
      · exact e.symm
      · exact (not_mem_two_cycle hM _ _ ⟨h1, h2⟩).elim
  exact (hKi t ht).2 d' hd'.1 d hd_piv.1 (val (val K t) d) (val_mem_cod hktf hdt)
    (heq ▸ app_val_of_funcOn hktf hd'.1) (app_val_of_funcOn hktf hdt)

lemma pivot_mono (hM : M ⊨ ZFC) {K ω₁ ω₂ t a r da dr : M}
    (hω₂ : IsHartogs ω₁ ω₂) (hKi : ∀ s : M, Mem s ω₂ → InjOn_M (val K s) s ω₁)
    (ht : Mem t ω₂) (har : a = r ∨ Mem a r)
    (hda : IsPivot K t a da) (hdr : IsPivot K t r dr) :
    val (val K t) da = val (val K t) dr ∨ Mem (val (val K t) da) (val (val K t) dr) := by
  have ht_ord := ord_mem_isOrd hM hω₂.1 ht
  have hadr : a = dr ∨ Mem a dr := by
    rcases har with rfl | h1
    · exact hdr.2.1
    · rcases hdr.2.1 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (ord_trans (ord_mem_isOrd hM ht_ord hdr.1) h2 a h1)
  exact hda.2.2 dr hdr.1 hadr

lemma pivot_stable (hM : M ⊨ ZFC) {K ω₁ ω₂ t a r da dr : M}
    (hω₂ : IsHartogs ω₁ ω₂)
    (hKi : ∀ s : M, Mem s ω₂ → InjOn_M (val K s) s ω₁)
    (ht : Mem t ω₂) (har : a = r ∨ Mem a r) (hrd : r = da ∨ Mem r da)
    (hda : IsPivot K t a da) (hdr : IsPivot K t r dr) : dr = da := by
  have h1 := pivot_mono hM hω₂ hKi ht har hda hdr
  have h2 := hdr.2.2 da hda.1 hrd
  have heq : val (val K t) dr = val (val K t) da := by
    rcases h1 with e | h1
    · exact e.symm
    · rcases h2 with e | h2
      · exact e
      · exact (not_mem_two_cycle hM _ _ ⟨h1, h2⟩).elim
  have hktf := (hKi t ht).1
  exact (hKi t ht).2 dr hdr.1 da hda.1 (val (val K t) da) (val_mem_cod hktf hda.1)
    (heq ▸ app_val_of_funcOn hktf hdr.1) (app_val_of_funcOn hktf hda.1)

/-! ### Transfinite recursion constructing word : ω₂ → (ω₂ → wordsSet ω₁) -/

lemma snocWord_eq_append_sing (hM : M ⊨ ZFC) {A w c : M}
    (hw : Mem w (wordsSet hM A)) (hc : Mem c A) :
    snocWord hM (A := A) w c = appendWord hM (A := A) w (snocWord hM (A := A) empWord c) := by
  have hs := snocWord_mem hM hw hc
  have h1 := snocWord_mem hM (empWord_mem hM A) hc
  have hap := appendWord_mem hM hw h1
  have hl1 : wlen hM (A := A) (snocWord hM (A := A) empWord c) = one_M := by
    rw [wlen_snoc hM (empWord_mem hM A) hc, wlen_emp hM A, one_M_eq_succ_emp hM]
  have hlen : wlen hM (A := A) (snocWord hM (A := A) w c) =
      wlen hM (A := A) (appendWord hM (A := A) w (snocWord hM (A := A) empWord c)) := by
    rw [wlen_snoc hM hw hc, wlen_append hM hw h1, hl1, one_M_eq_succ_emp hM,
      omAdd_succ hM (isWord_of_mem hM hw).1 (om_zero hM), omAdd_zero hM (isWord_of_mem hM hw).1]
  apply word_eq_of_mem hM hs hap hlen
  intro i hi
  rw [wlen_snoc hM hw hc] at hi
  rcases (mem_succ_iff hM _ i).mp hi with hlt | rfl
  · rw [wfn_snoc_lt hM hw hc hlt, wfn_append_left hM hw h1 hlt]
  · rw [wfn_snoc_last hM hw hc]
    have h01 : Mem emp (wlen hM (A := A) (snocWord hM (A := A) empWord c)) := by
      rw [hl1, one_M_eq_succ_emp hM]; exact (mem_succ_iff hM emp emp).mpr (Or.inr rfl)
    have hr := wfn_append_right hM hw h1 h01
    rw [omAdd_zero hM (isWord_of_mem hM hw).1] at hr
    rw [hr, show emp = wlen hM (A := A) empWord from (wlen_emp hM A).symm]
    exact (wfn_snoc_last hM (empWord_mem hM A) hc).symm

/-- Formula stating w = snocWord w0 c (with w0 at 0, c at 1, w at 2). -/
noncomputable def isSnocFm : L.BoundedFormula Empty 3 :=
  (exF fun n => exF fun f => exF fun m => exF fun f' =>
    andF (eqF (varT 0) (pairT (varT n) (varT f)))
    (andF (allF fun z => iffF (memF (varT z) (varT m)) (orF (memF (varT z) (varT n)) (eqF (varT z) (varT n))))
    (andF (eqF (varT 2) (pairT (varT m) (varT f')))
          (allF fun z => iffF (memF (varT z) (varT f'))
            (orF (memF (varT z) (varT f)) (eqF (varT z) (pairT (varT n) (varT 1)))))))) 3

lemma realize_isSnocFm (hM : M ⊨ ZFC) {A w0 c w : M}
    (hw0 : Mem w0 (wordsSet hM A)) (hc : Mem c A) :
    isSnocFm.Realize Empty.elim ![w0, c, w] ↔ w = snocWord hM (A := A) w0 c := by
  have hiff : isSnocFm.Realize Empty.elim ![w0, c, w] ↔
      ∃ n f m f' : M,
        w0 = pair n f ∧ (∀ z : M, Mem z m ↔ Mem z n ∨ z = n) ∧
        w = pair m f' ∧ (∀ z : M, Mem z f' ↔ Mem z f ∨ z = pair n c) := by
    simp [isSnocFm, exF,
      show (0:ℕ) < 8 by omega, show (1:ℕ) < 8 by omega, show (2:ℕ) < 8 by omega,
      show (3:ℕ) < 8 by omega, show (4:ℕ) < 8 by omega, show (5:ℕ) < 8 by omega,
      show (6:ℕ) < 8 by omega, show (7:ℕ) < 8 by omega,
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega)]
  rw [hiff]
  have hwi := isWord_of_mem hM hw0
  constructor
  · rintro ⟨n, f, m, f', hw0e, hm, hwe, hf'⟩
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans hw0e)
    have hme : m = succ hM (wlen hM (A := A) w0) :=
      ax_ext hM m _ fun z => (hm z).trans (mem_succ_iff hM _ z).symm
    have hfe : f' = binUnion hM (wfn hM (A := A) w0) (sing hM (pair (wlen hM (A := A) w0) c)) :=
      ax_ext hM f' _ fun z => (hf' z).trans (by rw [mem_binUnion_iff, mem_sing_iff])
    rw [hwe, hme, hfe]; rfl
  · rintro rfl
    refine ⟨wlen hM (A := A) w0, wfn hM (A := A) w0, succ hM (wlen hM (A := A) w0),
      binUnion hM (wfn hM (A := A) w0) (sing hM (pair (wlen hM (A := A) w0) c)),
      hwi.2.2, mem_succ_iff hM _, rfl, fun z => by rw [mem_binUnion_iff, mem_sing_iff]⟩

/-- Construct the word family W : ω₂ → funSpace ω₂ (wordsSet ω₁) by transfinite recursion. -/
lemma word_exists (hM : M ⊨ ZFC) {ω₁ ω₂ K : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hK : FuncOn K ω₂ (pow (prod hM ω₂ ω₁)))
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁) :
    ∃ W : M, FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)) ∧
      (∀ t a : M, Mem t ω₂ → Mem a ω₂ → ¬ Mem a t → val (val W t) a = empWord) ∧
      (∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
        val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d)) := by
  let words := wordsSet hM ω₁
  let cod := funSpace hM ω₂ words
  -- Entry formula at (K, ω₂, words, t, prev, wt, a, w):
  -- if a ∉ t, then w = empWord;
  -- if a ∈ t, take pivot d and wd with App prev d wd; if FuncOn wd ω₂ words take w = snocWord (val wd a) (key_t d), else empWord.
  let entrySafeFm : L.BoundedFormula Empty 8 :=
    (orF (andF (notF (memF (varT 6) (varT 3))) (eqF (varT 7) (pairT empT empT)))
         (andF (memF (varT 6) (varT 3))
           (exF fun d => andF (embedFm isPivotFm (![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] : Fin 4 → Fin 9))
             (exF fun wd => andF (app (varT 4) (varT d) (varT wd))
               (orF (andF (embedFm funcOnFm (![⟨9, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 10))
                          (exF fun w0 => andF (app (varT wd) (varT 6) (varT w0))
                            (exF fun kt => exF fun kd =>
                              andF (app (varT 0) (varT 3) (varT kt))
                              (andF (app (varT kt) (varT d) (varT kd))
                                    (embedFm isSnocFm (![⟨10, by omega⟩, ⟨12, by omega⟩, ⟨7, by omega⟩] : Fin 3 → Fin 13))))))
                    (andF (notF (embedFm funcOnFm (![⟨9, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 10)))
                          (eqF (varT 7) (pairT empT empT)))))))) 8
  let isStepSafeFm : L.BoundedFormula Empty 6 :=
    (andF (allIn (varT 5) fun z => exIn (varT 1) fun a => exIn (varT 2) fun w =>
            eqF (varT z) (pairT (varT a) (varT w)))
    (andF (functionOn (varT 5) (varT 1) (varT 2))
          (allIn (varT 1) fun a => allF fun w =>
            impF (app (varT 5) (varT a) (varT w))
              (fun k => if hk : 8 = k then hk ▸ entrySafeFm else ⊥)))) 6
  let ES (t prev a w : M) : Prop :=
    (¬ Mem a t ∧ w = empWord) ∨
    (Mem a t ∧ ∃ d wd : M, isPivotFm.Realize Empty.elim ![K, t, a, d] ∧ App prev d wd ∧
      ((FuncOn wd ω₂ words ∧ ∃ w0 kt kd : M, App wd a w0 ∧ App K t kt ∧ App kt d kd ∧
          isSnocFm.Realize Empty.elim ![w0, kd, w]) ∨
       (¬ FuncOn wd ω₂ words ∧ w = empWord)))
  let GS (t prev wt : M) : Prop :=
    Mem wt cod ∧ ∀ a w : M, Mem a ω₂ → App wt a w → ES t prev a w
  have hreal_ES : ∀ (t prev wt a w : M),
      entrySafeFm.Realize Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt) a) w) ↔
        ES t prev a w := by
    intro t prev wt a w
    let xs : Fin 6 → M := Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt
    have hx0 : xs ⟨0, by omega⟩ = K := rfl
    have hx1 : xs ⟨1, by omega⟩ = ω₂ := rfl
    have hx2 : xs ⟨2, by omega⟩ = words := rfl
    have hx3 : xs ⟨3, by omega⟩ = t := rfl
    have hx4 : xs ⟨4, by omega⟩ = prev := rfl
    simp only [entrySafeFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_orF, realize_andF, realize_notF, realize_memF, realize_eqF,
      realize_pairT, realize_empT, BoundedFormula.realize_ex, realize_exF, realize_app, realize_embedFm,
      realize_varT_lt (show (0:ℕ) < 13 by omega),
      realize_varT_lt (show (3:ℕ) < 8 by omega), realize_varT_lt (show (3:ℕ) < 13 by omega),
      realize_varT_lt (show (4:ℕ) < 10 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 11 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 10 by omega),
      realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (8:ℕ) < 13 by omega),
      realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
      realize_varT_lt (show (10:ℕ) < 11 by omega),
      realize_varT_lt (show (11:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 13 by omega) (show (0:ℕ) < 12 by omega),
      snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega),
      snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
      snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
      snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
      snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
      snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
      snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
      snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
      snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
      snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_eq, hx0, hx3, hx4, empWord, ES]
    refine or_congr Iff.rfl (and_congr_right fun _ => exists_congr fun d => ?_)
    have h1 : (fun j : Fin 4 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt) a) w) d : Fin 9 → M)
          ((![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] : Fin 4 → Fin 9) j)) = ![K, t, a, d] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    rw [show (∃ wd, isPivotFm.Realize Empty.elim ![K, t, a, d] ∧ _) ↔
        isPivotFm.Realize Empty.elim ![K, t, a, d] ∧ ∃ wd, _ from exists_and_left]
    refine and_congr (Iff.of_eq (congrArg (isPivotFm.Realize Empty.elim) h1))
      (exists_congr fun wd => and_congr_right fun _ => ?_)
    have hfn : (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt) a) w) d) wd : Fin 10 → M)
          ((![⟨9, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 10) j)) = ![wd, ω₂, words] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    refine or_congr (and_congr (Iff.of_eq (congrArg (funcOnFm.Realize Empty.elim) hfn) |>.trans (realize_funcOnFm wd ω₂ words))
      (exists_congr fun w0 => ?_)) (and_congr (not_congr (Iff.of_eq (congrArg (funcOnFm.Realize Empty.elim) hfn) |>.trans (realize_funcOnFm wd ω₂ words))) Iff.rfl)
    rw [show (∃ kt kd, App wd a w0 ∧ App K t kt ∧ App kt d kd ∧ isSnocFm.Realize Empty.elim ![w0, kd, w]) ↔
      App wd a w0 ∧ ∃ kt kd, App K t kt ∧ App kt d kd ∧ isSnocFm.Realize Empty.elim ![w0, kd, w] from
      ⟨fun ⟨kt, kd, h1, h2, h3, h4⟩ => ⟨h1, kt, kd, h2, h3, h4⟩,
       fun ⟨h1, kt, kd, h2, h3, h4⟩ => ⟨kt, kd, h1, h2, h3, h4⟩⟩]
    refine and_congr Iff.rfl (exists_congr fun kt => exists_congr fun kd => and_congr Iff.rfl (and_congr Iff.rfl ?_))
    have h3 : (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt) a) w) d) wd) w0) kt) kd : Fin 13 → M)
          ((![⟨10, by omega⟩, ⟨12, by omega⟩, ⟨7, by omega⟩] : Fin 3 → Fin 13) j)) = ![w0, kd, w] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    exact Iff.of_eq (congrArg (isSnocFm.Realize Empty.elim) h3)
  have hreal_GS : ∀ t prev wt : M,
      isStepSafeFm.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt) ↔
        GS t prev wt := by
    intro t prev wt
    let xs : Fin 6 → M := Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) wt
    have hx1 : xs ⟨1, by omega⟩ = ω₂ := rfl
    have hx2 : xs ⟨2, by omega⟩ = words := rfl
    have hx5 : xs ⟨5, by omega⟩ = wt := rfl
    have hstep_sub : ((allIn (varT 5) fun z => exIn (varT 1) fun a => exIn (varT 2) fun w =>
          eqF (varT z) (pairT (varT a) (varT w))) 6).Realize Empty.elim xs ↔
        Sub wt (prod hM ω₂ words) := by
      simp only [allIn, exIn, Nat.reduceAdd,
        realize_allF, realize_impF, realize_memF, realize_exF, realize_andF,
        realize_eqF, realize_pairT,
        realize_varT_lt (show (1:ℕ) < 8 by omega), realize_varT_lt (show (2:ℕ) < 9 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_eq, hx1, hx2, hx5, Sub, mem_prod_iff]
      refine forall_congr' fun z => imp_congr_right fun _ => ?_
      constructor
      · rintro ⟨a, ha, w, hw, he⟩; exact ⟨a, w, ha, hw, he⟩
      · rintro ⟨a, w, ha, hw, he⟩; exact ⟨a, ha, w, hw, he⟩
    have hstep_fun : (functionOn (varT 5) (varT 1) (varT 2) 6).Realize Empty.elim xs ↔
        FuncOn wt ω₂ words := by
      have h := realize_functionOn_var (M := M) (n := 6) (f := 5) (d := 1) (c := 2)
        (by omega) (by omega) (by omega) xs
      rw [hx1, hx2, hx5] at h; exact h
    have hstep_ent : ((allIn (varT 1) fun a => allF fun w =>
          impF (app (varT 5) (varT a) (varT w))
            (fun k => if hk : 8 = k then hk ▸ entrySafeFm else ⊥)) 6).Realize Empty.elim xs ↔
        ∀ a w : M, Mem a ω₂ → App wt a w →
          entrySafeFm.Realize Empty.elim (Fin.snoc (Fin.snoc xs a) w) := by
      simp [allIn,
        show (1:ℕ) < 8 by omega, show (5:ℕ) < 8 by omega,
        show (6:ℕ) < 8 by omega, show (7:ℕ) < 8 by omega,
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        hx1, hx5]
      exact forall_congr' fun a => ⟨fun h w ha hw => h ha w hw, fun h ha w hw => h w ha hw⟩
    change (((allIn (varT 5) _ 6) ⊓ ((functionOn (varT 5) (varT 1) (varT 2) 6) ⊓ (allIn (varT 1) _ 6)))).Realize Empty.elim xs ↔ _
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, hstep_sub, hstep_fun, hstep_ent,
      ← and_assoc, ← mem_funSpace_iff hM ω₂ words wt]
    exact and_congr_right fun _ => forall_congr' fun a => forall_congr' fun w =>
      imp_congr_right fun _ => imp_congr_right fun _ => hreal_ES t prev wt a w
  have hGStot : ∀ t prev : M, Mem t ω₂ → (∀ s : M, Mem s t → ∃! w : M, App prev s w) →
      ∃! wt : M, GS t prev wt := by
    intro t prev ht hprev
    have hktf := (hKi t ht).1
    have hES_tot : ∀ a : M, Mem a ω₂ → ∃ w : M, Mem w words ∧ ES t prev a w := fun a ha => by
      by_cases hat : Mem a t
      · obtain ⟨d, hd, _⟩ := pivot_exists_unique hM hω₁ hω₂ hKi ht hat
        obtain ⟨wd, hwd, _⟩ := hprev d hd.1
        by_cases hfn : FuncOn wd ω₂ words
        · have hw0m := val_mem_cod hfn ha
          have hc := val_mem_cod hktf hd.1
          refine ⟨snocWord hM (A := ω₁) (val wd a) (val (val K t) d), snocWord_mem hM hw0m hc,
            Or.inr ⟨hat, d, wd, (realize_isPivotFm hM hK hKi ht).mpr hd, hwd,
              Or.inl ⟨hfn, val wd a, val K t, val (val K t) d, app_val_of_funcOn hfn ha,
                app_val_of_funcOn hK ht, app_val_of_funcOn hktf hd.1,
                (realize_isSnocFm hM hw0m hc).mpr rfl⟩⟩⟩
        · exact ⟨empWord, empWord_mem hM ω₁,
            Or.inr ⟨hat, d, wd, (realize_isPivotFm hM hK hKi ht).mpr hd, hwd, Or.inr ⟨hfn, rfl⟩⟩⟩
      · exact ⟨empWord, empWord_mem hM ω₁, Or.inl ⟨hat, rfl⟩⟩
    have hES_uniq : ∀ a w₁ w₂ : M, Mem a ω₂ → ES t prev a w₁ → ES t prev a w₂ → w₁ = w₂ := by
      intro a w₁ w₂ ha h1 h2
      rcases h1 with ⟨hna, rfl⟩ | ⟨hat, d₁, wd₁, hp1, hwd1, hb1⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨hat, _⟩
        · rfl
        · exact (hna hat).elim
      · rcases h2 with ⟨hna, _⟩ | ⟨_, d₂, wd₂, hp2, hwd2, hb2⟩
        · exact (hna hat).elim
        · have hd1' := (realize_isPivotFm hM hK hKi ht).mp hp1
          have hd2' := (realize_isPivotFm hM hK hKi ht).mp hp2
          have hd_eq : d₁ = d₂ :=
            (pivot_exists_unique hM hω₁ hω₂ hKi ht hat).unique hd1' hd2'
          subst hd_eq
          have hwd_eq : wd₁ = wd₂ := (hprev d₁ hd1'.1).unique hwd1 hwd2
          subst hwd_eq
          rcases hb1 with ⟨hfn, w0₁, kt₁, kd₁, hwa₁, hkt₁, hkd₁, hsn₁⟩ | ⟨hnf, rfl⟩
          · rcases hb2 with ⟨_, w0₂, kt₂, kd₂, hwa₂, hkt₂, hkd₂, hsn₂⟩ | ⟨hnf, _⟩
            · have e01 : w0₁ = val wd₁ a := (val_eq_of_app hfn ha hwa₁).symm
              have e02 : w0₂ = val wd₁ a := (val_eq_of_app hfn ha hwa₂).symm
              subst e01; subst e02
              have ek1 : kt₁ = val K t := (val_eq_of_app hK ht hkt₁).symm
              have ek2 : kt₂ = val K t := (val_eq_of_app hK ht hkt₂).symm
              subst ek1; subst ek2
              have ed1 : kd₁ = val (val K t) d₁ := (val_eq_of_app hktf hd1'.1 hkd₁).symm
              have ed2 : kd₂ = val (val K t) d₁ := (val_eq_of_app hktf hd1'.1 hkd₂).symm
              subst ed1; subst ed2
              have hw0m := val_mem_cod hfn ha
              have hc := val_mem_cod hktf hd1'.1
              exact ((realize_isSnocFm hM hw0m hc).mp hsn₁).trans
                ((realize_isSnocFm hM hw0m hc).mp hsn₂).symm
            · exact (hnf hfn).elim
          · rcases hb2 with ⟨hfn, _⟩ | ⟨_, rfl⟩
            · exact (hnf hfn).elim
            · rfl
    obtain ⟨wt, hwtm, hwtv⟩ := mk_fun_of_graph hM ω₂ words
      (fun k => if hk : 8 = k then hk ▸ entrySafeFm else ⊥)
      (Fin.snoc (Fin.snoc (Fin.snoc ![K, ω₂, words] t) prev) emp)
      (ES t prev)
      (fun a w => by simp only [dif_pos rfl]; exact hreal_ES t prev emp a w)
      (fun a ha => by
        obtain ⟨w, _, hw⟩ := hES_tot a ha
        exact ⟨w, hw, fun w' hw' => hES_uniq a w' w ha hw' hw⟩)
      (fun a w ha hw => by
        obtain ⟨w', hw'm, hw'⟩ := hES_tot a ha
        rwa [hES_uniq a w w' ha hw hw'])
    have hwtf := ((mem_funSpace_iff hM ω₂ words wt).mp hwtm).2
    refine ⟨wt, ⟨hwtm, fun a w ha haw => ?_⟩, fun wt' ⟨hwt'm, hwt'⟩ => ?_⟩
    · have : w = val wt a := (val_eq_of_app hwtf ha haw).symm
      rw [this]; exact hwtv a ha
    · refine fun_ext_graph hM hwt'm hwtm fun a ha => ?_
      exact hES_uniq a (val wt' a) (val wt a) ha
        (hwt' a (val wt' a) ha (app_val_of_funcOn ((mem_funSpace_iff hM ω₂ words wt').mp hwt'm).2 ha)) (hwtv a ha)
  obtain ⟨W, hW⟩ := transfiniteRec_exists hM ω₂ hω₂.1 isStepSafeFm ![K, ω₂, words] GS hreal_GS hGStot
  have hWm : Mem W (funSpace hM ω₂ cod) := mem_funSpace_of_attempt hW fun t wt ht hwt =>
    (hW.2.2 t wt ht hwt).choose_spec.2.1
  have hWf := ((mem_funSpace_iff hM ω₂ cod W).mp hWm).2
  refine ⟨W, hWf, ?_, ?_⟩
  · intro t a ht ha hnat
    obtain ⟨q, _, hGt⟩ := hW.2.2 t (val W t) ht (app_val_of_funcOn hWf ht)
    have hwtf := ((mem_funSpace_iff hM ω₂ words (val W t)).mp hGt.1).2
    rcases hGt.2 a (val (val W t) a) ha (app_val_of_funcOn hwtf ha) with ⟨_, he⟩ | ⟨hat, _⟩
    · exact he
    · exact (hnat hat).elim
  · intro t a d ht hat hd
    have haω := ord_trans hω₂.1 ht a hat
    obtain ⟨q, hq, hGt⟩ := hW.2.2 t (val W t) ht (app_val_of_funcOn hWf ht)
    have hwtf := ((mem_funSpace_iff hM ω₂ words (val W t)).mp hGt.1).2
    rcases hGt.2 a (val (val W t) a) haω (app_val_of_funcOn hwtf haω) with ⟨hnat, _⟩ |
      ⟨_, d', wd, hp', hwd, hb⟩
    · exact (hnat hat).elim
    · have hd' := (realize_isPivotFm hM hK hKi ht).mp hp'
      have hdeq : d' = d := (pivot_exists_unique hM hω₁ hω₂ hKi ht hat).unique hd' hd
      subst hdeq
      have hWd : App W d' wd := ((hq (pair d' wd)).mp hwd).1
      have hwdeq : wd = val W d' := (val_eq_of_app hWf (ord_trans hω₂.1 ht d' hd.1) hWd).symm
      subst hwdeq
      have hfn : FuncOn (val W d') ω₂ words :=
        ((mem_funSpace_iff hM ω₂ words (val W d')).mp (val_mem_cod hWf (ord_trans hω₂.1 ht d' hd.1))).2
      rcases hb with ⟨_, w0, kt, kd, hwa, hkt, hkd, hsn⟩ | ⟨hnf, _⟩
      · have : w0 = val (val W d') a := (val_eq_of_app hfn haω hwa).symm; subst this
        have : kt = val K t := (val_eq_of_app hK ht hkt).symm; subst this
        have : kd = val (val K t) d' := (val_eq_of_app (hKi t ht).1 hd.1 hkd).symm; subst this
        exact (realize_isSnocFm hM (val_mem_cod hfn haω) (val_mem_cod (hKi t ht).1 hd.1)).mp hsn
      · exact (hnf hfn).elim

end Words1170

end Erdos1170V2
