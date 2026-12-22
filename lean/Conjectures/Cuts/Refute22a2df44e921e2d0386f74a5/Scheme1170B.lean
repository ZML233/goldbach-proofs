import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Scheme1170

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Splitting family (via natRec on Patch chains), simultaneous row construction
(via transfiniteRec on ω₂), and scheme1170_exists under CH.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Scheme1170B
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Formulas for parity, forcing, and extension -/

/-- Formula for BijOn_M e n O (params: e, n, O). -/
noncomputable def isBijOnFm : L.BoundedFormula Empty 3 :=
  (andF (allIn (varT 1) fun i => exIn (varT 2) fun x =>
          andF (app (varT 0) (varT i) (varT x))
               (allF fun y => impF (app (varT 0) (varT i) (varT y)) (eqF (varT y) (varT x))))
  (andF (allIn (varT 1) fun i => allIn (varT 1) fun j => allIn (varT 2) fun x =>
          impF (andF (app (varT 0) (varT i) (varT x)) (app (varT 0) (varT j) (varT x)))
               (eqF (varT i) (varT j)))
        (allIn (varT 2) fun x => exIn (varT 1) fun i => app (varT 0) (varT i) (varT x)))) 3

lemma realize_isBijOnFm (e n O : M) :
    isBijOnFm.Realize Empty.elim ![e, n, O] ↔ BijOn_M e n O := by
  simp only [isBijOnFm, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    realize_andF, realize_allF, realize_impF, realize_memF, realize_exF,
    realize_app, realize_eqF,
    realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
    realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
    realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
    realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
    realize_varT_lt (show (4:ℕ) < 5 by omega),
    realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
    realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
    realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
    snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
    snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
    snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
    snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
    snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    snoc_eq, BijOn_M, InjOn_M, FuncOn]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun i hi j hj x hx a1 a2 => h2 i hi j hj x hx ⟨a1, a2⟩⟩, h3⟩,
         fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun i hi j hj x hx ⟨a1, a2⟩ => h2 i hi j hj x hx a1 a2, h3⟩⟩

/-- Formula for parity_M hM g S = r (params: evF, g, S, r). -/
noncomputable def isParityFm : L.BoundedFormula Empty 4 :=
  (exF fun O =>
    andF (allF fun w => iffF (memF (varT w) (varT O))
            (andF (memF (varT w) (varT 2)) (app (varT 1) (varT w) (powT empT))))
         (exIn omT fun n => exF fun e =>
            andF (embedFm isBijOnFm (![⟨6, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 7))
                 (app (varT 0) (varT n) (varT 3)))) 4

lemma realize_isParityFm (hM : M ⊨ ZFC) {A g S r : M}
    (hg : FuncOn g A (two_M hM)) (hS : IsFinset hM A S) :
    isParityFm.Realize Empty.elim ![isEvenFun hM, g, S, r] ↔
      r = parity_M hM (A := A) g S := by
  have hone_eq : (one_M : M) = pow emp := rfl
  have hevf := ((mem_funSpace_iff hM om (two_M hM) (isEvenFun hM)).mp (isEvenFun_exists hM).choose_spec.1).2
  have hO_sub : Sub (ones_subset hM g S) S := fun w hw => ((mem_ones_subset_iff hM g S w).mp hw).1
  have hO_fin : IsFinset hM A (ones_subset hM g S) := (finset_sub_isFinset hM hS hO_sub).1
  obtain ⟨hcn_om, e0, he0⟩ := finset_card_spec hM hO_fin
  let ps : Fin 4 → M := ![isEvenFun hM, g, S, r]
  have hps0 : ps ⟨0, by omega⟩ = isEvenFun hM := rfl
  have hps1 : ps ⟨1, by omega⟩ = g := rfl
  have hps2 : ps ⟨2, by omega⟩ = S := rfl
  have hps3 : ps ⟨3, by omega⟩ = r := rfl
  change isParityFm.Realize Empty.elim ps ↔ _
  simp only [isParityFm, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_allF,
    realize_iffF, realize_memF, realize_app, realize_powT, realize_empT,
    realize_omT, realize_embedFm,
    realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
    realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
    realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
    realize_varT_lt (show (5:ℕ) < 7 by omega),
    snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
    snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
    snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
    snoc_eq, hps0, hps1, hps2, hps3, ← hone_eq]
  constructor
  · rintro ⟨O, hO, n, hn, e, hbij, hev⟩
    have harg : (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc ps O) n) e : Fin 7 → M)
          ((![⟨6, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 7) j)) = ![e, n, O] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      all_goals exact rfl
    have hbij' : BijOn_M e n O := (realize_isBijOnFm e n O).mp (by rwa [harg] at hbij)
    have hO_eq : O = ones_subset hM g S := ax_ext hM O _ fun w => (hO w).trans (mem_ones_subset_iff hM g S w).symm
    have hn_eq : n = finset_card hM (A := A) (ones_subset hM g S) :=
      finset_card_unique hM hn hcn_om ⟨e, hO_eq ▸ hbij'⟩ ⟨e0, he0⟩
    rw [hn_eq] at hev
    exact (val_eq_of_app hevf hcn_om hev).symm
  · rintro rfl
    refine ⟨ones_subset hM g S, fun w => mem_ones_subset_iff hM g S w,
      finset_card hM (A := A) (ones_subset hM g S), hcn_om, e0, ?_, app_val_of_funcOn hevf hcn_om⟩
    have harg : (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc ps (ones_subset hM g S))
          (finset_card hM (A := A) (ones_subset hM g S))) e0 : Fin 7 → M)
          ((![⟨6, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 7) j)) =
        ![e0, finset_card hM (A := A) (ones_subset hM g S), ones_subset hM g S] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
      all_goals rfl
    change isBijOnFm.Realize _ _; rw [harg]
    exact (realize_isBijOnFm _ _ _).mpr he0

/-- Forces_M b B: every total two-colouring extending b assigns two distinct parities along B. -/
def Forces_M (hM : M ⊨ ZFC) (ω₁ p B : M) : Prop :=
  ∃ d b : M, p = pair d b ∧
    ∀ g : M, Mem g (funSpace hM (Tag_M hM ω₁) (two_M hM)) →
      (∀ w : M, Mem w d → val g w = val b w) →
      ∃ i j : M, Mem i om ∧ Mem j om ∧
        parity_M hM (A := Tag_M hM ω₁) g (val B i) ≠ parity_M hM (A := Tag_M hM ω₁) g (val B j)

/-- Formula for Extends_M a b (params: a, b). -/
noncomputable def isExtendsFm : L.BoundedFormula Empty 2 :=
  (exF fun d1 => exF fun b1 => exF fun d2 => exF fun b2 =>
    andF (eqF (varT 0) (pairT (varT d1) (varT b1)))
    (andF (eqF (varT 1) (pairT (varT d2) (varT b2)))
    (andF (subsetF (varT d1) (varT d2))
          (allIn (varT d1) fun w => exF fun v =>
            andF (app (varT b1) (varT w) (varT v)) (app (varT b2) (varT w) (varT v)))))) 2

lemma realize_isExtendsFm (hM : M ⊨ ZFC) {ω₁ a b : M}
    (ha : Mem a (Patch_M hM ω₁)) (hb : Mem b (Patch_M hM ω₁)) :
    isExtendsFm.Realize Empty.elim ![a, b] ↔ Extends_M a b := by
  let Tag := Tag_M hM ω₁
  let Two := two_M hM
  obtain ⟨d1a, b1a, hd1a, hb1a, hae⟩ := (mem_prod_iff hM _ _ a).mp ha
  obtain ⟨d2b, b2b, hd2b, hb2b, hbe⟩ := (mem_prod_iff hM _ _ b).mp hb
  have hd1f := (mem_finsetSet_iff hM Tag d1a).mp hd1a
  have hb1f := ((mem_funSpace_iff hM Tag Two b1a).mp hb1a).2
  have hb2f := ((mem_funSpace_iff hM Tag Two b2b).mp hb2b).2
  simp only [isExtendsFm, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_eqF,
    realize_pairT, realize_subsetF_var (show (2:ℕ) < 6 by omega) (show (4:ℕ) < 6 by omega),
    realize_allF, realize_impF, realize_memF, realize_app,
    realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
    realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (2:ℕ) < 7 by omega),
    realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 8 by omega),
    realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
    realize_varT_lt (show (5:ℕ) < 8 by omega),
    realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
    realize_varT_lt (show (7:ℕ) < 8 by omega),
    snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
    snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
    snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
    snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
    snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
    snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
    snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
    snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
    snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
    snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    snoc_eq, Extends_M]
  constructor
  · rintro ⟨d1, b1, d2, b2, h1, h2, hsub, hval⟩
    obtain ⟨hd1, hb1⟩ := (ax_pair_inj hM _ _ _ _).mp (hae.symm.trans h1)
    obtain ⟨hd2, hb2⟩ := (ax_pair_inj hM _ _ _ _).mp (hbe.symm.trans h2)
    rw [← hd1, ← hd2] at hsub; rw [← hd1] at hval
    exact ⟨d1a, b1a, d2b, b2b, hae, hbe, hsub, fun w hw => by
      obtain ⟨v, hv1, hv2⟩ := hval w hw
      exact (val_eq_of_app hb2f (hd1f.1 w hw) (hb2 ▸ hv2)).trans (val_eq_of_app hb1f (hd1f.1 w hw) (hb1 ▸ hv1)).symm⟩
  · rintro ⟨d1, b1, d2, b2, h1, h2, hsub, hval⟩
    obtain ⟨hd1, hb1⟩ := (ax_pair_inj hM _ _ _ _).mp (hae.symm.trans h1)
    obtain ⟨hd2, hb2⟩ := (ax_pair_inj hM _ _ _ _).mp (hbe.symm.trans h2)
    refine ⟨d1a, b1a, d2b, b2b, hae, hbe, by rwa [hd1, hd2], fun w hw => ?_⟩
    have hv : val b2 w = val b1 w := hval w (hd1 ▸ hw)
    rw [← hb1, ← hb2] at hv
    exact ⟨val b1a w, app_val_of_funcOn hb1f (hd1f.1 w hw),
      hv ▸ app_val_of_funcOn hb2f (hd1f.1 w hw)⟩

/-- Formula for Forces_M ω₁ p B (params: evF, colSpace, p, B). -/
noncomputable def isForcesFm : L.BoundedFormula Empty 4 :=
  (exF fun d => exF fun b =>
    andF (eqF (varT 2) (pairT (varT d) (varT b)))
         (allIn (varT 1) fun g =>
           impF (allIn (varT d) fun w => exF fun v =>
                  andF (app (varT b) (varT w) (varT v)) (app (varT g) (varT w) (varT v)))
                (exIn omT fun i => exIn omT fun j =>
                  exF fun bi => exF fun bj => exF fun ri => exF fun rj =>
                    andF (app (varT 3) (varT i) (varT bi))
                    (andF (app (varT 3) (varT j) (varT bj))
                    (andF (embedFm isParityFm (![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] : Fin 4 → Fin 13))
                    (andF (embedFm isParityFm (![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 13))
                          (notF (eqF (varT ri) (varT rj))))))))) 4

lemma realize_isForcesFm (hM : M ⊨ ZFC) {ω₁ p B : M}
    (hp : Mem p (Patch_M hM ω₁)) (hB : Mem B (Test_M hM ω₁)) :
    isForcesFm.Realize Empty.elim ![isEvenFun hM, funSpace hM (Tag_M hM ω₁) (two_M hM), p, B] ↔
      Forces_M hM ω₁ p B := by
  let Tag := Tag_M hM ω₁
  let Two := two_M hM
  let cols := funSpace hM Tag Two
  have hBf := ((mem_funSpace_iff hM om (finsetSet hM Tag) B).mp hB).2
  obtain ⟨dp, bp, hdp, hbp, hpe⟩ := (mem_prod_iff hM _ _ p).mp hp
  have hdpf := (mem_finsetSet_iff hM Tag dp).mp hdp
  have hbpf := ((mem_funSpace_iff hM Tag Two bp).mp hbp).2
  let ps : Fin 4 → M := ![isEvenFun hM, cols, p, B]
  have hps0 : ps ⟨0, by omega⟩ = isEvenFun hM := rfl
  have hps1 : ps ⟨1, by omega⟩ = cols := rfl
  have hps2 : ps ⟨2, by omega⟩ = p := rfl
  have hps3 : ps ⟨3, by omega⟩ = B := rfl
  change isForcesFm.Realize Empty.elim ps ↔ _
  simp only [isForcesFm, exF, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    BoundedFormula.realize_ex, realize_exF, realize_andF, realize_eqF,
    realize_pairT, realize_allF, realize_impF, realize_memF, realize_app,
    realize_omT, realize_embedFm, realize_notF,
    realize_varT_lt (show (1:ℕ) < 7 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
    realize_varT_lt (show (3:ℕ) < 13 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
    realize_varT_lt (show (4:ℕ) < 8 by omega),
    realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
    realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 9 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
    realize_varT_lt (show (7:ℕ) < 13 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
    realize_varT_lt (show (8:ℕ) < 13 by omega),
    realize_varT_lt (show (9:ℕ) < 13 by omega), realize_varT_lt (show (10:ℕ) < 13 by omega),
    realize_varT_lt (show (11:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 13 by omega),
    snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
    snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
    snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
    snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
    snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
    snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
    snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
    snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
    snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
    snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
    snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
    snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
    snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
    snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
    snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
    snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
    snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
    snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
    snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
    snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
    snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
    snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
    snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
    snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
    snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
    snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
    snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
    snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
    snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
    snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
    snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
    snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
    snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
    snoc_eq, hps0, hps1, hps2, hps3, Forces_M]
  constructor
  · rintro ⟨d, b, he, hg⟩
    obtain ⟨hd, hb⟩ := (ax_pair_inj hM _ _ _ _).mp (hpe.symm.trans he)
    refine ⟨dp, bp, hpe, fun g hgm hagree => ?_⟩
    have hgf := ((mem_funSpace_iff hM Tag Two g).mp hgm).2
    obtain ⟨i, hi, j, hj, bi, bj, ri, rj, hbi, hbj, hpi, hpj, hne⟩ :=
      hg g hgm fun w hw => by
        have hw' : Mem w dp := hd ▸ hw
        exact ⟨val bp w, hb ▸ app_val_of_funcOn hbpf (hdpf.1 w hw'),
          hagree w hw' ▸ app_val_of_funcOn hgf (hdpf.1 w hw')⟩
    have hbie : bi = val B i := (val_eq_of_app hBf hi hbi).symm; subst hbie
    have hbje : bj = val B j := (val_eq_of_app hBf hj hbj).symm; subst hbje
    let ys : Fin 13 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps d) b) g) i) j) (val B i)) (val B j)) ri) rj
    have e1 : (fun k : Fin 4 => ys ((![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] : Fin 4 → Fin 13) k)) = ![isEvenFun hM, g, val B i, ri] := by
      funext k; fin_cases k <;> simp [ys, snoc_lt, snoc_eq, hps0]
      all_goals first | exact hps0 | rfl
    have e2 : (fun k : Fin 4 => ys ((![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 13) k)) = ![isEvenFun hM, g, val B j, rj] := by
      funext k; fin_cases k <;> simp [ys, snoc_lt, snoc_eq, hps0]
      all_goals first | exact hps0 | rfl
    have hri := (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hi))).mp (by rwa [e1] at hpi)
    have hrj := (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hj))).mp (by rwa [e2] at hpj)
    exact ⟨i, j, hi, hj, by rwa [← hri, ← hrj]⟩
  · rintro ⟨d, b, he, hg⟩
    obtain ⟨hd, hb⟩ := (ax_pair_inj hM _ _ _ _).mp (hpe.symm.trans he)
    refine ⟨dp, bp, hpe, fun g hgm hagree => ?_⟩
    have hgf := ((mem_funSpace_iff hM Tag Two g).mp hgm).2
    obtain ⟨i, j, hi, hj, hne⟩ := hg g hgm fun w hw => by
      have hw' : Mem w dp := hd ▸ hw
      obtain ⟨v, hv1, hv2⟩ := hagree w hw'
      rw [← hb]
      exact (val_eq_of_app hgf (hdpf.1 w hw') hv2).trans (val_eq_of_app hbpf (hdpf.1 w hw') hv1).symm
    let ri := parity_M hM (A := Tag) g (val B i)
    let rj := parity_M hM (A := Tag) g (val B j)
    let ys : Fin 13 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps dp) bp) g) i) j) (val B i)) (val B j)) ri) rj
    have e1 : (fun k : Fin 4 => ys ((![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] : Fin 4 → Fin 13) k)) = ![isEvenFun hM, g, val B i, ri] := by
      funext k; fin_cases k <;> simp [ys, snoc_lt, snoc_eq, hps0]
      all_goals first | exact hps0 | rfl
    have e2 : (fun k : Fin 4 => ys ((![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 13) k)) = ![isEvenFun hM, g, val B j, rj] := by
      funext k; fin_cases k <;> simp [ys, snoc_lt, snoc_eq, hps0]
      all_goals first | exact hps0 | rfl
    refine ⟨i, hi, j, hj, val B i, val B j, ri, rj, app_val_of_funcOn hBf hi, app_val_of_funcOn hBf hj, ?_, ?_, hne⟩
    · change isParityFm.Realize _ (fun k => ys _); rw [e1]
      exact (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hi))).mpr rfl
    · change isParityFm.Realize _ (fun k => ys _); rw [e2]
      exact (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hj))).mpr rfl

/-! ### Splitter family via natRec on Patch chains -/

lemma splitter_family_exists (hM : M ⊨ ZFC) {ω₁ code : M}
    (hω₁ : IsHartogs om ω₁) (hcode : InjOn_M code (Test_M hM ω₁) ω₁) :
    ∃ G : M, FuncOn G ω₁ (funSpace hM (Tag_M hM ω₁) (two_M hM)) ∧
      ∀ m B : M, Mem m ω₁ → Mem B (Test_M hM ω₁) →
        InjOn_M B om (finsetSet hM (Tag_M hM ω₁)) →
        (val code B = m ∨ Mem (val code B) m) →
        ∃ i j : M, Mem i om ∧ Mem j om ∧
          parity_M hM (A := Tag_M hM ω₁) (val G m) (val B i) ≠
          parity_M hM (A := Tag_M hM ω₁) (val G m) (val B j) := by
  let Tag := Tag_M hM ω₁
  let Two := two_M hM
  let cols := funSpace hM Tag Two
  let finTag := finsetSet hM Tag
  let Test := Test_M hM ω₁
  let Patch := Patch_M hM ω₁
  let evF := isEvenFun hM
  -- Choose a constant-emp colouring z0 ∈ cols.
  obtain ⟨z0, hz0m, hz0v⟩ := mk_fun_of_graph hM Tag Two (eqF (varT 1) empT) Fin.elim0
    (fun _ y => y = emp) (fun _ y => by simp [realize_eqF, realize_empT, realize_varT_lt (show (1:ℕ) < 2 by omega), snoc_eq]; rfl)
    (fun _ _ => ⟨emp, rfl, fun _ h => h⟩) (fun _ _ _ h => h ▸ (mem_two_iff hM _).mpr (Or.inl rfl))
  -- Formula stating g ∈ cols splits every injective B ∈ Test with code B ≤ m.
  -- Params: 0=code, 1=evF, 2=finTag, 3=Test, 4=m, 5=g.
  let injOmFm : L.BoundedFormula Empty 2 :=
    (andF (functionOn (varT 0) omT (varT 1))
          (allIn omT fun i => allIn omT fun j => allIn (varT 1) fun x =>
            impF (andF (app (varT 0) (varT i) (varT x)) (app (varT 0) (varT j) (varT x)))
                 (eqF (varT i) (varT j)))) 2
  have hreal_injOm : ∀ B : M, injOmFm.Realize Empty.elim ![B, finTag] ↔ InjOn_M B om finTag := fun B => by
    simp only [injOmFm, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, functionOn, app, realize_app, realize_pairT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      realize_allF, realize_impF, realize_memF, realize_omT, realize_exF, realize_eqF,
      realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (0:ℕ) < 5 by omega),
      realize_varT_lt (show (1:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
      realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
      realize_varT_lt (show (2:ℕ) < 5 by omega),
      realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_eq, InjOn_M, FuncOn]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i hi j hj x hx a1 a2 => h2 i hi j hj x hx ⟨a1, a2⟩⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun i hi j hj x hx ⟨a1, a2⟩ => h2 i hi j hj x hx a1 a2⟩⟩
  let splitFm2 : L.BoundedFormula Empty 6 :=
    (allIn (varT 3) fun B =>
      impF (embedFm injOmFm (![⟨6, by omega⟩, ⟨2, by omega⟩] : Fin 2 → Fin 7))
      (impF (exF fun c => andF (app (varT 0) (varT B) (varT c))
              (orF (eqF (varT c) (varT 4)) (memF (varT c) (varT 4))))
            (exIn omT fun i => exIn omT fun j =>
              exF fun bi => exF fun bj => exF fun ri => exF fun rj =>
                andF (app (varT 6) (varT i) (varT bi))
                (andF (app (varT 6) (varT j) (varT bj))
                (andF (embedFm isParityFm (![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] : Fin 4 → Fin 13))
                (andF (embedFm isParityFm (![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 13))
                      (notF (eqF (varT ri) (varT rj))))))))) 6
  let SplitP (m g : M) : Prop :=
    ∀ B : M, Mem B Test → InjOn_M B om finTag → (val code B = m ∨ Mem (val code B) m) →
      ∃ i j : M, Mem i om ∧ Mem j om ∧
        parity_M hM (A := Tag) g (val B i) ≠ parity_M hM (A := Tag) g (val B j)
  have hreal_split : ∀ m g : M, Mem g cols →
      (splitFm2.Realize Empty.elim (Fin.snoc (Fin.snoc ![code, evF, finTag, Test] m) g) ↔ SplitP m g) := fun m g hgm => by
    have hgf := ((mem_funSpace_iff hM Tag Two g).mp hgm).2
    let xs : Fin 6 → M := Fin.snoc (Fin.snoc ![code, evF, finTag, Test] m) g
    have hx0 : xs ⟨0, by omega⟩ = code := rfl
    have hx1 : xs ⟨1, by omega⟩ = evF := rfl
    have hx2 : xs ⟨2, by omega⟩ = finTag := rfl
    have hx3 : xs ⟨3, by omega⟩ = Test := rfl
    have hx4 : xs ⟨4, by omega⟩ = m := rfl
    have hx5 : xs ⟨5, by omega⟩ = g := rfl
    simp only [splitFm2, allIn, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, realize_embedFm,
      BoundedFormula.realize_ex, realize_exF, realize_andF, realize_app,
      realize_orF, realize_eqF, realize_omT, realize_notF,
      realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
      realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
      realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (6:ℕ) < 13 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
      realize_varT_lt (show (7:ℕ) < 10 by omega), realize_varT_lt (show (7:ℕ) < 11 by omega),
      realize_varT_lt (show (7:ℕ) < 12 by omega), realize_varT_lt (show (7:ℕ) < 13 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
      realize_varT_lt (show (8:ℕ) < 11 by omega), realize_varT_lt (show (8:ℕ) < 12 by omega),
      realize_varT_lt (show (8:ℕ) < 13 by omega),
      realize_varT_lt (show (9:ℕ) < 13 by omega), realize_varT_lt (show (10:ℕ) < 13 by omega),
      realize_varT_lt (show (11:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 13 by omega) (show (6:ℕ) < 12 by omega),
      snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
      snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
      snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
      snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
      snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
      snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
      snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
      snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_eq, hx0, hx1, hx2, hx3, hx4, hx5, SplitP]
    refine forall_congr' fun B => imp_congr_right fun hBT => ?_
    have hBf := ((mem_funSpace_iff hM om finTag B).mp hBT).2
    have hi_arg : (fun k : Fin 2 => (Fin.snoc xs B : Fin 7 → M) ((![⟨6, by omega⟩, ⟨2, by omega⟩] : Fin 2 → Fin 7) k)) = ![B, finTag] := by
      funext k; fin_cases k <;> simp [xs, snoc_lt, snoc_eq]
    refine imp_congr ((Iff.of_eq (congrArg (injOmFm.Realize Empty.elim) hi_arg)).trans (hreal_injOm B))
      (imp_congr (⟨fun ⟨c, hcb, hcm⟩ => by rwa [val_eq_of_app hcode.1 hBT hcb],
                   fun hcm => ⟨val code B, app_val_of_funcOn hcode.1 hBT, hcm⟩⟩) ?_)
    constructor
    · rintro ⟨i, hi, j, hj, bi, bj, ri, rj, hbi, hbj, hpi, hpj, hne⟩
      have hbie : bi = val B i := (val_eq_of_app hBf hi hbi).symm; subst hbie
      have hbje : bj = val B j := (val_eq_of_app hBf hj hbj).symm; subst hbje
      let ys : Fin 13 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs B) i) j) (val B i)) (val B j)) ri) rj
      have e1 : (fun k : Fin 4 => ys ((![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] : Fin 4 → Fin 13) k)) = ![evF, g, val B i, ri] := by
        funext k; fin_cases k <;> simp [ys, xs, snoc_lt, snoc_eq]
      have e2 : (fun k : Fin 4 => ys ((![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 13) k)) = ![evF, g, val B j, rj] := by
        funext k; fin_cases k <;> simp [ys, xs, snoc_lt, snoc_eq]
      have hri := (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hi))).mp (by rwa [e1] at hpi)
      have hrj := (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hj))).mp (by rwa [e2] at hpj)
      exact ⟨i, j, hi, hj, by rwa [← hri, ← hrj]⟩
    · rintro ⟨i, j, hi, hj, hne⟩
      let ri := parity_M hM (A := Tag) g (val B i)
      let rj := parity_M hM (A := Tag) g (val B j)
      let ys : Fin 13 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs B) i) j) (val B i)) (val B j)) ri) rj
      have e1 : (fun k : Fin 4 => ys ((![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] : Fin 4 → Fin 13) k)) = ![evF, g, val B i, ri] := by
        funext k; fin_cases k <;> simp [ys, xs, snoc_lt, snoc_eq]
      have e2 : (fun k : Fin 4 => ys ((![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 4 → Fin 13) k)) = ![evF, g, val B j, rj] := by
        funext k; fin_cases k <;> simp [ys, xs, snoc_lt, snoc_eq]
      refine ⟨i, hi, j, hj, val B i, val B j, ri, rj, app_val_of_funcOn hBf hi, app_val_of_funcOn hBf hj, ?_, ?_, hne⟩
      · change isParityFm.Realize _ (fun k => ys _); rw [e1]
        exact (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hi))).mpr rfl
      · change isParityFm.Realize _ (fun k => ys _); rw [e2]
        exact (realize_isParityFm hM hgf ((mem_finsetSet_iff hM Tag _).mp (val_mem_cod hBf hj))).mpr rfl
  -- Call choose_witness_fun on ω₁ and cols!
  obtain ⟨G, hG, hGval⟩ := choose_witness_fun hM ω₁ cols splitFm2 ![code, evF, finTag, Test]
    (fun m g => splitFm2.Realize Empty.elim (Fin.snoc (Fin.snoc ![code, evF, finTag, Test] m) g))
    (fun _ _ => Iff.rfl)
    (fun m hm => by
      obtain ⟨Pm, hPm⟩ := preimage_exists hM code Test ω₁ (succ hM m) hcode.1
      obtain ⟨Um, hUm0⟩ := sep_Fm hM (embedFm injOmFm (![⟨1, by omega⟩, ⟨0, by omega⟩] : Fin 2 → Fin 2))
        ![finTag] Pm (fun B => InjOn_M B om finTag) (fun B => by
          rw [realize_embedFm]
          have harg : (fun k : Fin 2 => (Fin.snoc ![finTag] B : Fin 2 → M)
              ((![⟨1, by omega⟩, ⟨0, by omega⟩] : Fin 2 → Fin 2) k)) = ![B, finTag] := by
            funext k; fin_cases k <;> simp [snoc_lt, snoc_eq]
          exact (Iff.of_eq (congrArg (injOmFm.Realize Empty.elim) harg)).trans (hreal_injOm B))
      have hUm : ∀ B : M, Mem B Um ↔ Mem B Test ∧ (val code B = m ∨ Mem (val code B) m) ∧ InjOn_M B om finTag := fun B => by
        rw [hUm0 B, hPm B, mem_succ_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2.elim Or.inr Or.inl, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2.elim Or.inr Or.inl⟩, h3⟩⟩
      by_cases hUe : Um = emp
      · refine ⟨z0, hz0m, (hreal_split m z0 hz0m).mpr fun B hBT hBi hBm => ?_⟩
        exact (ax_emptyset hM B (hUe ▸ (hUm B).mpr ⟨hBT, hBm, hBi⟩)).elim
      · -- Um is nonempty and countable -> build surjection Bseq : om → Um.
        have hUm_sub : Sub Um Pm := fun B hB => (hPm B).mpr ⟨((hUm B).mp hB).1,
          (mem_succ_iff hM m _).mpr (((hUm B).mp hB).2.1.elim Or.inr Or.inl)⟩
        have hUm_c : Countable_M Um := by
          obtain ⟨fc, hfcm, hfv⟩ := restrict_exists hM code Test ω₁ Um hcode.1 (fun B hB => ((hUm B).mp hB).1)
          have hfcf := ((mem_funSpace_iff hM Um ω₁ fc).mp hfcm).2
          have hfc_to : InjOn_M fc Um (succ hM m) :=
            ⟨fun B hB => ⟨val fc B, by rw [hfv B hB]; exact ((hPm B).mp (hUm_sub B hB)).2,
              app_val_of_funcOn hfcf hB, fun y hy => (val_eq_of_app hfcf hB hy).symm⟩,
             fun B1 h1 B2 h2 y _ a1 a2 => by
              have e1 : y = val code B1 := (val_eq_of_app hfcf h1 a1).symm.trans (hfv B1 h1)
              have e2 : y = val code B2 := (val_eq_of_app hfcf h2 a2).symm.trans (hfv B2 h2)
              exact hcode.2 B1 ((hUm B1).mp h1).1 B2 ((hUm B2).mp h2).1 (val code B1)
                (val_mem_cod hcode.1 ((hUm B1).mp h1).1) (app_val_of_funcOn hcode.1 ((hUm B1).mp h1).1)
                ((e1.symm.trans e2) ▸ app_val_of_funcOn hcode.1 ((hUm B2).mp h2).1)⟩
          exact countable_of_inj hM ⟨fc, hfc_to⟩ (countable_Iic_ω₁ hM hω₁ hm)
        obtain ⟨u0, hu0⟩ : ∃ u0 : M, Mem u0 Um := by
          by_contra hno
          exact hUe (ax_ext hM Um emp fun z => ⟨fun hz => (hno ⟨z, hz⟩).elim, fun hz => (ax_emptyset hM z hz).elim⟩)
        obtain ⟨ginj, hginj⟩ := hUm_c
        -- Params: ![ginj, Um, u0], n at 3, B at 4.
        let bFm2 : Fm :=
          orF (andF (memF (varT 4) (varT 1)) (app (varT 0) (varT 4) (varT 3)))
              (andF (notF (exIn (varT 1) fun u => app (varT 0) (varT u) (varT 3))) (eqF (varT 4) (varT 2)))
        obtain ⟨Bseq, hBseqm, hBseqv⟩ := mk_fun_of_graph hM om Um bFm2 ![ginj, Um, u0]
          (fun n B => (Mem B Um ∧ App ginj B n) ∨ ((¬ ∃ u : M, Mem u Um ∧ App ginj u n) ∧ B = u0))
          (fun n B => by
            simp only [bFm2, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
              realize_orF, realize_andF, realize_memF, realize_app, realize_notF,
              BoundedFormula.realize_ex, realize_exF, realize_eqF,
              realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (0:ℕ) < 6 by omega),
              realize_varT_lt (show (1:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
              realize_varT_lt (show (2:ℕ) < 5 by omega),
              realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
              realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
              snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
              snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
              snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
              snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
              snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
              snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
              snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
              snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
              snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
              snoc_eq]; simp)
          (fun n hn => by
            by_cases hex : ∃ u : M, Mem u Um ∧ App ginj u n
            · obtain ⟨u, hu, hun⟩ := hex
              exact ⟨u, Or.inl ⟨hu, hun⟩, fun B hB => hB.elim
                (fun ⟨hB', hBn⟩ => hginj.2 B hB' u hu n hn hBn hun)
                (fun ⟨hnex, _⟩ => (hnex ⟨u, hu, hun⟩).elim)⟩
            · exact ⟨u0, Or.inr ⟨hex, rfl⟩, fun B hB => hB.elim (fun h => (hex ⟨B, h.1, h.2⟩).elim) And.right⟩)
          (fun _ B _ hB => hB.elim And.left fun ⟨_, he⟩ => he ▸ hu0)
        have hBseqf := ((mem_funSpace_iff hM om Um Bseq).mp hBseqm).2
        have hBseq_surj : ∀ B : M, Mem B Um → ∃ n : M, Mem n om ∧ val Bseq n = B := fun B hB => by
          refine ⟨val ginj B, val_mem_cod hginj.1 hB, ?_⟩
          rcases hBseqv (val ginj B) (val_mem_cod hginj.1 hB) with ⟨hB', hBn⟩ | ⟨hnex, _⟩
          · exact hginj.2 _ hB' B hB _ (val_mem_cod hginj.1 hB) hBn (app_val_of_funcOn hginj.1 hB)
          · exact (hnex ⟨B, hB, app_val_of_funcOn hginj.1 hB⟩).elim
        -- Build step : prod om Patch → prod om Patch via choice_fn hM Patch.
        obtain ⟨chP, hchP, hchP_spec⟩ := choice_fn hM Patch
        have hchPf := ((mem_funSpace_iff hM _ Patch chP).mp hchP).2
        let stFm : Fm :=
          exIn omT fun n => exIn (varT 3) fun a =>
            andF (eqF (varT 5) (pairT (varT n) (varT a)))
            (exIn omT fun sn => andF (allF fun z => iffF (memF (varT z) (varT sn)) (orF (memF (varT z) (varT n)) (eqF (varT z) (varT n))))
              (exF fun b => andF (eqF (varT 6) (pairT (varT sn) (varT b)))
                (exF fun S => andF
                  (allF fun c => iffF (memF (varT c) (varT S))
                    (andF (memF (varT c) (varT 3))
                      (andF (embedFm isExtendsFm (![⟨8, by omega⟩, ⟨12, by omega⟩] : Fin 2 → Fin 13))
                            (exF fun Bn => andF (app (varT 2) (varT n) (varT Bn))
                              (embedFm isForcesFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14))))))
                  (app (varT 4) (varT S) (varT b)))))
        -- Params: ![evF, cols, Bseq, Patch, chP], x at 5, y at 6.
        let isSt (x y : M) : Prop :=
          ∃ n a : M, Mem n om ∧ Mem a Patch ∧ x = pair n a ∧
            ∃ b S : M, y = pair (succ hM n) b ∧
              (∀ c : M, Mem c S ↔ Mem c Patch ∧ Extends_M a c ∧ Forces_M hM ω₁ c (val Bseq n)) ∧
              App chP S b
        have hSt_tot : ∀ n a : M, Mem n om → Mem a Patch →
            ∃ S : M, (∀ c : M, Mem c S ↔ Mem c Patch ∧ Extends_M a c ∧ Forces_M hM ω₁ c (val Bseq n)) ∧
              Mem S (pow Patch) ∧ S ≠ emp := fun n a hn ha => by
          obtain ⟨d, b, hd, hb, rfl⟩ := (mem_prod_iff hM finTag cols a).mp ha
          have hBn_m : Mem (val Bseq n) Um := val_mem_cod hBseqf hn
          obtain ⟨hBnT, _, hBnI⟩ := (hUm _).mp hBn_m
          -- Params: ![evF, cols, a, Bseq, n], c at 5.
          let fPred5 : L.BoundedFormula Empty 6 :=
            (andF (embedFm isExtendsFm (![⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 6))
                  (exF fun Bn => andF (app (varT 3) (varT 4) (varT Bn))
                    (embedFm isForcesFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7)))) 6
          obtain ⟨S, hS0⟩ := sep_exists hM fPred5 ![evF, cols, pair d b, Bseq, n] Patch
          have hS : ∀ c : M, Mem c S ↔ Mem c Patch ∧ Extends_M (pair d b) c ∧ Forces_M hM ω₁ c (val Bseq n) := fun c =>
            (hS0 c).trans (and_congr_right fun hc => by
              simp only [fPred5, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
                realize_andF, realize_embedFm, BoundedFormula.realize_ex, realize_exF, realize_app,
                realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
                realize_varT_lt (show (6:ℕ) < 7 by omega),
                snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
                snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
                snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
                snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, snoc_eq]
              have he_arg : (fun k : Fin 2 => (Fin.snoc ![evF, cols, pair d b, Bseq, n] c : Fin 6 → M)
                  ((![⟨2, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 6) k)) = ![pair d b, c] := by
                funext k; fin_cases k <;> simp [snoc_lt, snoc_eq]
              refine and_congr ((Iff.of_eq (congrArg (isExtendsFm.Realize Empty.elim) he_arg)).trans
                (realize_isExtendsFm hM ha hc)) ?_
              constructor
              · rintro ⟨Bn, hBn, hf⟩
                have heq : Bn = val Bseq n := (val_eq_of_app hBseqf hn hBn).symm; subst heq
                have hf_arg : (fun k : Fin 4 => (Fin.snoc (Fin.snoc ![evF, cols, pair d b, Bseq, n] c) (val Bseq n) : Fin 7 → M)
                    ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7) k)) =
                    ![evF, cols, c, val Bseq n] := by
                  funext k; fin_cases k <;> simp [snoc_lt, snoc_eq]
                exact (realize_isForcesFm hM hc hBnT).mp (by rwa [hf_arg] at hf)
              · intro hf
                refine ⟨val Bseq n, app_val_of_funcOn hBseqf hn, ?_⟩
                have hf_arg : (fun k : Fin 4 => (Fin.snoc (Fin.snoc ![evF, cols, pair d b, Bseq, n] c) (val Bseq n) : Fin 7 → M)
                    ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : Fin 4 → Fin 7) k)) =
                    ![evF, cols, c, val Bseq n] := by
                  funext k; fin_cases k <;> simp [snoc_lt, snoc_eq]
                change isForcesFm.Realize _ _; rw [hf_arg]
                exact (realize_isForcesFm hM hc hBnT).mpr hf)
          obtain ⟨d', b', hd', hb', hsub, hag, hfor⟩ := force_split_1170 hM hd hb hBnI
          have hmem' : Mem (pair d' b') Patch := (pair_mem_prod_iff hM finTag cols d' b').mpr ⟨hd', hb'⟩
          have hS_ne : S ≠ emp := fun he => ax_emptyset hM (pair d' b') (he ▸ (hS _).mpr
            ⟨hmem', ⟨d, b, d', b', rfl, rfl, hsub, hag⟩, ⟨d', b', rfl, fun g hgm => hfor g ((mem_funSpace_iff hM Tag Two g).mp hgm).2⟩⟩)
          exact ⟨S, hS, (ax_pow hM Patch S).mpr fun c hc => ((hS c).mp hc).1, hS_ne⟩
        obtain ⟨step, hstepm, hstepv⟩ := mk_fun_of_graph hM (prod hM om Patch) (prod hM om Patch)
          stFm ![evF, cols, Bseq, Patch, chP] isSt
          (fun x y => by
            let ps : Fin 5 → M := ![evF, cols, Bseq, Patch, chP]
            have hps0 : ps ⟨0, by omega⟩ = evF := rfl
            have hps1 : ps ⟨1, by omega⟩ = cols := rfl
            have hps2 : ps ⟨2, by omega⟩ = Bseq := rfl
            have hps3 : ps ⟨3, by omega⟩ = Patch := rfl
            have hps4 : ps ⟨4, by omega⟩ = chP := rfl
            change (stFm 7).Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) ↔ _
            simp only [stFm, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
              BoundedFormula.realize_ex, realize_exF, realize_andF, realize_eqF,
              realize_pairT, realize_allF, realize_iffF, realize_memF, realize_orF,
              realize_omT, realize_embedFm, realize_app,
              realize_varT_lt (show (3:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
              realize_varT_lt (show (7:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 11 by omega),
              realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
              realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (11:ℕ) < 12 by omega),
              realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (13:ℕ) < 14 by omega),
              realize_varT_lt (show (2:ℕ) < 14 by omega), realize_varT_lt (show (3:ℕ) < 13 by omega),
              realize_varT_lt (show (4:ℕ) < 12 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
              realize_varT_lt (show (6:ℕ) < 11 by omega), realize_varT_lt (show (7:ℕ) < 14 by omega),
              realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
              realize_varT_lt (show (10:ℕ) < 12 by omega), realize_varT_lt (show (11:ℕ) < 13 by omega),
              realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (13:ℕ) < 14 by omega),
              snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega),
              snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
              snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
              snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
              snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
              snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
              snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
              snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
              snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
              snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
              snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
              snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
              snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
              snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
              snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
              snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
              snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
              snoc_lt _ _ (show (4:ℕ) < 12 by omega) (show (4:ℕ) < 11 by omega),
              snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
              snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
              snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
              snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
              snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
              snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
              snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
              snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
              snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
              snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
              snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
              snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
              snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
              snoc_lt _ _ (show (7:ℕ) < 14 by omega) (show (7:ℕ) < 13 by omega),
              snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
              snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
              snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
              snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
              snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
              snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
              snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
              snoc_eq, hps2, hps3, hps4, isSt]
            refine exists_congr fun n => ?_
            have hsn_iff : ∀ sn : M,
                (∀ z : M, Mem z sn ↔ Mem z n ∨ z = n) ↔ sn = succ hM n := fun sn =>
              ⟨fun h => ax_ext hM sn (succ hM n) fun z => (h z).trans (mem_succ_iff hM n z).symm,
               fun h => h ▸ fun z => mem_succ_iff hM n z⟩
            constructor
            · rintro ⟨hn, a, ha, hx, sn, _, hsn, b, hy, S, hS, hb⟩
              have hBnT : Mem (val Bseq n) Test := ((hUm _).mp (val_mem_cod hBseqf hn)).1
              have hsne : sn = succ hM n := (hsn_iff sn).mp hsn; subst hsne
              refine ⟨a, hn, ha, hx, b, S, hy, fun c => (hS c).trans (and_congr_right fun hc => ?_), hb⟩
              let ys : Fin 13 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) n) a) (succ hM n)) b) S) c
              have he_arg : (fun k : Fin 2 => ys ((![⟨8, by omega⟩, ⟨12, by omega⟩] : Fin 2 → Fin 13) k)) = ![a, c] := by
                funext k; fin_cases k <;> simp [ys, snoc_lt, snoc_eq] <;> rfl
              refine and_congr ((Iff.of_eq (congrArg (isExtendsFm.Realize Empty.elim) he_arg)).trans (realize_isExtendsFm hM ha hc)) ?_
              constructor
              · rintro ⟨Bn, hBn, hf⟩
                have heq : Bn = val Bseq n := (val_eq_of_app hBseqf hn hBn).symm; subst heq
                let zs : Fin 14 → M := Fin.snoc ys (val Bseq n)
                have hf_arg : (fun k : Fin 4 => zs ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) k)) = ![evF, cols, c, val Bseq n] := by
                  funext k; fin_cases k <;> simp [zs, ys, snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps1 | rfl
                exact (realize_isForcesFm hM hc hBnT).mp (hf_arg ▸ hf)
              · intro hf
                refine ⟨val Bseq n, app_val_of_funcOn hBseqf hn, ?_⟩
                let zs : Fin 14 → M := Fin.snoc ys (val Bseq n)
                have hf_arg : (fun k : Fin 4 => zs ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) k)) = ![evF, cols, c, val Bseq n] := by
                  funext k; fin_cases k <;> simp [zs, ys, snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps1 | rfl
                exact (hf_arg.symm : ![evF, cols, c, val Bseq n] = _) ▸ (realize_isForcesFm hM hc hBnT).mpr hf
            · rintro ⟨a, hn, ha, hx, b, S, hy, hS, hb⟩
              have hBnT : Mem (val Bseq n) Test := ((hUm _).mp (val_mem_cod hBseqf hn)).1
              refine ⟨hn, a, ha, hx, succ hM n, om_succ_mem hM hn, (hsn_iff _).mpr rfl, b, hy, S, fun c => (hS c).trans (and_congr_right fun hc => ?_), hb⟩
              let ys : Fin 13 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) n) a) (succ hM n)) b) S) c
              have he_arg : (fun k : Fin 2 => ys ((![⟨8, by omega⟩, ⟨12, by omega⟩] : Fin 2 → Fin 13) k)) = ![a, c] := by
                funext k; fin_cases k <;> simp [ys, snoc_lt, snoc_eq] <;> rfl
              refine and_congr ((realize_isExtendsFm hM ha hc).symm.trans (Iff.of_eq (congrArg (isExtendsFm.Realize Empty.elim) he_arg.symm))) ?_
              constructor
              · intro hf
                refine ⟨val Bseq n, app_val_of_funcOn hBseqf hn, ?_⟩
                let zs : Fin 14 → M := Fin.snoc ys (val Bseq n)
                have hf_arg : (fun k : Fin 4 => zs ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) k)) = ![evF, cols, c, val Bseq n] := by
                  funext k; fin_cases k <;> simp [zs, ys, snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps1 | rfl
                exact (hf_arg.symm : ![evF, cols, c, val Bseq n] = _) ▸ (realize_isForcesFm hM hc hBnT).mpr hf
              · rintro ⟨Bn, hBn, hf⟩
                have heq : Bn = val Bseq n := (val_eq_of_app hBseqf hn hBn).symm; subst heq
                let zs : Fin 14 → M := Fin.snoc ys (val Bseq n)
                have hf_arg : (fun k : Fin 4 => zs ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 4 → Fin 14) k)) = ![evF, cols, c, val Bseq n] := by
                  funext k; fin_cases k <;> simp [zs, ys, snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps1 | rfl
                exact (realize_isForcesFm hM hc hBnT).mp (hf_arg ▸ hf))
          (fun x hx => by
            obtain ⟨n, a, hn, ha, rfl⟩ := (mem_prod_iff hM om Patch x).mp hx
            obtain ⟨S, hS, hSpow, hSne⟩ := hSt_tot n a hn ha
            have hSdom : Mem S (sdiff hM (pow Patch) (sing hM emp)) :=
              (mem_sdiff_iff hM _ _ S).mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
            refine ⟨pair (succ hM n) (val chP S),
              ⟨n, a, hn, ha, rfl, val chP S, S, rfl, hS, app_val_of_funcOn hchPf hSdom⟩,
              fun y ⟨n', a', _, _, he, b', S', hy', hS', hb'⟩ => by
                obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
                have hSeq : S' = S := ax_ext hM S' S fun c => (hS' c).trans (hS c).symm
                rw [hy', val_eq_of_app hchPf hSdom (hSeq ▸ hb')]⟩)
          (fun x y hx ⟨n, a, hn, ha, he, b, S, hy', hS, hb⟩ => by
            obtain ⟨S', hS', hSpow, hSne⟩ := hSt_tot n a hn ha
            have hSeq : S = S' := ax_ext hM S S' fun c => (hS c).trans (hS' c).symm
            have hSdom : Mem S' (sdiff hM (pow Patch) (sing hM emp)) :=
              (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
            rw [hy']; exact (pair_mem_prod_iff hM om Patch _ b).mpr
              ⟨om_succ_mem hM hn, (val_eq_of_app hchPf hSdom (hSeq ▸ hb)) ▸ val_mem_cod hchPf hSdom⟩)
        have hstepf := ((mem_funSpace_iff hM _ _ step).mp hstepm).2
        have hp0_m : Mem (pair emp z0) Patch :=
          (pair_mem_prod_iff hM finTag cols emp z0).mpr ⟨(mem_finsetSet_iff hM Tag emp).mpr (finset_emp hM Tag), hz0m⟩
        obtain ⟨raw, hrawm, hraw0, hraws⟩ := natRec_exists hM (prod hM om Patch) (pair emp (pair emp z0)) step
          ((pair_mem_prod_iff hM om Patch emp _).mpr ⟨om_zero hM, hp0_m⟩) hstepf
        have hrawf := ((mem_funSpace_iff hM om (prod hM om Patch) raw).mp hrawm).2
        -- Extract chain : om → Patch (second projection of raw).
        obtain ⟨chain, hchainm, hchainv⟩ := mk_fun_of_graph hM om Patch
          (exIn omT fun k => app (varT 0) (varT 1) (pairT (varT k) (varT 2))) ![raw]
          (fun n a => ∃ k : M, Mem k om ∧ App raw n (pair k a))
          (fun n a => by
            simp [exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
              realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
              realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
              snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
              snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
              snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
          (fun n hn => by
            obtain ⟨k, a, hk, ha, he⟩ := (mem_prod_iff hM om Patch _).mp (val_mem_cod hrawf hn)
            refine ⟨a, ⟨k, hk, he ▸ app_val_of_funcOn hrawf hn⟩, fun a' ⟨k', _, he'⟩ => ?_⟩
            exact ((ax_pair_inj hM _ _ _ _).mp (he.symm.trans (val_eq_of_app hrawf hn he'))).2.symm)
          (fun n a hn ⟨k, _, he⟩ => by
            obtain ⟨k', a', _, ha', he'⟩ := (mem_prod_iff hM om Patch _).mp (val_mem_cod hrawf hn)
            exact ((ax_pair_inj hM _ _ _ _).mp (he'.symm.trans (val_eq_of_app hrawf hn he))).2 ▸ ha')
        have hchainf := ((mem_funSpace_iff hM om Patch chain).mp hchainm).2
        have hfst_raw : ∀ n : M, Mem n om → val raw n = pair n (val chain n) := by
          let fFm : Fm := exIn (varT 1) fun a => app (varT 0) (varT 2) (pairT (varT 2) (varT a))
          have h0 := om_induct_in hM fFm ![raw, Patch] (fun n => ∃ a : M, Mem a Patch ∧ App raw n (pair n a))
            (fun n _ => by
              simp [fFm, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
                realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
                realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
                snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
                snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
                snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega), snoc_eq])
            ⟨pair emp z0, hp0_m, hraw0 ▸ app_val_of_funcOn hrawf (om_zero hM)⟩
            (fun k hk ⟨a, ha, hka⟩ => by
              have hre := val_eq_of_app hrawf hk hka
              obtain ⟨k', a', _, _, he, b, S, hse, hS, hb⟩ := hstepv (pair k a) ((pair_mem_prod_iff hM om Patch k a).mpr ⟨hk, ha⟩)
              obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
              have hnext : val raw (succ hM k) = pair (succ hM k) b := by rw [hraws k hk, hre, hse]
              obtain ⟨S', hS', hSpow, hSne⟩ := hSt_tot k a hk ha
              have hSeq : S = S' := ax_ext hM S S' fun c => (hS c).trans (hS' c).symm
              have hSdom : Mem S' (sdiff hM (pow Patch) (sing hM emp)) :=
                (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
              exact ⟨b, (val_eq_of_app hchPf hSdom (hSeq ▸ hb)) ▸ val_mem_cod hchPf hSdom,
                hnext ▸ app_val_of_funcOn hrawf (om_succ_mem hM hk)⟩)
          intro n hn
          obtain ⟨a, _, hna⟩ := h0 n hn
          obtain ⟨k', _, he'⟩ := hchainv n hn
          have heq := (val_eq_of_app hrawf hn hna).symm.trans (val_eq_of_app hrawf hn he')
          obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp heq
          exact val_eq_of_app hrawf hn hna
        have hchain_step : ∀ n : M, Mem n om →
            Extends_M (val chain n) (val chain (succ hM n)) ∧
            Forces_M hM ω₁ (val chain (succ hM n)) (val Bseq n) := fun n hn => by
          obtain ⟨k', a', _, _, he, b, S, hse, hS, hb⟩ :=
            hstepv (val raw n) (val_mem_cod hrawf hn)
          rw [hfst_raw n hn] at he
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
          have hnext : val chain (succ hM n) = b := by
            have := (hfst_raw (succ hM n) (om_succ_mem hM hn)).symm.trans (by rw [hraws n hn, hse])
            exact ((ax_pair_inj hM _ _ _ _).mp this).2
          obtain ⟨S', hS', hSpow, hSne⟩ := hSt_tot n (val chain n) hn (val_mem_cod hchainf hn)
          have hSeq : S = S' := ax_ext hM S S' fun c => (hS c).trans (hS' c).symm
          have hSdom : Mem S' (sdiff hM (pow Patch) (sing hM emp)) :=
            (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
          have hb_mem : Mem b S := (hSeq ▸ hchP_spec S' hSpow hSne) |> fun h =>
            (val_eq_of_app hchPf hSdom (hSeq ▸ hb)) ▸ (hSeq.symm ▸ h)
          rw [hnext]; exact ((hS b).mp hb_mem).2
        obtain ⟨g, hgm, hglim⟩ := patch_limit_1170 hM hchainf (fun n hn => (hchain_step n hn).1)
        refine ⟨g, hgm, (hreal_split m g hgm).mpr fun B hBT hBi hBm => ?_⟩
        obtain ⟨n, hn, hBn⟩ := hBseq_surj B ((hUm B).mpr ⟨hBT, hBm, hBi⟩)
        obtain ⟨d, b, hce, hf⟩ := (hchain_step n hn).2
        rw [hBn] at hf
        exact hf g hgm fun w hw => hglim (succ hM n) d b w (om_succ_mem hM hn) hce hw)
  exact ⟨G, hG, fun m B hm hBT hBi hBm =>
    (hreal_split m (val G m) (val_mem_cod hG hm)).mp (hGval m hm) B hBT hBi hBm⟩

end Scheme1170B

end Erdos1170V2

