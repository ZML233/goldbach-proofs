import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Words1170

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
The test scheme under CH inside an arbitrary model M of ZFC.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Scheme1170
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Cardinal bounds under CH (e_ch : ω₁ ≃ P(ω)) -/

/-- Under CH, for any α ↪ ω₁ we have (ω → α) ↪ ω₁. -/
lemma card_seqs_ch (hM : M ⊨ ZFC) {ω₁ e_ch α : M}
    (hω₁ : IsHartogs om ω₁) (he : BijOn_M e_ch ω₁ (pow om)) (hα : Injects α ω₁) :
    Injects (funSpace hM om α) ω₁ := by
  obtain ⟨fa, hfa⟩ := hα
  -- 1. funSpace om α ↪ funSpace om ω₁ by postcomposition with fa.
  have h1 : Injects (funSpace hM om α) (funSpace hM om ω₁) := by
    let pFm : Fm :=
      allF fun z => iffF (memF (varT z) (varT 2))
        (exIn omT fun n => exF fun x => exF fun y =>
          andF (app (varT 1) (varT n) (varT x))
          (andF (app (varT 0) (varT x) (varT y))
                (eqF (varT z) (pairT (varT n) (varT y)))))
    let P (f g : M) : Prop := ∀ z : M, Mem z g ↔ ∃ n x y : M, Mem n om ∧ App f n x ∧ App fa x y ∧ z = pair n y
    obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM (funSpace hM om α) (funSpace hM om ω₁) pFm ![fa] P
      (fun f g => by
        simp only [pFm, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_allF, realize_iffF, realize_memF, BoundedFormula.realize_ex, realize_exF,
          realize_andF, realize_omT, realize_app, realize_eqF, realize_pairT,
          realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
          realize_varT_lt (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
          snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
          realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
          snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
          realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_eq, P]
        refine forall_congr' fun z => iff_congr Iff.rfl ?_
        constructor
        · rintro ⟨n, hn, x, y, hfx, hxy, hz⟩; exact ⟨n, x, y, hn, hfx, hxy, hz⟩
        · rintro ⟨n, x, y, hn, hfx, hxy, hz⟩; exact ⟨n, hn, x, y, hfx, hxy, hz⟩)
      (fun f hf => by
        obtain ⟨g, hgm, hgv⟩ := comp_exists hM ((mem_funSpace_iff hM om α f).mp hf).2 hfa.1
        have hgf := ((mem_funSpace_iff hM om ω₁ g).mp hgm).2
        have hff := ((mem_funSpace_iff hM om α f).mp hf).2
        have hPg : P f g := fun z => by
          constructor
          · intro hz
            obtain ⟨n, y, hn, hy, rfl⟩ := (mem_prod_iff hM om ω₁ z).mp (((mem_funSpace_iff hM om ω₁ g).mp hgm).1 z hz)
            have hyeq : y = val g n := (val_eq_of_app hgf hn hz).symm
            exact ⟨n, val f n, y, hn, app_val_of_funcOn hff hn, (hyeq.trans (hgv n hn)) ▸ app_val_of_funcOn hfa.1 (val_mem_cod hff hn), rfl⟩
          · rintro ⟨n, x, y, hn, hfx, hxy, rfl⟩
            have hxeq : x = val f n := (val_eq_of_app hff hn hfx).symm
            subst hxeq
            have hyeq : y = val fa (val f n) := (val_eq_of_app hfa.1 (val_mem_cod hff hn) hxy).symm
            rw [hyeq, ← hgv n hn]; exact app_val_of_funcOn hgf hn
        exact ⟨g, hPg, fun g' hPg' => ax_ext hM g' g fun z => (hPg' z).trans (hPg z).symm⟩)
      (fun f g hf hPg => by
        have hff := ((mem_funSpace_iff hM om α f).mp hf).2
        refine (mem_funSpace_iff hM om ω₁ g).mpr ⟨fun z hz => by
          obtain ⟨n, x, y, hn, hfx, hxy, rfl⟩ := (hPg z).mp hz
          have hxeq : x = val f n := (val_eq_of_app hff hn hfx).symm; subst hxeq
          exact (pair_mem_prod_iff hM om ω₁ n y).mpr ⟨hn, (val_eq_of_app hfa.1 (val_mem_cod hff hn) hxy) ▸ val_mem_cod hfa.1 (val_mem_cod hff hn)⟩,
          fun n hn => ⟨val fa (val f n), val_mem_cod hfa.1 (val_mem_cod hff hn),
            (hPg (pair n _)).mpr ⟨n, val f n, _, hn, app_val_of_funcOn hff hn, app_val_of_funcOn hfa.1 (val_mem_cod hff hn), rfl⟩,
            fun y hy => by
              obtain ⟨n', x', y', _, hfx', hxy', he⟩ := (hPg (pair n y)).mp hy
              obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
              have : x' = val f n := (val_eq_of_app hff hn hfx').symm; subst this
              exact (val_eq_of_app hfa.1 (val_mem_cod hff hn) hxy').symm⟩⟩)
    have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
    refine ⟨F, hFf, fun f₁ hf1 f₂ hf2 g hg h1 h2 => ?_⟩
    have hf1f := ((mem_funSpace_iff hM om α f₁).mp hf1).2
    have hf2f := ((mem_funSpace_iff hM om α f₂).mp hf2).2
    have e1 := (val_eq_of_app hFf hf1 h1).symm
    have e2 := (val_eq_of_app hFf hf2 h2).symm
    refine fun_ext_graph hM hf1 hf2 fun n hn => ?_
    have hm1 : Mem (pair n (val fa (val f₁ n))) g :=
      e1 ▸ (hFv f₁ hf1 _).mpr ⟨n, val f₁ n, _, hn, app_val_of_funcOn hf1f hn, app_val_of_funcOn hfa.1 (val_mem_cod hf1f hn), rfl⟩
    obtain ⟨n', x', y', _, hfx', hxy', he⟩ := (hFv f₂ hf2 _).mp (e2.symm ▸ hm1)
    obtain ⟨rfl, hyeq⟩ := (ax_pair_inj hM _ _ _ _).mp he
    have : x' = val f₂ n := (val_eq_of_app hf2f hn hfx').symm; subst this
    exact hfa.2 (val f₁ n) (val_mem_cod hf1f hn) (val f₂ n) (val_mem_cod hf2f hn)
      (val fa (val f₁ n)) (val_mem_cod hfa.1 (val_mem_cod hf1f hn))
      (app_val_of_funcOn hfa.1 (val_mem_cod hf1f hn)) (hyeq ▸ hxy')
  -- 2. funSpace om ω₁ ↪ funSpace om (pow om) by postcomposition with e_ch.
  have h2 : Injects (funSpace hM om ω₁) (funSpace hM om (pow om)) := by
    let pFm : Fm :=
      allF fun z => iffF (memF (varT z) (varT 2))
        (exIn omT fun n => exF fun x => exF fun y =>
          andF (app (varT 1) (varT n) (varT x))
          (andF (app (varT 0) (varT x) (varT y))
                (eqF (varT z) (pairT (varT n) (varT y)))))
    let P (f g : M) : Prop := ∀ z : M, Mem z g ↔ ∃ n x y : M, Mem n om ∧ App f n x ∧ App e_ch x y ∧ z = pair n y
    obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM (funSpace hM om ω₁) (funSpace hM om (pow om)) pFm ![e_ch] P
      (fun f g => by
        simp only [pFm, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_allF, realize_iffF, realize_memF, BoundedFormula.realize_ex, realize_exF,
          realize_andF, realize_omT, realize_app, realize_eqF, realize_pairT,
          realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
          realize_varT_lt (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
          snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
          realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
          snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
          realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_eq, P]
        refine forall_congr' fun z => iff_congr Iff.rfl ?_
        constructor
        · rintro ⟨n, hn, x, y, hfx, hxy, hz⟩; exact ⟨n, x, y, hn, hfx, hxy, hz⟩
        · rintro ⟨n, x, y, hn, hfx, hxy, hz⟩; exact ⟨n, hn, x, y, hfx, hxy, hz⟩)
      (fun f hf => by
        obtain ⟨g, hgm, hgv⟩ := comp_exists hM ((mem_funSpace_iff hM om ω₁ f).mp hf).2 he.1.1
        have hgf := ((mem_funSpace_iff hM om (pow om) g).mp hgm).2
        have hff := ((mem_funSpace_iff hM om ω₁ f).mp hf).2
        have hPg : P f g := fun z => by
          constructor
          · intro hz
            obtain ⟨n, y, hn, _, rfl⟩ := (mem_prod_iff hM om (pow om) z).mp (((mem_funSpace_iff hM om (pow om) g).mp hgm).1 z hz)
            have hyeq : y = val g n := (val_eq_of_app hgf hn hz).symm
            exact ⟨n, val f n, y, hn, app_val_of_funcOn hff hn, (hyeq.trans (hgv n hn)) ▸ app_val_of_funcOn he.1.1 (val_mem_cod hff hn), rfl⟩
          · rintro ⟨n, x, y, hn, hfx, hxy, rfl⟩
            have hxeq : x = val f n := (val_eq_of_app hff hn hfx).symm; subst hxeq
            have hyeq : y = val e_ch (val f n) := (val_eq_of_app he.1.1 (val_mem_cod hff hn) hxy).symm
            rw [hyeq, ← hgv n hn]; exact app_val_of_funcOn hgf hn
        exact ⟨g, hPg, fun g' hPg' => ax_ext hM g' g fun z => (hPg' z).trans (hPg z).symm⟩)
      (fun f g hf hPg => by
        have hff := ((mem_funSpace_iff hM om ω₁ f).mp hf).2
        refine (mem_funSpace_iff hM om (pow om) g).mpr ⟨fun z hz => by
          obtain ⟨n, x, y, hn, hfx, hxy, rfl⟩ := (hPg z).mp hz
          have hxeq : x = val f n := (val_eq_of_app hff hn hfx).symm; subst hxeq
          exact (pair_mem_prod_iff hM om (pow om) n y).mpr ⟨hn, (val_eq_of_app he.1.1 (val_mem_cod hff hn) hxy) ▸ val_mem_cod he.1.1 (val_mem_cod hff hn)⟩,
          fun n hn => ⟨val e_ch (val f n), val_mem_cod he.1.1 (val_mem_cod hff hn),
            (hPg (pair n _)).mpr ⟨n, val f n, _, hn, app_val_of_funcOn hff hn, app_val_of_funcOn he.1.1 (val_mem_cod hff hn), rfl⟩,
            fun y hy => by
              obtain ⟨n', x', y', _, hfx', hxy', he'⟩ := (hPg (pair n y)).mp hy
              obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he'
              have : x' = val f n := (val_eq_of_app hff hn hfx').symm; subst this
              exact (val_eq_of_app he.1.1 (val_mem_cod hff hn) hxy').symm⟩⟩)
    have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
    refine ⟨F, hFf, fun f₁ hf1 f₂ hf2 g _ h1 h2 => ?_⟩
    have hf1f := ((mem_funSpace_iff hM om ω₁ f₁).mp hf1).2
    have hf2f := ((mem_funSpace_iff hM om ω₁ f₂).mp hf2).2
    have e1 := (val_eq_of_app hFf hf1 h1).symm
    have e2 := (val_eq_of_app hFf hf2 h2).symm
    refine fun_ext_graph hM hf1 hf2 fun n hn => ?_
    have hm1 : Mem (pair n (val e_ch (val f₁ n))) g :=
      e1 ▸ (hFv f₁ hf1 _).mpr ⟨n, val f₁ n, _, hn, app_val_of_funcOn hf1f hn, app_val_of_funcOn he.1.1 (val_mem_cod hf1f hn), rfl⟩
    obtain ⟨n', x', y', _, hfx', hxy', he'⟩ := (hFv f₂ hf2 _).mp (e2.symm ▸ hm1)
    obtain ⟨rfl, hyeq⟩ := (ax_pair_inj hM _ _ _ _).mp he'
    have : x' = val f₂ n := (val_eq_of_app hf2f hn hfx').symm; subst this
    exact he.1.2 (val f₁ n) (val_mem_cod hf1f hn) (val f₂ n) (val_mem_cod hf2f hn)
      (val e_ch (val f₁ n)) (val_mem_cod he.1.1 (val_mem_cod hf1f hn))
      (app_val_of_funcOn he.1.1 (val_mem_cod hf1f hn)) (hyeq ▸ hxy')
  -- 3. funSpace om (pow om) ↪ pow (prod om om) via f ↦ {⟨n, k⟩ ∈ om × om | k ∈ f(n)}.
  have h3 : Injects (funSpace hM om (pow om)) (pow (prod hM om om)) := by
    let pFm : Fm :=
      allF fun z => iffF (memF (varT z) (varT 1))
        (exIn omT fun n => exIn omT fun k =>
          andF (eqF (varT z) (pairT (varT n) (varT k)))
               (exF fun s => andF (app (varT 0) (varT n) (varT s)) (memF (varT k) (varT s))))
    let P (f S : M) : Prop := ∀ z : M, Mem z S ↔ ∃ n k : M, Mem n om ∧ Mem k om ∧ z = pair n k ∧ Mem k (val f n)
    obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM (funSpace hM om (pow om)) (pow (prod hM om om)) pFm Fin.elim0
      (fun f S => ∀ z : M, Mem z S ↔ ∃ n k : M, Mem n om ∧ Mem k om ∧ z = pair n k ∧ ∃ s : M, App f n s ∧ Mem k s)
      (fun f S => by
        simp only [pFm, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_allF, realize_iffF, realize_memF, BoundedFormula.realize_ex, realize_exF,
          realize_andF, realize_omT, realize_eqF, realize_pairT, realize_app,
          realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 3 by omega),
          realize_varT_lt (show (2:ℕ) < 3 by omega),
          realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
          realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
          realize_varT_lt (show (3:ℕ) < 6 by omega),
          realize_varT_lt (show (4:ℕ) < 5 by omega),
          realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
          snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
          realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_eq]
        refine forall_congr' fun z => iff_congr Iff.rfl ?_
        constructor
        · rintro ⟨n, hn, k, hk, hz, s, hfs, hks⟩; exact ⟨n, k, hn, hk, hz, s, hfs, hks⟩
        · rintro ⟨n, k, hn, hk, hz, s, hfs, hks⟩; exact ⟨n, hn, k, hk, hz, s, hfs, hks⟩)
      (fun f _ => by
        obtain ⟨S, hS⟩ := sep_Fm hM
          (exIn omT fun n => exIn omT fun k =>
            andF (eqF (varT 1) (pairT (varT n) (varT k)))
                 (exF fun s => andF (app (varT 0) (varT n) (varT s)) (memF (varT k) (varT s))))
          ![f] (prod hM om om)
          (fun z => ∃ n k : M, Mem n om ∧ Mem k om ∧ z = pair n k ∧ ∃ s : M, App f n s ∧ Mem k s)
          (fun z => by
            simp only [exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
              BoundedFormula.realize_ex, realize_exF, realize_andF, realize_memF,
              realize_omT, realize_eqF, realize_pairT, realize_app,
              realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
              realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
              realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
              realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
              snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
              realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
              snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
              snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
              snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
              snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
              snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
              snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
              snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
              snoc_eq]
            constructor
            · rintro ⟨n, hn, k, hk, hz, hs⟩; exact ⟨n, k, hn, hk, hz, hs⟩
            · rintro ⟨n, k, hn, hk, hz, hs⟩; exact ⟨n, hn, k, hk, hz, hs⟩)
        have hS' : ∀ z : M, Mem z S ↔ ∃ n k : M, Mem n om ∧ Mem k om ∧ z = pair n k ∧ ∃ s : M, App f n s ∧ Mem k s :=
          fun z => (hS z).trans ⟨fun ⟨_, n, k, hn, hk, hz, s, hfs, hks⟩ => ⟨n, k, hn, hk, hz, s, hfs, hks⟩,
            fun ⟨n, k, hn, hk, he, s, hfs, hks⟩ =>
              ⟨he ▸ (pair_mem_prod_iff hM om om n k).mpr ⟨hn, hk⟩, n, k, hn, hk, he, s, hfs, hks⟩⟩
        exact ⟨S, hS', fun S' hS'' => ax_ext hM S' S fun z => (hS'' z).trans (hS' z).symm⟩)
      (fun _ S _ hS => (ax_pow hM _ S).mpr fun z hz => by
        obtain ⟨n, k, hn, hk, rfl, _⟩ := (hS z).mp hz
        exact (pair_mem_prod_iff hM om om n k).mpr ⟨hn, hk⟩)
    have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
    refine ⟨F, hFf, fun f₁ hf1 f₂ hf2 S _ h1 h2 => ?_⟩
    have hf1f := ((mem_funSpace_iff hM om (pow om) f₁).mp hf1).2
    have hf2f := ((mem_funSpace_iff hM om (pow om) f₂).mp hf2).2
    have e1 := (val_eq_of_app hFf hf1 h1).symm
    have e2 := (val_eq_of_app hFf hf2 h2).symm
    refine fun_ext_graph hM hf1 hf2 fun n hn => ax_ext hM _ _ fun k => ?_
    constructor
    · intro hk
      have hk_om := (ax_pow hM om _).mp (val_mem_cod hf1f hn) k hk
      have hmem : Mem (pair n k) S := e1 ▸ (hFv f₁ hf1 _).mpr ⟨n, k, hn, hk_om, rfl, val f₁ n, app_val_of_funcOn hf1f hn, hk⟩
      obtain ⟨n', k', _, _, he, s, hfs, hks⟩ := (hFv f₂ hf2 _).mp (e2.symm ▸ hmem)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      have : s = val f₂ n := (val_eq_of_app hf2f hn hfs).symm; rwa [← this]
    · intro hk
      have hk_om := (ax_pow hM om _).mp (val_mem_cod hf2f hn) k hk
      have hmem : Mem (pair n k) S := e2 ▸ (hFv f₂ hf2 _).mpr ⟨n, k, hn, hk_om, rfl, val f₂ n, app_val_of_funcOn hf2f hn, hk⟩
      obtain ⟨n', k', _, _, he, s, hfs, hks⟩ := (hFv f₁ hf1 _).mp (e1.symm ▸ hmem)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      have : s = val f₁ n := (val_eq_of_app hf1f hn hfs).symm; rwa [← this]
  -- 4. pow (prod om om) ↪ pow om via om_prod_self_inj_ZFC.
  have h4 : Injects (pow (prod hM om om)) (pow om) := by
    obtain ⟨fp, hfp⟩ := om_prod_self_inj_ZFC hM
    let pFm : Fm :=
      allF fun y => iffF (memF (varT y) (varT 2))
        (exIn (varT 1) fun p => app (varT 0) (varT p) (varT y))
    obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM (pow (prod hM om om)) (pow om) pFm ![fp]
      (fun X Y => ∀ y : M, Mem y Y ↔ ∃ p : M, Mem p X ∧ App fp p y)
      (fun X Y => by
        simp only [pFm, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_allF, realize_iffF, realize_memF, realize_exF, realize_andF, realize_app,
          realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
          realize_varT_lt (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
          realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
          realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
          realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_eq]; exact Iff.rfl)
      (fun X hX => by
        obtain ⟨Y, hY⟩ := image_exists hM hfp.1 X ((ax_pow hM _ X).mp hX)
        have hY' : ∀ y : M, Mem y Y ↔ ∃ p : M, Mem p X ∧ App fp p y := fun y =>
          (hY y).trans (exists_congr fun p => and_congr_right fun hp =>
            ⟨fun h => h ▸ app_val_of_funcOn hfp.1 ((ax_pow hM _ X).mp hX p hp),
             fun h => val_eq_of_app hfp.1 ((ax_pow hM _ X).mp hX p hp) h⟩)
        exact ⟨Y, hY', fun Y' hY'' => ax_ext hM Y' Y fun y => (hY'' y).trans (hY' y).symm⟩)
      (fun X Y hX hY => (ax_pow hM om Y).mpr fun y hy => by
        obtain ⟨p, hp, hpy⟩ := (hY y).mp hy
        have hpp := (ax_pow hM _ X).mp hX p hp
        exact (val_eq_of_app hfp.1 hpp hpy) ▸ val_mem_cod hfp.1 hpp)
    have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
    refine ⟨F, hFf, fun X1 hX1 X2 hX2 Y _ h1 h2 => ax_ext hM X1 X2 fun p => ?_⟩
    have e1 := (val_eq_of_app hFf hX1 h1).symm
    have e2 := (val_eq_of_app hFf hX2 h2).symm
    constructor
    · intro hp1
      have hpp := (ax_pow hM _ X1).mp hX1 p hp1
      have hmem : Mem (val fp p) Y := e1 ▸ (hFv X1 hX1 _).mpr ⟨p, hp1, app_val_of_funcOn hfp.1 hpp⟩
      obtain ⟨p', hp2, hpy⟩ := (hFv X2 hX2 _).mp (e2.symm ▸ hmem)
      have heq := hfp.2 p' ((ax_pow hM _ X2).mp hX2 p' hp2) p hpp (val fp p) (val_mem_cod hfp.1 hpp)
        hpy (app_val_of_funcOn hfp.1 hpp)
      rwa [← heq]
    · intro hp2
      have hpp := (ax_pow hM _ X2).mp hX2 p hp2
      have hmem : Mem (val fp p) Y := e2 ▸ (hFv X2 hX2 _).mpr ⟨p, hp2, app_val_of_funcOn hfp.1 hpp⟩
      obtain ⟨p', hp1, hpy⟩ := (hFv X1 hX1 _).mp (e1.symm ▸ hmem)
      have heq := hfp.2 p' ((ax_pow hM _ X1).mp hX1 p' hp1) p hpp (val fp p) (val_mem_cod hfp.1 hpp)
        hpy (app_val_of_funcOn hfp.1 hpp)
      rwa [← heq]
  -- 5. pow om ↪ ω₁ via inverse of e_ch.
  obtain ⟨ei, _, hei, _, _⟩ := inv_func_on_exists hM he
  have h5 : Injects (pow om) ω₁ := ⟨ei, hei.1⟩
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  obtain ⟨f3, hf3⟩ := h3
  obtain ⟨f4, hf4⟩ := h4
  obtain ⟨f5, hf5⟩ := h5
  obtain ⟨f12, hf12⟩ := inj_trans hf1 hf2 hM
  obtain ⟨f123, hf123⟩ := inj_trans hf12 hf3 hM
  obtain ⟨f1234, hf1234⟩ := inj_trans hf123 hf4 hM
  exact inj_trans hf1234 hf5 hM

lemma words_inj_ω₁ (hM : M ⊨ ZFC) {ω₁ e_ch : M}
    (hω₁ : IsHartogs om ω₁) (he : BijOn_M e_ch ω₁ (pow om)) :
    Injects (wordsSet hM ω₁) ω₁ := by
  let words := wordsSet hM ω₁
  let seqs := funSpace hM om ω₁
  -- Params: 0=ω₁, 1=w, 2=z; bound: 3=n, 4=f, 5=g.
  let pFm : Fm :=
    exF fun n => exF fun f =>
      andF (eqF (varT 1) (pairT (varT n) (varT f)))
      (exF fun g => andF (eqF (varT 2) (pairT (varT n) (varT g)))
        (andF (allIn (varT g) fun z => exIn omT fun i => exIn (varT 0) fun x => eqF (varT z) (pairT (varT i) (varT x)))
        (andF (functionOn (varT g) omT (varT 0))
        (andF (allIn (varT n) fun i => allF fun x => impF (app (varT f) (varT i) (varT x)) (app (varT g) (varT i) (varT x)))
              (allIn omT fun i => impF (notF (memF (varT i) (varT n))) (app (varT g) (varT i) empT))))))
  let P (w z : M) : Prop :=
    ∃ n f g : M, w = pair n f ∧ z = pair n g ∧ Mem g seqs ∧
      (∀ i x : M, Mem i n → App f i x → App g i x) ∧
      (∀ i : M, Mem i om → ¬ Mem i n → App g i emp)
  obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM words (prod hM om seqs) pFm ![ω₁] P
    (fun w z => by
      simp only [pFm, exF, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_exF, realize_andF, realize_eqF, realize_pairT,
        realize_allF, realize_impF, realize_memF, realize_app, realize_omT,
        realize_notF, realize_empT, functionOn,
        realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (0:ℕ) < 7 by omega),
        realize_varT_lt (show (0:ℕ) < 8 by omega),
        realize_varT_lt (show (5:ℕ) < 9 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        Matrix.cons_val_zero,
        realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
        realize_varT_lt (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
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
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_eq, P]
      dsimp only [seqs]
      simp only [FuncOn, mem_funSpace_iff, mem_prod_iff, Sub]
      constructor
      · rintro ⟨n, f, hw, g, hz, hsub, hfun, hL, hR⟩
        exact ⟨n, f, g, hw, hz, ⟨fun z hz' => by obtain ⟨i, hi, x, hx, he⟩ := hsub z hz'; exact ⟨i, x, hi, hx, he⟩, hfun⟩,
          fun i x hi hfx => hL i hi x hfx, hR⟩
      · rintro ⟨n, f, g, hw, hz, ⟨hsub, hfun⟩, hL, hR⟩
        exact ⟨n, f, hw, g, hz, fun z hz' => by obtain ⟨i, x, hi, hx, he⟩ := hsub z hz'; exact ⟨i, hi, x, hx, he⟩, hfun,
          fun i hi x hfx => hL i x hi hfx, hR⟩)
    (fun w hw => by
      have hwi := isWord_of_mem hM hw
      set n := wlen hM (A := ω₁) w
      set f := wfn hM (A := ω₁) w
      have hff := ((mem_funSpace_iff hM n ω₁ f).mp hwi.2.1).2
      have h01 : Mem emp ω₁ := by
        rcases ord_trichotomy_all hM (ord_emp hM) hω₁.1 with he | hlt | hgt
        · exfalso; exact ax_emptyset hM om (he ▸ om_lt_ω₁ hM hω₁)
        · exact hlt
        · exact (ax_emptyset hM ω₁ hgt).elim
      let gFm : Fm :=
        orF (andF (memF (varT 2) (varT 1)) (app (varT 0) (varT 2) (varT 3)))
            (andF (notF (memF (varT 2) (varT 1))) (eqF (varT 3) empT))
      obtain ⟨g, hgm, hgv⟩ := mk_fun_of_graph hM om ω₁ gFm ![f, n]
        (fun i x => (Mem i n ∧ App f i x) ∨ (¬ Mem i n ∧ x = emp))
        (fun i x => by
          simp only [gFm, realize_orF, realize_andF, realize_memF, realize_app,
            realize_notF, realize_eqF, realize_empT,
            realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
            realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
            realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
            snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
            snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
            snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
            snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, snoc_eq]; simp)
        (fun i _ => by
          by_cases hin : Mem i n
          · exact ⟨val f i, Or.inl ⟨hin, app_val_of_funcOn hff hin⟩, fun x hx =>
              hx.elim (fun ⟨_, hfx⟩ => (val_eq_of_app hff hin hfx).symm) (fun ⟨hn, _⟩ => (hn hin).elim)⟩
          · exact ⟨emp, Or.inr ⟨hin, rfl⟩, fun x hx =>
              hx.elim (fun ⟨h, _⟩ => (hin h).elim) And.right⟩)
        (fun i x _ hx => hx.elim
          (fun ⟨hin, hfx⟩ => (val_eq_of_app hff hin hfx) ▸ val_mem_cod hff hin)
          (fun ⟨_, he⟩ => he ▸ h01))
      have hgf := ((mem_funSpace_iff hM om ω₁ g).mp hgm).2
      have hPw : P w (pair n g) := ⟨n, f, g, hwi.2.2, rfl, hgm,
        fun i x hin hfx => by
          have h1 : val g i = x := by
            rcases hgv i (ord_trans (om_isOrd hM) hwi.1 i hin) with ⟨_, hfx'⟩ | ⟨hn, _⟩
            · exact (val_eq_of_app hff hin hfx').symm.trans (val_eq_of_app hff hin hfx)
            · exact (hn hin).elim
          rw [← h1]; exact app_val_of_funcOn hgf (ord_trans (om_isOrd hM) hwi.1 i hin),
        fun i hi hn => by
          have h1 : val g i = emp := by
            rcases hgv i hi with ⟨hin, _⟩ | ⟨_, he⟩
            · exact (hn hin).elim
            · exact he
          rw [← h1]; exact app_val_of_funcOn hgf hi⟩
      refine ⟨pair n g, hPw, fun z hz => ?_⟩
      obtain ⟨n', f', g', hwe, rfl, hg'm, hL, hR⟩ := hz
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans hwe)
      have hg'f := ((mem_funSpace_iff hM om ω₁ g').mp hg'm).2
      congr 1; refine fun_ext_graph hM hg'm hgm fun i hi => ?_
      by_cases hin : Mem i n
      · have e1 : val g' i = val f i := val_eq_of_app hg'f hi (hL i _ hin (app_val_of_funcOn hff hin))
        have e2 : val g i = val f i := by
          rcases hgv i hi with ⟨_, hfx⟩ | ⟨hn, _⟩
          · exact (val_eq_of_app hff hin hfx).symm
          · exact (hn hin).elim
        exact e1.trans e2.symm
      · have e1 : val g' i = emp := val_eq_of_app hg'f hi (hR i hi hin)
        have e2 : val g i = emp := by
          rcases hgv i hi with ⟨h, _⟩ | ⟨_, he⟩
          · exact (hin h).elim
          · exact he
        exact e1.trans e2.symm)
    (fun w z hw hz => by
      have hwi := isWord_of_mem hM hw
      obtain ⟨n', f', g', hwe, rfl, hg'm, _, _⟩ := hz
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans hwe)
      exact (pair_mem_prod_iff hM om seqs _ g').mpr ⟨hwi.1, hg'm⟩)
  have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
  have hinj1 : InjOn_M F words (prod hM om seqs) := ⟨hFf, fun w₁ hw1 w₂ hw2 z _ h1 h2 => by
    obtain ⟨n₁, f₁, g₁, rfl, hze1, _, hL1, _⟩ := by
      have := hFv w₁ hw1; rwa [val_eq_of_app hFf hw1 h1] at this
    obtain ⟨n₂, f₂, g₂, rfl, hze2, hg2m, hL2, _⟩ := by
      have := hFv w₂ hw2; rwa [val_eq_of_app hFf hw2 h2] at this
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hze1.symm.trans hze2)
    have hi1 := isWord_of_mem hM hw1
    have hi2 := isWord_of_mem hM hw2
    have hl1 : wlen hM (A := ω₁) (pair n₁ f₁) = n₁ := (ax_pair_inj hM _ _ _ _).mp hi1.2.2 |>.1.symm
    have hl2 : wlen hM (A := ω₁) (pair n₁ f₂) = n₁ := (ax_pair_inj hM _ _ _ _).mp hi2.2.2 |>.1.symm
    have hf1_eq : wfn hM (A := ω₁) (pair n₁ f₁) = f₁ := (ax_pair_inj hM _ _ _ _).mp hi1.2.2 |>.2.symm
    have hf2_eq : wfn hM (A := ω₁) (pair n₁ f₂) = f₂ := (ax_pair_inj hM _ _ _ _).mp hi2.2.2 |>.2.symm
    apply word_eq_of_mem hM hw1 hw2 (hl1.trans hl2.symm)
    intro i hi
    rw [hl1] at hi
    rw [hf1_eq, hf2_eq]
    have hg2f := ((mem_funSpace_iff hM om ω₁ g₁).mp hg2m).2
    have hni : Mem i om := ord_trans (om_isOrd hM) (hl1 ▸ hi1.1) i hi
    have h1f := ((mem_funSpace_iff hM n₁ ω₁ f₁).mp (by have := hi1.2.1; rwa [hl1, hf1_eq] at this)).2
    have h2f := ((mem_funSpace_iff hM n₁ ω₁ f₂).mp (by have := hi2.2.1; rwa [hl2, hf2_eq] at this)).2
    have e1 := val_eq_of_app hg2f hni (hL1 i _ hi (app_val_of_funcOn h1f hi))
    have e2 := val_eq_of_app hg2f hni (hL2 i _ hi (app_val_of_funcOn h2f hi))
    exact e1.symm.trans e2⟩
  have hseqs_inj : Injects seqs ω₁ := card_seqs_ch hM hω₁ he (injects_refl hM ω₁)
  obtain ⟨h2, hh2⟩ := prod_inj_of_injs hM (injects_of_sub hM (fun z hz =>
    ord_trans hω₁.1 (om_lt_ω₁ hM hω₁) z hz)) hseqs_inj
  obtain ⟨h3, hh3⟩ := ω₁_prod_self_inj hM hω₁
  obtain ⟨h12, hh12⟩ := inj_trans hinj1 hh2 hM
  exact inj_trans hh12 hh3 hM

/-! ### Tags, patterns, tests, and test codes -/

noncomputable def Tag_M (hM : M ⊨ ZFC) (ω₁ : M) : M := prod hM om (prod hM ω₁ ω₁)
noncomputable def Pat_M (hM : M ⊨ ZFC) (ω₁ : M) : M := finsetSet hM (prod hM om ω₁)
noncomputable def Test_M (hM : M ⊨ ZFC) (ω₁ : M) : M := funSpace hM om (finsetSet hM (Tag_M hM ω₁))

lemma tag_inj_ω₁ (hM : M ⊨ ZFC) {ω₁ : M} (hω₁ : IsHartogs om ω₁) :
    Injects (Tag_M hM ω₁) ω₁ := by
  have h_om : Injects om ω₁ := injects_of_sub hM fun z hz => ord_trans hω₁.1 (om_lt_ω₁ hM hω₁) z hz
  obtain ⟨fp, hfp⟩ := ω₁_prod_self_inj hM hω₁
  obtain ⟨h1, hh1⟩ := prod_inj_of_injs hM h_om ⟨fp, hfp⟩
  exact inj_trans hh1 hfp hM

lemma finsetSet_tag_inj_ω₁ (hM : M ⊨ ZFC) {ω₁ e_ch : M}
    (hω₁ : IsHartogs om ω₁) (he : BijOn_M e_ch ω₁ (pow om)) :
    Injects (finsetSet hM (Tag_M hM ω₁)) ω₁ := by
  obtain ⟨ft, hft⟩ := tag_inj_ω₁ hM hω₁
  obtain ⟨fw, hfw⟩ := finsetSet_inj_words hM (Tag_M hM ω₁)
  have hwm : Injects (wordsSet hM (Tag_M hM ω₁)) (wordsSet hM ω₁) := by
    -- Params: 0=ft, 1=ω₁, 2=w₁, 3=w₂; bound: 4=n, 5=f, 6=g.
    let pFm : Fm :=
      exF fun n => exF fun f => exF fun g =>
        andF (eqF (varT 2) (pairT (varT n) (varT f)))
        (andF (eqF (varT 3) (pairT (varT n) (varT g)))
        (andF (allIn (varT g) fun z => exIn (varT n) fun i => exIn (varT 1) fun x => eqF (varT z) (pairT (varT i) (varT x)))
        (andF (functionOn (varT g) (varT n) (varT 1))
              (allIn (varT n) fun i => exF fun a => exF fun x =>
                andF (app (varT f) (varT i) (varT a))
                (andF (app (varT 0) (varT a) (varT x)) (app (varT g) (varT i) (varT x)))))))
    let P (w₁ w₂ : M) : Prop :=
      ∃ n f g : M, w₁ = pair n f ∧ w₂ = pair n g ∧ Mem g (funSpace hM n ω₁) ∧
        ∀ i : M, Mem i n → ∃ a x : M, App f i a ∧ App ft a x ∧ App g i x
    obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM (wordsSet hM (Tag_M hM ω₁)) (wordsSet hM ω₁) pFm ![ft, ω₁] P
      (fun w₁ w₂ => by
        simp only [pFm, exF, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
          BoundedFormula.realize_ex, realize_exF, realize_andF, realize_eqF, realize_pairT,
          realize_allF, realize_impF, realize_memF, realize_app,
          realize_functionOn_var (show (6:ℕ) < 7 by omega) (show (4:ℕ) < 7 by omega) (show (1:ℕ) < 7 by omega),
          realize_varT_lt (show (0:ℕ) < 10 by omega), realize_varT_lt (show (1:ℕ) < 10 by omega),
          realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
          realize_varT_lt (show (4:ℕ) < 9 by omega), realize_varT_lt (show (4:ℕ) < 10 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
          realize_varT_lt (show (5:ℕ) < 10 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
          realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (6:ℕ) < 10 by omega),
          realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 10 by omega),
          realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
          realize_varT_lt (show (9:ℕ) < 10 by omega),
          snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
          snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
          realize_varT_lt (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
          snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
          snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
          realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
          snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
          snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
          snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
          snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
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
          snoc_eq, P]
        refine exists_congr fun n => exists_congr fun f => exists_congr fun g =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
        simp only [FuncOn, mem_funSpace_iff, mem_prod_iff, Sub]
        exact ⟨fun ⟨hs, hf, hr⟩ => ⟨⟨fun z hz => by obtain ⟨i, hi, x, hx, he⟩ := hs z hz; exact ⟨i, x, hi, hx, he⟩, hf⟩, hr⟩,
               fun ⟨⟨hs, hf⟩, hr⟩ => ⟨fun z hz => by obtain ⟨i, x, hi, hx, he⟩ := hs z hz; exact ⟨i, hi, x, hx, he⟩, hf, hr⟩⟩)
      (fun w₁ hw1 => by
        have hwi := isWord_of_mem hM hw1
        set n := wlen hM (A := Tag_M hM ω₁) w₁
        set f := wfn hM (A := Tag_M hM ω₁) w₁
        have hff := ((mem_funSpace_iff hM n (Tag_M hM ω₁) f).mp hwi.2.1).2
        obtain ⟨g, hgm, hgv⟩ := comp_exists hM hff hft.1
        have hgf := ((mem_funSpace_iff hM n ω₁ g).mp hgm).2
        have hPw : P w₁ (pair n g) := ⟨n, f, g, hwi.2.2, rfl, hgm, fun i hi =>
          ⟨val f i, val ft (val f i), app_val_of_funcOn hff hi, app_val_of_funcOn hft.1 (val_mem_cod hff hi),
            hgv i hi ▸ app_val_of_funcOn hgf hi⟩⟩
        refine ⟨pair n g, hPw, fun w₂ hw2 => ?_⟩
        obtain ⟨n', f', g', hwe, rfl, hg'm, hrel⟩ := hw2
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans hwe)
        have hg'f := ((mem_funSpace_iff hM n ω₁ g').mp hg'm).2
        congr 1; refine fun_ext_graph hM hg'm hgm fun i hi => ?_
        obtain ⟨a, x, hfa, hax, hgx⟩ := hrel i hi
        have ha_eq : a = val f i := (val_eq_of_app hff hi hfa).symm; subst ha_eq
        have hx_eq : x = val ft (val f i) := (val_eq_of_app hft.1 (val_mem_cod hff hi) hax).symm; subst hx_eq
        exact (val_eq_of_app hg'f hi hgx).trans (hgv i hi).symm)
      (fun w₁ w₂ hw1 hw2 => by
        have hwi := isWord_of_mem hM hw1
        obtain ⟨n', f', g', hwe, rfl, hg'm, _⟩ := hw2
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwi.2.2.symm.trans hwe)
        exact (mem_wordsSet_iff hM ω₁ _).mpr ⟨_, g', hwi.1, hg'm, rfl⟩)
    have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
    refine ⟨F, hFf, fun w₁ hw1 w₂ hw2 z _ h1 h2 => ?_⟩
    obtain ⟨n₁, f₁, g₁, rfl, hze1, hg1m, hr1⟩ := by
      have := hFv w₁ hw1; rwa [val_eq_of_app hFf hw1 h1] at this
    obtain ⟨n₂, f₂, g₂, rfl, hze2, hg2m, hr2⟩ := by
      have := hFv w₂ hw2; rwa [val_eq_of_app hFf hw2 h2] at this
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hze1.symm.trans hze2)
    have hi1 := isWord_of_mem hM hw1
    have hi2 := isWord_of_mem hM hw2
    have hl1 : wlen hM (A := Tag_M hM ω₁) (pair n₁ f₁) = n₁ := ((ax_pair_inj hM _ _ _ _).mp hi1.2.2).1.symm
    have hl2 : wlen hM (A := Tag_M hM ω₁) (pair n₁ f₂) = n₁ := ((ax_pair_inj hM _ _ _ _).mp hi2.2.2).1.symm
    have hf1e : wfn hM (A := Tag_M hM ω₁) (pair n₁ f₁) = f₁ := ((ax_pair_inj hM _ _ _ _).mp hi1.2.2).2.symm
    have hf2e : wfn hM (A := Tag_M hM ω₁) (pair n₁ f₂) = f₂ := ((ax_pair_inj hM _ _ _ _).mp hi2.2.2).2.symm
    apply word_eq_of_mem hM hw1 hw2 (hl1.trans hl2.symm)
    intro i hi; rw [hl1] at hi; rw [hf1e, hf2e]
    obtain ⟨a₁, x₁, hfa1, hax1, hgx1⟩ := hr1 i hi
    obtain ⟨a₂, x₂, hfa2, hax2, hgx2⟩ := hr2 i hi
    have h1f := ((mem_funSpace_iff hM n₁ (Tag_M hM ω₁) f₁).mp (by have := hi1.2.1; rwa [hl1, hf1e] at this)).2
    have h2f := ((mem_funSpace_iff hM n₁ (Tag_M hM ω₁) f₂).mp (by have := hi2.2.1; rwa [hl2, hf2e] at this)).2
    have hgf := ((mem_funSpace_iff hM n₁ ω₁ g₁).mp hg1m).2
    have hxeq : x₁ = x₂ := (val_eq_of_app hgf hi hgx1).symm.trans (val_eq_of_app hgf hi hgx2)
    have ha1_t := (val_eq_of_app h1f hi hfa1) ▸ val_mem_cod h1f hi
    have ha2_t := (val_eq_of_app h2f hi hfa2) ▸ val_mem_cod h2f hi
    have haeq : a₁ = a₂ := hft.2 a₁ ha1_t a₂ ha2_t x₁ ((val_eq_of_app hft.1 ha1_t hax1) ▸ val_mem_cod hft.1 ha1_t)
      hax1 (hxeq ▸ hax2)
    exact (val_eq_of_app h1f hi hfa1).trans ((haeq ▸ val_eq_of_app h2f hi hfa2).symm)
  obtain ⟨h1, hh1⟩ := hwm
  obtain ⟨h2, hh2⟩ := words_inj_ω₁ hM hω₁ he
  obtain ⟨h12, hh12⟩ := inj_trans hfw hh1 hM
  exact inj_trans hh12 hh2 hM

lemma code_exists (hM : M ⊨ ZFC) {ω₁ e_ch : M}
    (hω₁ : IsHartogs om ω₁) (he : BijOn_M e_ch ω₁ (pow om)) :
    ∃ code : M, InjOn_M code (Test_M hM ω₁) ω₁ :=
  card_seqs_ch hM hω₁ he (finsetSet_tag_inj_ω₁ hM hω₁ he)

/-! ### Marks and countable pattern bounds -/

lemma marks_exists (hM : M ⊨ ZFC) {ω₁ f p : M}
    (hf : FuncOn f ω₁ ω₁) (hp : Mem p (Pat_M hM ω₁)) :
    ∃ Mset : M, Mem Mset (finsetSet hM (Tag_M hM ω₁)) ∧
      ∀ w : M, Mem w Mset ↔ ∃ k v : M, Mem k om ∧ Mem v ω₁ ∧
        Mem (pair k v) p ∧ w = pair k (pair v (val f v)) := by
  let patDom := prod hM om ω₁
  let tag := Tag_M hM ω₁
  let mFm : Fm :=
    exIn omT fun k => exIn (varT 1) fun v =>
      andF (eqF (varT 2) (pairT (varT k) (varT v)))
           (exF fun c => andF (app (varT 0) (varT v) (varT c))
                              (eqF (varT 3) (pairT (varT k) (pairT (varT v) (varT c)))))
  obtain ⟨phi, hphim, hphiv⟩ := mk_fun_of_graph hM patDom tag mFm ![f, ω₁]
    (fun z w => ∃ k v : M, Mem k om ∧ Mem v ω₁ ∧ z = pair k v ∧ ∃ c : M, App f v c ∧ w = pair k (pair v c))
    (fun z w => by
      simp only [mFm, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_exF, realize_andF, realize_memF,
        realize_omT, realize_eqF, realize_pairT, realize_app,
        realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
        realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_eq]
      constructor
      · rintro ⟨k, hk, v, hv, hz, hc⟩; exact ⟨k, v, hk, hv, hz, hc⟩
      · rintro ⟨k, v, hk, hv, hz, hc⟩; exact ⟨k, hk, v, hv, hz, hc⟩)
    (fun z hz => by
      obtain ⟨k, v, hk, hv, rfl⟩ := (mem_prod_iff hM om ω₁ z).mp hz
      refine ⟨pair k (pair v (val f v)), ⟨k, v, hk, hv, rfl, val f v, app_val_of_funcOn hf hv, rfl⟩,
        fun w ⟨k', v', _, _, he, c, hfc, hw⟩ => by
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
          rw [hw, val_eq_of_app hf hv hfc]⟩)
    (fun _ w _ ⟨k, v, hk, hv, _, c, hfc, hw⟩ => by
      rw [hw]; exact (pair_mem_prod_iff hM om (prod hM ω₁ ω₁) k _).mpr
        ⟨hk, (pair_mem_prod_iff hM ω₁ ω₁ v c).mpr ⟨hv, (val_eq_of_app hf hv hfc) ▸ val_mem_cod hf hv⟩⟩)
  have hphif := ((mem_funSpace_iff hM patDom tag phi).mp hphim).2
  have hp_fin := (mem_finsetSet_iff hM patDom p).mp hp
  obtain ⟨Mset, hMset⟩ := image_exists hM hphif p hp_fin.1
  obtain ⟨phiP, hphiPm, hphiPv⟩ := restrict_exists hM phi patDom tag p hphif hp_fin.1
  have hphiPf := ((mem_funSpace_iff hM p tag phiP).mp hphiPm).2
  have hMsetA : ∀ w : M, Mem w Mset ↔ ∃ z : M, Mem z p ∧ App phiP z w := fun w =>
    (hMset w).trans (exists_congr fun z => and_congr_right fun hz => by
      rw [← hphiPv z hz]
      exact ⟨fun h => h ▸ app_val_of_funcOn hphiPf hz, fun h => val_eq_of_app hphiPf hz h⟩)
  have hMfin : IsFinset hM tag Mset := finset_image_fun hM hp_fin hphiPf hMsetA
  refine ⟨Mset, (mem_finsetSet_iff hM tag Mset).mpr hMfin, fun w => (hMset w).trans ?_⟩
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, v, hk, hv, rfl⟩ := (mem_prod_iff hM om ω₁ z).mp (hp_fin.1 z hz)
    obtain ⟨k', v', _, _, he, c, hfc, hw⟩ := hphiv (pair k v) ((pair_mem_prod_iff hM om ω₁ k v).mpr ⟨hk, hv⟩)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
    exact ⟨k, v, hk, hv, hz, hw.trans (by rw [val_eq_of_app hf hv hfc])⟩
  · rintro ⟨k, v, hk, hv, hz, rfl⟩
    refine ⟨pair k v, hz, ?_⟩
    obtain ⟨k', v', _, _, he, c, hfc, hw⟩ := hphiv (pair k v) ((pair_mem_prod_iff hM om ω₁ k v).mpr ⟨hk, hv⟩)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
    exact hw.trans (by rw [val_eq_of_app hf hv hfc])

lemma countable_patterns_1170 (hM : M ⊨ ZFC) {ω₁ y : M}
    (hω₁ : IsHartogs om ω₁) (hy : Mem y ω₁) :
    ∃ Py : M, (∀ p : M, Mem p Py ↔ Mem p (Pat_M hM ω₁) ∧
      ∀ k v : M, Mem (pair k v) p → v = y ∨ Mem v y) ∧ Countable_M Py := by
  let subDom := prod hM om (succ hM y)
  have hsubDom_c : Countable_M subDom := countable_prod hM (countable_om hM) (countable_Iic_ω₁ hM hω₁ hy)
  have hPy_c : Countable_M (finsetSet hM subDom) := countable_finset_of_countable hM hsubDom_c
  refine ⟨finsetSet hM subDom, fun p => ?_, hPy_c⟩
  dsimp only [Pat_M]
  rw [mem_finsetSet_iff hM subDom p, mem_finsetSet_iff hM (prod hM om ω₁) p]
  constructor
  · intro hp
    have hsub : Sub p (prod hM om ω₁) := fun z hz => by
      obtain ⟨k, v, hk, hv, rfl⟩ := (mem_prod_iff hM om (succ hM y) z).mp (hp.1 z hz)
      have hv1 : Mem v ω₁ := by
        rcases (mem_succ_iff hM y v).mp hv with h | rfl
        · exact ord_trans hω₁.1 hy v h
        · exact hy
      exact (pair_mem_prod_iff hM om ω₁ k v).mpr ⟨hk, hv1⟩
    exact ⟨⟨hsub, hp.2⟩, fun k v hkv => by
      obtain ⟨_, _, _, hv, he⟩ := (mem_prod_iff hM om (succ hM y) _).mp (hp.1 _ hkv)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      exact ((mem_succ_iff hM y v).mp hv).elim Or.inr Or.inl⟩
  · rintro ⟨hp, hbd⟩
    refine ⟨fun z hz => ?_, hp.2⟩
    obtain ⟨k, v, hk, _, rfl⟩ := (mem_prod_iff hM om ω₁ z).mp (hp.1 z hz)
    exact (pair_mem_prod_iff hM om (succ hM y) k v).mpr
      ⟨hk, (mem_succ_iff hM y v).mpr ((hbd k v hz).elim Or.inr Or.inl)⟩

/-! ### Requirements embedding family -/

noncomputable def Req_M (hM : M ⊨ ZFC) (ω₁ t : M) : M :=
  sum_M hM t (prod hM (funSpace hM om t) (Test_M hM ω₁))

lemma req_inj_ω₁ (hM : M ⊨ ZFC) {ω₁ ω₂ e_ch t : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (he : BijOn_M e_ch ω₁ (pow om)) (ht : Mem t ω₂) :
    Injects (Req_M hM ω₁ t) ω₁ := by
  have ht_inj : Injects t ω₁ := hω₂.2.2 t ht
  have hs_inj : Injects (funSpace hM om t) ω₁ := card_seqs_ch hM hω₁ he ht_inj
  have hT_inj : Injects (Test_M hM ω₁) ω₁ := card_seqs_ch hM hω₁ he (finsetSet_tag_inj_ω₁ hM hω₁ he)
  obtain ⟨fp, hfp⟩ := ω₁_prod_self_inj hM hω₁
  obtain ⟨h1, hh1⟩ := prod_inj_of_injs hM hs_inj hT_inj
  obtain ⟨h2, hh2⟩ := inj_trans hh1 hfp hM
  obtain ⟨fsum, hfsum⟩ := ω₁_sum_self_inj hM hω₁
  obtain ⟨fl, hfl⟩ := ht_inj
  let U := prod hM (funSpace hM om t) (Test_M hM ω₁)
  -- Build sum_M t U ↪ sum_M ω₁ ω₁ using powT empT = one_M.
  let sFm : Fm :=
    orF (exF fun x => exF fun y => andF (eqF (varT 2) (pairT empT (varT x)))
          (andF (app (varT 0) (varT x) (varT y)) (eqF (varT 3) (pairT empT (varT y)))))
        (exF fun x => exF fun y => andF (eqF (varT 2) (pairT (powT empT) (varT x)))
          (andF (app (varT 1) (varT x) (varT y)) (eqF (varT 3) (pairT (powT empT) (varT y)))))
  let P (z w : M) : Prop :=
    (∃ x y : M, z = pair emp x ∧ App fl x y ∧ w = pair emp y) ∨
    (∃ x y : M, z = pair one_M x ∧ App h2 x y ∧ w = pair one_M y)
  have hone_ne : (emp : M) ≠ one_M := fun h =>
    ax_emptyset hM emp (h.symm ▸ (mem_one_iff hM emp).mpr rfl)
  obtain ⟨F, hF, hFv⟩ := mk_fun_of_graph hM (sum_M hM t U) (sum_M hM ω₁ ω₁) sFm ![fl, h2] P
    (fun z w => by
      simp only [sFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_orF, BoundedFormula.realize_ex, realize_exF, realize_andF,
        realize_eqF, realize_pairT, realize_empT, realize_powT, realize_app,
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_eq, P]; rfl)
    (fun z hz => by
      rcases (mem_sum_iff hM t U z).mp hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · refine ⟨pair emp (val fl x), Or.inl ⟨x, val fl x, rfl, app_val_of_funcOn hfl.1 hx, rfl⟩,
          fun w hw => hw.elim
            (fun ⟨x', y', he, hfy, hwe⟩ => by
              obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
              rw [hwe, val_eq_of_app hfl.1 hx hfy])
            (fun ⟨_, _, he, _, _⟩ => (hone_ne ((ax_pair_inj hM _ _ _ _).mp he).1).elim)⟩
      · refine ⟨pair one_M (val h2 x), Or.inr ⟨x, val h2 x, rfl, app_val_of_funcOn hh2.1 hx, rfl⟩,
          fun w hw => hw.elim
            (fun ⟨_, _, he, _, _⟩ => (hone_ne ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim)
            (fun ⟨x', y', he, hfy, hwe⟩ => by
              obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
              rw [hwe, val_eq_of_app hh2.1 hx hfy])⟩)
    (fun z w hz hw => by
      rcases (mem_sum_iff hM t U z).mp hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases hw with ⟨x', y', he, hfy, rfl⟩ | ⟨_, _, he, _, _⟩
        · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
          exact (mem_sum_iff hM ω₁ ω₁ _).mpr (Or.inl ⟨y', (val_eq_of_app hfl.1 hx hfy) ▸ val_mem_cod hfl.1 hx, rfl⟩)
        · exact (hone_ne ((ax_pair_inj hM _ _ _ _).mp he).1).elim
      · rcases hw with ⟨_, _, he, _, _⟩ | ⟨x', y', he, hfy, rfl⟩
        · exact (hone_ne ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim
        · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
          exact (mem_sum_iff hM ω₁ ω₁ _).mpr (Or.inr ⟨y', (val_eq_of_app hh2.1 hx hfy) ▸ val_mem_cod hh2.1 hx, rfl⟩))
  have hFf := ((mem_funSpace_iff hM _ _ F).mp hF).2
  have hinj : InjOn_M F (sum_M hM t U) (sum_M hM ω₁ ω₁) := ⟨hFf, fun z₁ hz1 z₂ hz2 w _ h1 h2 => by
    have p1 := hFv z₁ hz1; rw [val_eq_of_app hFf hz1 h1] at p1
    have p2 := hFv z₂ hz2; rw [val_eq_of_app hFf hz2 h2] at p2
    rcases p1 with ⟨x₁, y₁, rfl, hf1, hwe1⟩ | ⟨x₁, y₁, rfl, hf1, hwe1⟩
    · rcases p2 with ⟨x₂, y₂, rfl, hf2, hwe2⟩ | ⟨_, _, _, _, hwe2⟩
      · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwe1.symm.trans hwe2)
        have hx1 := (mem_sum_iff hM t U _).mp hz1 |>.elim
          (fun ⟨_, h, e⟩ => ((ax_pair_inj hM _ _ _ _).mp e).2 ▸ h)
          (fun ⟨_, _, e⟩ => (hone_ne ((ax_pair_inj hM _ _ _ _).mp e).1).elim)
        have hx2 := (mem_sum_iff hM t U _).mp hz2 |>.elim
          (fun ⟨_, h, e⟩ => ((ax_pair_inj hM _ _ _ _).mp e).2 ▸ h)
          (fun ⟨_, _, e⟩ => (hone_ne ((ax_pair_inj hM _ _ _ _).mp e).1).elim)
        congr 1; exact hfl.2 x₁ hx1 x₂ hx2 y₁ ((val_eq_of_app hfl.1 hx1 hf1) ▸ val_mem_cod hfl.1 hx1) hf1 hf2
      · exact (hone_ne ((ax_pair_inj hM _ _ _ _).mp (hwe1.symm.trans hwe2)).1).elim
    · rcases p2 with ⟨_, _, _, _, hwe2⟩ | ⟨x₂, y₂, rfl, hf2, hwe2⟩
      · exact (hone_ne ((ax_pair_inj hM _ _ _ _).mp (hwe1.symm.trans hwe2)).1.symm).elim
      · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hwe1.symm.trans hwe2)
        have hx1 := (mem_sum_iff hM t U _).mp hz1 |>.elim
          (fun ⟨_, _, e⟩ => (hone_ne ((ax_pair_inj hM _ _ _ _).mp e).1.symm).elim)
          (fun ⟨_, h, e⟩ => ((ax_pair_inj hM _ _ _ _).mp e).2 ▸ h)
        have hx2 := (mem_sum_iff hM t U _).mp hz2 |>.elim
          (fun ⟨_, _, e⟩ => (hone_ne ((ax_pair_inj hM _ _ _ _).mp e).1.symm).elim)
          (fun ⟨_, h, e⟩ => ((ax_pair_inj hM _ _ _ _).mp e).2 ▸ h)
        congr 1; exact hh2.2 x₁ hx1 x₂ hx2 y₁ ((val_eq_of_app hh2.1 hx1 hf1) ▸ val_mem_cod hh2.1 hx1) hf1 hf2⟩
  exact inj_trans hinj hfsum hM

lemma req_emb_family_exists (hM : M ⊨ ZFC) {ω₁ ω₂ e_ch : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂) (he : BijOn_M e_ch ω₁ (pow om)) :
    ∃ RE : M, FuncOn RE ω₂ (pow (prod hM (Req_M hM ω₁ ω₂) ω₁)) ∧
      ∀ t : M, Mem t ω₂ → InjOn_M (val RE t) (Req_M hM ω₁ t) ω₁ := by
  let bigR := Req_M hM ω₁ ω₂
  let Test := Test_M hM ω₁
  -- Membership in Req_M ω₁ t as a formula on (t, Test, q):
  -- (∃ s ∈ t, q = pair emp s) ∨ (∃ s B, q = pair one_M (pair s B) ∧ FuncOn s om t ∧ B ∈ Test).
  let memReqFm : Fm :=
    orF (exIn (varT 0) fun s => eqF (varT 2) (pairT empT (varT s)))
        (exF fun s => exIn (varT 1) fun B =>
          andF (eqF (varT 2) (pairT (powT empT) (pairT (varT s) (varT B))))
          (andF (allIn (varT s) fun z => exIn omT fun i => exIn (varT 0) fun x => eqF (varT z) (pairT (varT i) (varT x)))
                (functionOn (varT s) omT (varT 0))))
  have hreal_memReq : ∀ t q : M,
      (memReqFm 3).Realize Empty.elim ![t, Test, q] ↔ Mem q (Req_M hM ω₁ t) := fun t q => by
    have hone_eq : (one_M : M) = pow emp := rfl
    let ps : Fin 3 → M := ![t, Test, q]
    have hps0 : ps ⟨0, by omega⟩ = t := rfl
    have hps1 : ps ⟨1, by omega⟩ = Test := rfl
    have hps2 : ps ⟨2, by omega⟩ = q := rfl
    change (memReqFm 3).Realize Empty.elim ps ↔ _
    simp only [memReqFm, exIn, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_orF, BoundedFormula.realize_ex, realize_exF, realize_andF,
      realize_eqF, realize_pairT, realize_empT, realize_powT, realize_memF,
      realize_allF, realize_impF, realize_omT, functionOn, app,
      realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 2) (by omega),
      realize_varT_lt (n := 4) (ℓ := 3) (by omega),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (0:ℕ) < 6 by omega),
      realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (0:ℕ) < 8 by omega),
      realize_varT_lt (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (2:ℕ) < 5 by omega),
      realize_varT_lt (show (3:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
      realize_varT_lt (show (3:ℕ) < 8 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      realize_varT_lt (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      snoc_eq, hps0, hps1, hps2, Req_M, FuncOn, mem_sum_iff, mem_prod_iff, mem_funSpace_iff, hone_eq]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨s, B, hB, hq, hsub, hfun⟩
      have hsub' : Sub s (prod hM om t) := fun z hz => by
        obtain ⟨i, hi, x, hx, he⟩ := hsub z hz
        exact (mem_prod_iff hM om t z).mpr ⟨i, x, hi, hx, he⟩
      exact ⟨pair s B, ⟨s, B, ⟨hsub', hfun⟩, hB, rfl⟩, hq⟩
    · rintro ⟨z, hz, hq⟩
      obtain ⟨s, B, hsm, hB, rfl⟩ := hz
      obtain ⟨hsub, hfun⟩ := hsm
      exact ⟨s, B, hB, hq, fun w hw => by
        obtain ⟨i, x, hi, hx, he⟩ := (mem_prod_iff hM om t w).mp (hsub w hw)
        exact ⟨i, hi, x, hx, he⟩, hfun⟩
  let injReqFm : L.BoundedFormula Empty 4 :=
    (andF (allIn (varT 3) fun z => exF fun q => exIn (varT 1) fun y =>
            andF (eqF (varT z) (pairT (varT q) (varT y)))
                 (embedFm (memReqFm 3) (![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩] : Fin 3 → Fin 7)))
    (andF (allF fun q => impF (embedFm (memReqFm 3) (![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 5))
            (exIn (varT 1) fun y => andF (app (varT 3) (varT q) (varT y))
              (allF fun y' => impF (app (varT 3) (varT q) (varT y')) (eqF (varT y') (varT y)))))
          (allF fun q1 => allF fun q2 => allIn (varT 1) fun y =>
            impF (andF (embedFm (memReqFm 3) (![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 7))
                 (andF (embedFm (memReqFm 3) (![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩] : Fin 3 → Fin 7))
                 (andF (app (varT 3) (varT q1) (varT y)) (app (varT 3) (varT q2) (varT y)))))
                 (eqF (varT q1) (varT q2))))) 4
  have hres := choose_witness_fun hM ω₂ (pow (prod hM bigR ω₁)) injReqFm ![Test, ω₁]
    (fun t f => Sub f (prod hM (Req_M hM ω₁ t) ω₁) ∧ InjOn_M f (Req_M hM ω₁ t) ω₁) ?_ ?_
  · obtain ⟨RE, hRE, hREv⟩ := hres
    exact ⟨RE, hRE, fun t ht => (hREv t ht).2⟩
  · intro t f
    simp only [injReqFm, allIn, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_allF, realize_impF, realize_memF, BoundedFormula.realize_ex,
      realize_exF, realize_eqF, realize_pairT, realize_app, realize_embedFm,
      realize_varT_lt (show (1:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
      realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
      realize_varT_lt (show (3:ℕ) < 7 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 7 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_eq, Sub, mem_prod_iff, InjOn_M, FuncOn]
    have htarg : ∀ (q : M), ∀ (xs : Fin 3 → M), xs = ![t, Test, q] →
        ((memReqFm 3).Realize Empty.elim xs ↔ Mem q (Req_M hM ω₁ t)) := fun q xs hxs =>
      hxs ▸ hreal_memReq t q
    have harg1 : ∀ z q y : M, (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![Test, ω₁] t) f) z) q) y : Fin 7 → M)
          ((![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩] : Fin 3 → Fin 7) j)) = ![t, Test, q] := fun z q y => by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    have harg2 : ∀ q : M, (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc ![Test, ω₁] t) f) q : Fin 5 → M)
          ((![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 5) j)) = ![t, Test, q] := fun q => by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    have harg3a : ∀ q1 q2 y : M, (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![Test, ω₁] t) f) q1) q2) y : Fin 7 → M)
          ((![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 7) j)) = ![t, Test, q1] := fun q1 q2 y => by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    have harg3b : ∀ q1 q2 y : M, (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![Test, ω₁] t) f) q1) q2) y : Fin 7 → M)
          ((![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩] : Fin 3 → Fin 7) j)) = ![t, Test, q2] := fun q1 q2 y => by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq]
    constructor
    · rintro ⟨hsub, hfun, hinj⟩
      refine ⟨fun z hz => by
        obtain ⟨q, y, hy, he, hq⟩ := hsub z hz
        exact ⟨q, y, (htarg q _ (harg1 z q y)).mp hq, hy, he⟩,
        fun q hq => hfun q ((htarg q _ (harg2 q)).mpr hq),
        fun q1 hq1 q2 hq2 y hy h1 h2 => hinj q1 q2 y hy
          ⟨(htarg q1 _ (harg3a q1 q2 y)).mpr hq1,
           (htarg q2 _ (harg3b q1 q2 y)).mpr hq2, h1, h2⟩⟩
    · rintro ⟨hsub, hfun, hinj⟩
      refine ⟨fun z hz => by
        obtain ⟨q, y, hq, hy, he⟩ := hsub z hz
        exact ⟨q, y, hy, he, (htarg q _ (harg1 z q y)).mpr hq⟩,
        fun q hq => hfun q ((htarg q _ (harg2 q)).mp hq),
        fun q1 q2 y hy ⟨hq1, hq2, h1, h2⟩ => hinj q1
          ((htarg q1 _ (harg3a q1 q2 y)).mp hq1)
          q2 ((htarg q2 _ (harg3b q1 q2 y)).mp hq2) y hy h1 h2⟩
  · intro t ht
    obtain ⟨f, hf⟩ := req_inj_ω₁ hM hω₁ hω₂ he ht
    have hsub_R : Sub (Req_M hM ω₁ t) bigR := fun q hq => by
      rcases (mem_sum_iff hM t _ q).mp hq with ⟨s, hs, rfl⟩ | ⟨z, hz, rfl⟩
      · exact (mem_sum_iff hM ω₂ _ _).mpr (Or.inl ⟨s, ord_trans hω₂.1 ht s hs, rfl⟩)
      · obtain ⟨s, B, hsm, hB, rfl⟩ := (mem_prod_iff hM _ _ z).mp hz
        obtain ⟨hs_sub, hs_f⟩ := (mem_funSpace_iff hM om t s).mp hsm
        have hsm' : Mem s (funSpace hM om ω₂) := (mem_funSpace_iff hM om ω₂ s).mpr
          ⟨fun w hw => by
            obtain ⟨i, x, hi, hx, rfl⟩ := (mem_prod_iff hM om t w).mp (hs_sub w hw)
            exact (pair_mem_prod_iff hM om ω₂ i x).mpr ⟨hi, ord_trans hω₂.1 ht x hx⟩,
           fun i hi => by
            obtain ⟨x, hx, hix, hu⟩ := hs_f i hi
            exact ⟨x, ord_trans hω₂.1 ht x hx, hix, hu⟩⟩
        exact (mem_sum_iff hM ω₂ _ _).mpr (Or.inr ⟨pair s B, (pair_mem_prod_iff hM _ _ s B).mpr ⟨hsm', hB⟩, rfl⟩)
    let f' := binInter hM f (prod hM (Req_M hM ω₁ t) ω₁)
    obtain ⟨hf'm, happ_iff, _⟩ := restrict_to_funSpace hM hf.1
    refine ⟨f', (ax_pow hM _ f').mpr fun z hz => by
      obtain ⟨q, y, hq, hy, rfl⟩ := (mem_prod_iff hM (Req_M hM ω₁ t) ω₁ z).mp
        (((mem_funSpace_iff hM _ _ f').mp hf'm).1 z hz)
      exact (pair_mem_prod_iff hM bigR ω₁ q y).mpr ⟨hsub_R q hq, hy⟩,
      ((mem_funSpace_iff hM _ _ f').mp hf'm).1,
      ((mem_funSpace_iff hM _ _ f').mp hf'm).2,
      fun q1 h1 q2 h2 y hy a1 a2 =>
        hf.2 q1 h1 q2 h2 y hy ((happ_iff q1 y h1).mp a1) ((happ_iff q2 y h2).mp a2)⟩

/-! ### Splitting countable families of tests -/

lemma force_split_1170 (hM : M ⊨ ZFC) {ω₁ dom bit B : M}
    (hdom : Mem dom (finsetSet hM (Tag_M hM ω₁)))
    (hbit : Mem bit (funSpace hM (Tag_M hM ω₁) (two_M hM)))
    (hB : InjOn_M B om (finsetSet hM (Tag_M hM ω₁))) :
    ∃ dom' bit' : M,
      Mem dom' (finsetSet hM (Tag_M hM ω₁)) ∧
      Mem bit' (funSpace hM (Tag_M hM ω₁) (two_M hM)) ∧
      Sub dom dom' ∧
      (∀ w : M, Mem w dom → val bit' w = val bit w) ∧
      (∀ g : M, FuncOn g (Tag_M hM ω₁) (two_M hM) → (∀ w : M, Mem w dom' → val g w = val bit' w) →
        ∃ i j : M, Mem i om ∧ Mem j om ∧
          parity_M hM (A := Tag_M hM ω₁) g (val B i) ≠ parity_M hM (A := Tag_M hM ω₁) g (val B j)) := by
  let Tag := Tag_M hM ω₁
  have hbit_f := ((mem_funSpace_iff hM Tag (two_M hM) bit).mp hbit).2
  have hB0_fin := (mem_finsetSet_iff hM Tag (val B emp)).mp (val_mem_cod hB.1 (om_zero hM))
  have hdom_fin := (mem_finsetSet_iff hM Tag dom).mp hdom
  let D := binUnion hM dom (val B emp)
  have hD_fin : IsFinset hM Tag D := finset_binUnion hM hdom_fin hB0_fin
  have ⟨i, hi_om, hnsub⟩ : ∃ i : M, Mem i om ∧ ¬ Sub (val B i) D := by
    by_contra hno
    push Not at hno
    have hBf : FuncOn B om (pow D) := fun i hi =>
      ⟨val B i, (ax_pow hM D _).mpr (hno i hi), app_val_of_funcOn hB.1 hi,
        fun y hy => (val_eq_of_app hB.1 hi hy).symm⟩
    exact finset_pow_not_inj_om hM hD_fin ⟨B, hBf, fun i hi j hj x hx a1 a2 =>
      hB.2 i hi j hj x ((mem_finsetSet_iff hM Tag x).mpr (finset_sub_isFinset hM hD_fin ((ax_pow hM D x).mp hx)).1) a1 a2⟩
  have hBi_fin := (mem_finsetSet_iff hM Tag (val B i)).mp (val_mem_cod hB.1 hi_om)
  have hdiff_ne : sdiff hM (val B i) D ≠ emp := fun he => hnsub fun w hw => by
    by_contra hnw; exact ax_emptyset hM w (he ▸ (mem_sdiff_iff hM (val B i) D w).mpr ⟨hw, hnw⟩)
  obtain ⟨w, hw_diff⟩ : ∃ w : M, Mem w (sdiff hM (val B i) D) := by
    by_contra hno
    exact hdiff_ne (ax_ext hM _ emp fun z => ⟨fun hz => (hno ⟨z, hz⟩).elim, fun hz => (ax_emptyset hM z hz).elim⟩)
  obtain ⟨hw_Bi, hw_nD⟩ := (mem_sdiff_iff hM (val B i) D w).mp hw_diff
  have hw_Tag : Mem w Tag := hBi_fin.1 w hw_Bi
  have hone_ne : (emp : M) ≠ one_M := fun h =>
    ax_emptyset hM emp (h.symm ▸ (mem_one_iff hM emp).mpr rfl)
  let dom' := binUnion hM D (val B i)
  have hdom'_m : Mem dom' (finsetSet hM Tag) := (mem_finsetSet_iff hM Tag _).mpr (finset_binUnion hM hD_fin hBi_fin)
  have hdom_sub : Sub dom dom' := fun z hz =>
    (mem_binUnion_iff hM D (val B i) z).mpr (Or.inl ((mem_binUnion_iff hM dom (val B emp) z).mpr (Or.inl hz)))
  have hB0_sub : Sub (val B emp) dom' := fun z hz =>
    (mem_binUnion_iff hM D (val B i) z).mpr (Or.inl ((mem_binUnion_iff hM dom (val B emp) z).mpr (Or.inr hz)))
  have hBi_sub : Sub (val B i) dom' := fun z hz => (mem_binUnion_iff hM D (val B i) z).mpr (Or.inr hz)
  by_cases hfl : parity_M hM (A := Tag) bit (val B emp) = parity_M hM (A := Tag) bit (val B i)
  · let hfFm : Fm :=
      orF (andF (eqF (varT 2) (varT 1))
                (exF fun v => andF (app (varT 0) (varT 1) (varT v))
                  (orF (andF (eqF (varT v) empT) (eqF (varT 3) (powT empT)))
                       (andF (eqF (varT v) (powT empT)) (eqF (varT 3) empT)))))
          (andF (notF (eqF (varT 2) (varT 1))) (app (varT 0) (varT 2) (varT 3)))
    obtain ⟨bit', hbit'm, hbit'v⟩ := mk_fun_of_graph hM Tag (two_M hM) hfFm ![bit, w]
      (fun z y => (z = w ∧ ((val bit w = emp ∧ y = one_M) ∨ (val bit w = one_M ∧ y = emp))) ∨ (z ≠ w ∧ App bit z y))
      (fun z y => by
        simp only [hfFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
          realize_orF, realize_andF, realize_eqF, BoundedFormula.realize_ex, realize_exF,
          realize_app, realize_empT, realize_powT, realize_notF,
          realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (0:ℕ) < 5 by omega),
          realize_varT_lt (show (1:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
          realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
          realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
          realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_eq]
        refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
        constructor
        · rintro ⟨v, hbv, h⟩; rwa [← val_eq_of_app hbit_f hw_Tag hbv] at h
        · intro h; exact ⟨val bit w, app_val_of_funcOn hbit_f hw_Tag, h⟩)
      (fun z hz => by
        by_cases hzw : z = w
        · subst hzw
          rcases (mem_two_iff hM _).mp (val_mem_cod hbit_f hz) with h0 | h1
          · exact ⟨one_M, Or.inl ⟨rfl, Or.inl ⟨h0, rfl⟩⟩, fun y hy => hy.elim
              (fun ⟨_, h⟩ => h.elim And.right (fun ⟨h1', _⟩ => (hone_ne (h0.symm.trans h1')).elim))
              (fun ⟨hne, _⟩ => (hne rfl).elim)⟩
          · exact ⟨emp, Or.inl ⟨rfl, Or.inr ⟨h1, rfl⟩⟩, fun y hy => hy.elim
              (fun ⟨_, h⟩ => h.elim (fun ⟨h0', _⟩ => (hone_ne (h0'.symm.trans h1)).elim) And.right)
              (fun ⟨hne, _⟩ => (hne rfl).elim)⟩
        · exact ⟨val bit z, Or.inr ⟨hzw, app_val_of_funcOn hbit_f hz⟩, fun y hy => hy.elim
            (fun ⟨he, _⟩ => (hzw he).elim)
            (fun ⟨_, hbz⟩ => (val_eq_of_app hbit_f hz hbz).symm)⟩)
      (fun z y hz hy => by
        rcases hy with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, hbz⟩
        · exact (mem_two_iff hM _).mpr (Or.inr rfl)
        · exact (mem_two_iff hM _).mpr (Or.inl rfl)
        · exact (val_eq_of_app hbit_f hz hbz) ▸ val_mem_cod hbit_f hz)
    have hbit'_ne : val bit' w ≠ val bit w := by
      rcases hbit'v w hw_Tag with ⟨_, ⟨h0, he⟩ | ⟨h1, he⟩⟩ | ⟨hne, _⟩
      · rw [h0, he]; exact hone_ne.symm
      · rw [h1, he]; exact hone_ne
      · exact (hne rfl).elim
    have hbit'_eq : ∀ z : M, Mem z Tag → z ≠ w → val bit' z = val bit z := fun z hz hzw =>
      (hbit'v z hz).elim (fun ⟨he, _⟩ => (hzw he).elim) fun ⟨_, hbz⟩ => (val_eq_of_app hbit_f hz hbz).symm
    have hbit'_f := ((mem_funSpace_iff hM Tag (two_M hM) bit').mp hbit'm).2
    refine ⟨dom', bit', hdom'_m, hbit'm, hdom_sub,
      fun z hz => hbit'_eq z (hdom_fin.1 z hz) fun he => hw_nD (he ▸ (mem_binUnion_iff hM dom (val B emp) z).mpr (Or.inl hz)),
      fun g hgf hg => ⟨emp, i, om_zero hM, hi_om, ?_⟩⟩
    have hp0 : parity_M hM (A := Tag) g (val B emp) = parity_M hM (A := Tag) bit (val B emp) :=
      parity_congr hM fun z hz => by
        have heq := (hg z (hB0_sub z hz)).trans
          (hbit'_eq z (hB0_fin.1 z hz) fun he => hw_nD (he ▸ (mem_binUnion_iff hM dom (val B emp) z).mpr (Or.inr hz)))
        exact ⟨fun h => (heq.symm.trans (val_eq_of_app hgf (hB0_fin.1 z hz) h)) ▸ app_val_of_funcOn hbit_f (hB0_fin.1 z hz),
               fun h => (heq.trans (val_eq_of_app hbit_f (hB0_fin.1 z hz) h)) ▸ app_val_of_funcOn hgf (hB0_fin.1 z hz)⟩
    have hpi : parity_M hM (A := Tag) g (val B i) = parity_M hM (A := Tag) bit' (val B i) :=
      parity_congr hM fun z hz => by
        have heq := hg z (hBi_sub z hz)
        exact ⟨fun h => (heq.symm.trans (val_eq_of_app hgf (hBi_fin.1 z hz) h)) ▸ app_val_of_funcOn hbit'_f (hBi_fin.1 z hz),
               fun h => (heq.trans (val_eq_of_app hbit'_f (hBi_fin.1 z hz) h)) ▸ app_val_of_funcOn hgf (hBi_fin.1 z hz)⟩
    have hne : parity_M hM (A := Tag) bit' (val B i) ≠ parity_M hM (A := Tag) bit (val B i) :=
      parity_flip_at hM hBi_fin hw_Bi
        (fun z hz hzw => by
          have heq := hbit'_eq z (hBi_fin.1 z hz) hzw
          exact ⟨fun h => (heq.symm.trans (val_eq_of_app hbit'_f (hBi_fin.1 z hz) h)) ▸ app_val_of_funcOn hbit_f (hBi_fin.1 z hz),
                 fun h => (heq.trans (val_eq_of_app hbit_f (hBi_fin.1 z hz) h)) ▸ app_val_of_funcOn hbit'_f (hBi_fin.1 z hz)⟩)
        (by
          rcases (mem_two_iff hM _).mp (val_mem_cod hbit_f hw_Tag) with h0 | h1
          · have h1' : val bit' w = one_M := by
              rcases (mem_two_iff hM _).mp (val_mem_cod hbit'_f hw_Tag) with h0' | h1'
              · exact (hbit'_ne (h0'.trans h0.symm)).elim
              · exact h1'
            exact ⟨fun _ h => hone_ne (h0.symm.trans (val_eq_of_app hbit_f hw_Tag h)),
                   fun _ => h1' ▸ app_val_of_funcOn hbit'_f hw_Tag⟩
          · have h0' : val bit' w = emp := by
              rcases (mem_two_iff hM _).mp (val_mem_cod hbit'_f hw_Tag) with h0' | h1'
              · exact h0'
              · exact (hbit'_ne (h1'.trans h1.symm)).elim
            exact ⟨fun h => (hone_ne (h0'.symm.trans (val_eq_of_app hbit'_f hw_Tag h))).elim,
                   fun hn => (hn (h1 ▸ app_val_of_funcOn hbit_f hw_Tag)).elim⟩)
    rw [hp0, hpi, hfl]; exact hne.symm
  · refine ⟨dom', bit, hdom'_m, hbit, hdom_sub, fun _ _ => rfl, fun g hgf hg =>
      ⟨emp, i, om_zero hM, hi_om, ?_⟩⟩
    have hp0 : parity_M hM (A := Tag) g (val B emp) = parity_M hM (A := Tag) bit (val B emp) :=
      parity_congr hM fun z hz => by
        have heq := hg z (hB0_sub z hz)
        exact ⟨fun h => (heq.symm.trans (val_eq_of_app hgf (hB0_fin.1 z hz) h)) ▸ app_val_of_funcOn hbit_f (hB0_fin.1 z hz),
               fun h => (heq.trans (val_eq_of_app hbit_f (hB0_fin.1 z hz) h)) ▸ app_val_of_funcOn hgf (hB0_fin.1 z hz)⟩
    have hpi : parity_M hM (A := Tag) g (val B i) = parity_M hM (A := Tag) bit (val B i) :=
      parity_congr hM fun z hz => by
        have heq := hg z (hBi_sub z hz)
        exact ⟨fun h => (heq.symm.trans (val_eq_of_app hgf (hBi_fin.1 z hz) h)) ▸ app_val_of_funcOn hbit_f (hBi_fin.1 z hz),
               fun h => (heq.trans (val_eq_of_app hbit_f (hBi_fin.1 z hz) h)) ▸ app_val_of_funcOn hgf (hBi_fin.1 z hz)⟩
    rw [hp0, hpi]; exact hfl

/-! ### Patch chains and simultaneous splitting of bounded test families -/

noncomputable def Patch_M (hM : M ⊨ ZFC) (ω₁ : M) : M :=
  prod hM (finsetSet hM (Tag_M hM ω₁)) (funSpace hM (Tag_M hM ω₁) (two_M hM))

def Extends_M (a b : M) : Prop :=
  ∃ d1 b1 d2 b2 : M, a = pair d1 b1 ∧ b = pair d2 b2 ∧ Sub d1 d2 ∧
    ∀ w : M, Mem w d1 → val b2 w = val b1 w

lemma patch_limit_1170 (hM : M ⊨ ZFC) {ω₁ chain : M}
    (hchain : FuncOn chain om (Patch_M hM ω₁))
    (hext : ∀ n : M, Mem n om → Extends_M (val chain n) (val chain (succ hM n))) :
    ∃ g : M, Mem g (funSpace hM (Tag_M hM ω₁) (two_M hM)) ∧
      ∀ n d b w : M, Mem n om → val chain n = pair d b → Mem w d → val g w = val b w := by
  let Tag := Tag_M hM ω₁
  let Two := two_M hM
  have hmono : ∀ i j : M, Mem i om → Mem j om → (i = j ∨ Mem i j) →
      Extends_M (val chain i) (val chain j) := by
    intro i j hi hj hij
    let extFm : Fm :=
      exF fun d1 => exF fun b1 => exF fun d2 => exF fun b2 =>
        andF (app (varT 0) (varT 1) (pairT (varT d1) (varT b1)))
        (andF (app (varT 0) (varT 2) (pairT (varT d2) (varT b2)))
        (andF (subsetF (varT d1) (varT d2))
              (allIn (varT d1) fun w => exF fun v =>
                andF (app (varT b1) (varT w) (varT v)) (app (varT b2) (varT w) (varT v)))))
    have hreal_ext : ∀ a b : M, Mem a om → Mem b om →
        ((extFm 3).Realize Empty.elim ![chain, a, b] ↔ Extends_M (val chain a) (val chain b)) := fun a b ha hb => by
      obtain ⟨da, ba, hda, hba, hae⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain ha)
      obtain ⟨db, bb, hdb, hbb, hbe⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain hb)
      have hbaf := ((mem_funSpace_iff hM Tag Two ba).mp hba).2
      have hbbf := ((mem_funSpace_iff hM Tag Two bb).mp hbb).2
      have hdaf := (mem_finsetSet_iff hM Tag da).mp hda
      simp only [extFm, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_exF, realize_andF, realize_app,
        realize_pairT, realize_subsetF_var (show (3:ℕ) < 7 by omega) (show (5:ℕ) < 7 by omega),
        realize_allF, realize_impF, realize_memF,
        realize_varT_lt (show (0:ℕ) < 7 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega),
        realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 8 by omega),
        realize_varT_lt (show (4:ℕ) < 9 by omega), realize_varT_lt (show (6:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_eq, Extends_M]
      constructor
      · rintro ⟨d1, b1, d2, b2, h1, h2, hsub, hval⟩
        obtain ⟨hd1, hb1⟩ := (ax_pair_inj hM _ _ _ _).mp (hae.symm.trans (val_eq_of_app hchain ha h1))
        obtain ⟨hd2, hb2⟩ := (ax_pair_inj hM _ _ _ _).mp (hbe.symm.trans (val_eq_of_app hchain hb h2))
        rw [← hd1, ← hd2] at hsub; rw [← hd1] at hval
        exact ⟨da, ba, db, bb, hae, hbe, hsub, fun w hw => by
          obtain ⟨v, hv1, hv2⟩ := hval w hw
          exact (val_eq_of_app hbbf (hdaf.1 w hw) (hb2 ▸ hv2)).trans (val_eq_of_app hbaf (hdaf.1 w hw) (hb1 ▸ hv1)).symm⟩
      · rintro ⟨d1, b1, d2, b2, h1, h2, hsub, hval⟩
        obtain ⟨hd1, hb1⟩ := (ax_pair_inj hM _ _ _ _).mp (hae.symm.trans h1)
        obtain ⟨hd2, hb2⟩ := (ax_pair_inj hM _ _ _ _).mp (hbe.symm.trans h2)
        refine ⟨da, ba, db, bb, hae ▸ app_val_of_funcOn hchain ha, hbe ▸ app_val_of_funcOn hchain hb,
          by rwa [hd1, hd2], fun w hw => ?_⟩
        have hw' : Mem w d1 := hd1 ▸ hw
        have hv : val b2 w = val b1 w := hval w hw'
        rw [← hb1, ← hb2] at hv
        exact ⟨val ba w, app_val_of_funcOn hbaf (hdaf.1 w hw),
          hv ▸ app_val_of_funcOn hbbf (hdaf.1 w hw)⟩
    let indFm : Fm := impF (orF (eqF (varT 1) (varT 2)) (memF (varT 1) (varT 2)))
      (embedFm (extFm 3) (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 3))
    exact (om_induct_in hM indFm ![chain, i]
      (fun j => (indFm 3).Realize Empty.elim (Fin.snoc ![chain, i] j))
      (fun _ _ => Iff.rfl)
      (by
        simp only [indFm, realize_impF, realize_orF, realize_eqF, realize_memF, realize_embedFm,
          realize_varT_lt (show (1:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq]
        intro h0
        have harg : (fun r : Fin 3 => (Fin.snoc ![chain, i] emp : Fin 3 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 3) r)) = ![chain, i, emp] := by
          funext r; fin_cases r <;> simp [snoc_lt, snoc_eq]
        rw [harg, hreal_ext i emp hi (om_zero hM)]
        have hie : i = emp := h0.elim id (fun h => (ax_emptyset hM i h).elim)
        subst hie
        obtain ⟨d, b, _, _, hce⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain (om_zero hM))
        exact ⟨d, b, d, b, hce, hce, fun _ h => h, fun _ _ => rfl⟩)
      (fun k hk ih => by
        simp only [indFm, realize_impF, realize_orF, realize_eqF, realize_memF, realize_embedFm,
          realize_varT_lt (show (1:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq] at ih ⊢
        intro hks
        have harg : (fun r : Fin 3 => (Fin.snoc ![chain, i] (succ hM k) : Fin 3 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 3) r)) = ![chain, i, succ hM k] := by
          funext r; fin_cases r <;> simp [snoc_lt, snoc_eq]
        have hargk : (fun r : Fin 3 => (Fin.snoc ![chain, i] k : Fin 3 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 3) r)) = ![chain, i, k] := by
          funext r; fin_cases r <;> simp [snoc_lt, snoc_eq]
        rw [harg, hreal_ext i (succ hM k) hi (om_succ_mem hM hk)]
        rcases hks with rfl | hlt
        · obtain ⟨d, b, _, _, hce⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain (om_succ_mem hM hk))
          exact ⟨d, b, d, b, hce, hce, fun _ h => h, fun _ _ => rfl⟩
        · have hik : i = k ∨ Mem i k := ((mem_succ_iff hM k i).mp hlt).elim Or.inr Or.inl
          have ih' := ih hik; rw [hargk, hreal_ext i k hi hk] at ih'
          obtain ⟨d1, b1, d2, b2, e1, e2, hs1, hv1⟩ := ih'
          obtain ⟨d2', b2', d3, b3, e2', e3, hs2, hv2⟩ := hext k hk
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (e2.symm.trans e2')
          exact ⟨d1, b1, d3, b3, e1, e3, fun z hz => hs2 z (hs1 z hz),
            fun w hw => (hv2 w (hs1 w hw)).trans (hv1 w hw)⟩)
      j hj) |> fun h => by
        simp only [indFm, realize_impF, realize_orF, realize_eqF, realize_memF, realize_embedFm,
          realize_varT_lt (show (1:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq] at h
        have harg : (fun r : Fin 3 => (Fin.snoc ![chain, i] j : Fin 3 → M)
            ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin 3) r)) = ![chain, i, j] := by
          funext r; fin_cases r <;> simp [snoc_lt, snoc_eq]
        have := h hij; rwa [harg, hreal_ext i j hi hj] at this
  -- Define g(w) = val b w if ∃ n ∈ om, val chain n = pair d b ∧ w ∈ d; else emp.
  let gFm : Fm :=
    orF (exIn omT fun n => exF fun d => exF fun b =>
          andF (app (varT 0) (varT n) (pairT (varT d) (varT b)))
          (andF (memF (varT 1) (varT d)) (app (varT b) (varT 1) (varT 2))))
        (andF (notF (exIn omT fun n => exF fun d => exF fun b =>
                andF (app (varT 0) (varT n) (pairT (varT d) (varT b))) (memF (varT 1) (varT d))))
              (eqF (varT 2) empT))
  let Pg (w y : M) : Prop :=
    (∃ n d b : M, Mem n om ∧ val chain n = pair d b ∧ Mem w d ∧ y = val b w) ∨
    ((¬ ∃ n d b : M, Mem n om ∧ val chain n = pair d b ∧ Mem w d) ∧ y = emp)
  obtain ⟨g, hgm, hgv⟩ := mk_fun_of_graph hM Tag Two gFm ![chain] Pg
    (fun w y => by
      simp only [gFm, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_orF, BoundedFormula.realize_ex, realize_exF, realize_andF,
        realize_memF, realize_omT, realize_app, realize_pairT, realize_notF, realize_eqF, realize_empT,
        realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        realize_varT_lt (n := 4) (ℓ := 0) (by omega), realize_varT_lt (n := 4) (ℓ := 1) (by omega),
        realize_varT_lt (n := 4) (ℓ := 2) (by omega), realize_varT_lt (n := 4) (ℓ := 3) (by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_eq, Pg]
      have hpair : ∀ n d b : M, Mem n om → Mem w d →
          (App chain n (pair d b) ↔ val chain n = pair d b) := fun n d b hn _ =>
        ⟨fun h => val_eq_of_app hchain hn h, fun h => h ▸ app_val_of_funcOn hchain hn⟩
      refine or_congr ?_ (and_congr (not_congr ?_) Iff.rfl)
      · constructor
        · rintro ⟨n, hn, d, b, hc, hw, hby⟩
          have hce := val_eq_of_app hchain hn hc
          obtain ⟨d', b', hd', hb', he⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain hn)
          obtain ⟨hd_eq, hb_eq⟩ := (ax_pair_inj hM _ _ _ _).mp (he.symm.trans hce)
          subst hd_eq; subst hb_eq
          exact ⟨n, d', b', hn, hce, hw, (val_eq_of_app ((mem_funSpace_iff hM Tag Two b').mp hb').2
            (((mem_finsetSet_iff hM Tag d').mp hd').1 w hw) hby).symm⟩
        · rintro ⟨n, d, b, hn, hce, hw, rfl⟩
          obtain ⟨d', b', hd', hb', he⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain hn)
          obtain ⟨hd_eq, hb_eq⟩ := (ax_pair_inj hM _ _ _ _).mp (he.symm.trans hce)
          subst hd_eq; subst hb_eq
          exact ⟨n, hn, d', b', hce ▸ app_val_of_funcOn hchain hn, hw,
            app_val_of_funcOn ((mem_funSpace_iff hM Tag Two b').mp hb').2 (((mem_finsetSet_iff hM Tag d').mp hd').1 w hw)⟩
      · constructor
        · rintro ⟨n, hn, d, b, hc, hw⟩; exact ⟨n, d, b, hn, val_eq_of_app hchain hn hc, hw⟩
        · rintro ⟨n, d, b, hn, hce, hw⟩; exact ⟨n, hn, d, b, hce ▸ app_val_of_funcOn hchain hn, hw⟩)
    (fun w _ => by
      have huniq : ∀ n₁ d₁ b₁ n₂ d₂ b₂ : M, Mem n₁ om → Mem n₂ om →
          val chain n₁ = pair d₁ b₁ → val chain n₂ = pair d₂ b₂ →
          Mem w d₁ → Mem w d₂ → val b₁ w = val b₂ w := fun n₁ d₁ b₁ n₂ d₂ b₂ h1 h2 e1 e2 hw1 hw2 => by
        rcases ord_trichotomy (om_isOrd hM) h1 h2 with rfl | hlt | hgt
        · obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (e1.symm.trans e2); rfl
        · obtain ⟨d1', b1', d2', b2', f1, f2, _, hv⟩ := hmono n₁ n₂ h1 h2 (Or.inr hlt)
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (e1.symm.trans f1)
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (e2.symm.trans f2)
          exact (hv w hw1).symm
        · obtain ⟨d2', b2', d1', b1', f2, f1, _, hv⟩ := hmono n₂ n₁ h2 h1 (Or.inr hgt)
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (e2.symm.trans f2)
          obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (e1.symm.trans f1)
          exact hv w hw2
      by_cases hex : ∃ n d b : M, Mem n om ∧ val chain n = pair d b ∧ Mem w d
      · obtain ⟨n, d, b, hn, hce, hw⟩ := hex
        exact ⟨val b w, Or.inl ⟨n, d, b, hn, hce, hw, rfl⟩, fun y hy => hy.elim
          (fun ⟨n', d', b', hn', hce', hw', he⟩ => by rw [he]; exact huniq n' d' b' n d b hn' hn hce' hce hw' hw)
          (fun ⟨hnex, _⟩ => (hnex ⟨n, d, b, hn, hce, hw⟩).elim)⟩
      · exact ⟨emp, Or.inr ⟨hex, rfl⟩, fun y hy => hy.elim
          (fun ⟨n, d, b, hn, hce, hw, _⟩ => (hex ⟨n, d, b, hn, hce, hw⟩).elim) And.right⟩)
    (fun w y _ hy => by
      rcases hy with ⟨n, d, b, hn, hce, hw, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨d', b', hd', hb', he⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain hn)
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (he.symm.trans hce)
        exact val_mem_cod ((mem_funSpace_iff hM Tag Two b').mp hb').2 ((mem_finsetSet_iff hM Tag d').mp hd' |>.1 w hw)
      · exact (mem_two_iff hM _).mpr (Or.inl rfl))
  refine ⟨g, hgm, fun n d b w hn hce hw => ?_⟩
  have hwTag : Mem w Tag := by
    obtain ⟨d', b', hd', _, he⟩ := (mem_prod_iff hM _ _ _).mp (val_mem_cod hchain hn)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (he.symm.trans hce)
    exact ((mem_finsetSet_iff hM Tag d').mp hd').1 w hw
  rcases hgv w hwTag with ⟨n', d', b', hn', hce', hw', he⟩ | ⟨hnex, _⟩
  · rw [he]; rcases ord_trichotomy (om_isOrd hM) hn' hn with rfl | hlt | hgt
    · obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hce'.symm.trans hce); rfl
    · obtain ⟨d1, b1, d2, b2, f1, f2, _, hv⟩ := hmono n' n hn' hn (Or.inr hlt)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hce'.symm.trans f1)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hce.symm.trans f2)
      exact (hv w hw').symm
    · obtain ⟨d2, b2, d1, b1, f2, f1, _, hv⟩ := hmono n n' hn hn' (Or.inr hgt)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hce.symm.trans f2)
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp (hce'.symm.trans f1)
      exact hv w hw
  · exact (hnex ⟨n, d, b, hn, hce, hw⟩).elim

end Scheme1170

end Erdos1170V2




