import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Colour1170B

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
CH_negative1170: negative partition relation at omega_2 under CH.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Colour1170C
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### CH_negative1170 -/

theorem CH_negative1170 (hM : M ⊨ ZFC) {ω₁ ω₂ e_ch : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (he : BijOn_M e_ch ω₁ (pow om)) :
    ∃ δ : M, Mem δ ω₂ ∧ ∃ R : M, ¬ Homog true R δ ω₂ ∧ ¬ Homog false R δ ω₂ := by
  obtain ⟨H, G, code, hH, hG, hcode, hapart, hguard, hsplit⟩ := scheme1170_exists hM hω₁ hω₂ he
  obtain ⟨K, hK, hKi⟩ := key_family_exists hM hω₁ hω₂
  obtain ⟨W, hW, _, hW_step⟩ := word_exists hM hω₁ hω₂ hK hKi
  obtain ⟨addG, haddF, hadd⟩ := omAddGraph_exists hM
  obtain ⟨δ, hδ, htarget⟩ := target_exists hM hω₁ hω₂
  let ev := isEvenFun hM
  -- Define R = {pair a t ∈ ω₂ × ω₂ | paintOn (toFinset (W t a)) t = one_M} via sep_exists!
  -- Params: 0=ω₁, 1=ω₂, 2=H, 3=G, 4=W, 5=ev; q=6.
  let RFm' : L.BoundedFormula Empty 7 :=
    (exIn (varT 1) fun a => exIn (varT 1) fun t =>
      andF (eqF (varT 6) (pairT (varT a) (varT t)))
        (exF fun w => andF (embedFm val2EqFm (![⟨4, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10))
          (exF fun len => exF fun fn => andF (eqF (varT w) (pairT (varT len) (varT fn)))
            (exIn (varT 0) fun m =>
              andF (exIn (varT len) fun i0 => app (varT fn) (varT i0) (varT m))
              (andF (allIn (varT len) fun i => allF fun v => impF (app (varT fn) (varT i) (varT v))
                      (orF (eqF (varT v) (varT m)) (memF (varT v) (varT m))))
              (exF fun ht => andF (app (varT 2) (varT t) (varT ht))
              (exF fun Lset => andF
                (allF fun z => iffF (memF (varT z) (varT Lset))
                  (exIn (varT len) fun i => exF fun v => andF (app (varT fn) (varT i) (varT v))
                    (exF fun c => andF (app (varT ht) (varT v) (varT c))
                      (andF (orF (eqF (varT c) (varT m)) (memF (varT c) (varT m)))
                        (eqF (varT z) (pairT empT (pairT (varT v) (varT c))))))))
                (exF fun gm => andF (app (varT 3) (varT m) (varT gm))
                  (exF fun r => andF (eqF (varT r) (powT empT))
                    (embedFm isParityFm (![⟨5, by omega⟩, ⟨15, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] : Fin 4 → Fin 17))))))))))) 7
  obtain ⟨R, hR0⟩ := sep_exists hM RFm' ![ω₁, ω₂, H, G, W, ev] (prod hM ω₂ ω₂)
  have hR_spec : ∀ a t : M, Mem a ω₂ → Mem t ω₂ →
      (Mem (pair a t) R ↔
        paintOn hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W t) a)) t = one_M) := by
    intro a t ha ht
    have hone_eq : (one_M : M) = pow emp := rfl
    have hpat := (pair_mem_prod_iff hM ω₂ ω₂ a t).mpr ⟨ha, ht⟩
    have hwt_m := val_mem_cod hW ht
    have hwt_f := ((mem_funSpace_iff hM ω₂ (wordsSet hM ω₁) (val W t)).mp hwt_m).2
    have hwm := val_mem_cod hwt_f ha
    have hwi := isWord_of_mem hM hwm
    have hwf := ((mem_funSpace_iff hM _ ω₁ _).mp hwi.2.1).2
    have hht_m := val_mem_cod hH ht
    have hht_f := ((mem_funSpace_iff hM ω₁ ω₁ (val H t)).mp hht_m).2
    let ps : Fin 6 → M := ![ω₁, ω₂, H, G, W, ev]
    have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
    have hps1 : ps ⟨1, by omega⟩ = ω₂ := rfl
    have hps2 : ps ⟨2, by omega⟩ = H := rfl
    have hps3 : ps ⟨3, by omega⟩ = G := rfl
    have hps4 : ps ⟨4, by omega⟩ = W := rfl
    have hps5 : ps ⟨5, by omega⟩ = ev := rfl
    have hR1 : Mem (pair a t) R ↔ RFm'.Realize Empty.elim (Fin.snoc ps (pair a t)) :=
      (hR0 (pair a t)).trans ⟨And.right, fun h => ⟨hpat, h⟩⟩
    rw [hR1]
    change RFm'.Realize Empty.elim (Fin.snoc ps (pair a t)) ↔ _
    simp only [RFm', exIn, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      BoundedFormula.realize_ex, realize_andF, realize_memF, realize_eqF, realize_pairT,
      realize_embedFm, realize_app, realize_allF, realize_impF, realize_orF,
      realize_iffF, realize_empT, realize_powT,
      realize_varT_lt (show (0:ℕ) < 13 by omega),
      realize_varT_lt (show (1:ℕ) < 8 by omega), realize_varT_lt (show (1:ℕ) < 9 by omega),
      realize_varT_lt (show (2:ℕ) < 14 by omega), realize_varT_lt (show (3:ℕ) < 16 by omega),
      realize_varT_lt (show (6:ℕ) < 9 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 14 by omega),
      realize_varT_lt (show (9:ℕ) < 12 by omega),
      realize_varT_lt (show (10:ℕ) < 12 by omega), realize_varT_lt (show (10:ℕ) < 14 by omega),
      realize_varT_lt (show (10:ℕ) < 17 by omega),
      realize_varT_lt (show (11:ℕ) < 12 by omega), realize_varT_lt (show (11:ℕ) < 14 by omega),
      realize_varT_lt (show (11:ℕ) < 15 by omega), realize_varT_lt (show (11:ℕ) < 18 by omega),
      realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 14 by omega),
      realize_varT_lt (show (12:ℕ) < 15 by omega), realize_varT_lt (show (12:ℕ) < 16 by omega),
      realize_varT_lt (show (12:ℕ) < 19 by omega),
      realize_varT_lt (show (13:ℕ) < 14 by omega), realize_varT_lt (show (13:ℕ) < 15 by omega),
      realize_varT_lt (show (13:ℕ) < 19 by omega),
      realize_varT_lt (show (14:ℕ) < 15 by omega), realize_varT_lt (show (14:ℕ) < 16 by omega),
      realize_varT_lt (show (14:ℕ) < 17 by omega),
      realize_varT_lt (show (15:ℕ) < 16 by omega), realize_varT_lt (show (15:ℕ) < 17 by omega),
      realize_varT_lt (show (15:ℕ) < 19 by omega),
      realize_varT_lt (show (16:ℕ) < 17 by omega), realize_varT_lt (show (16:ℕ) < 18 by omega),
      realize_varT_lt (show (17:ℕ) < 18 by omega), realize_varT_lt (show (17:ℕ) < 19 by omega),
      realize_varT_lt (show (18:ℕ) < 19 by omega),
      snoc_lt _ _ (show (0:ℕ) < 13 by omega) (show (0:ℕ) < 12 by omega),
      snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega),
      snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
      snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
      snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega),
      snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
      snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
      snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
      snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
      snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 16 by omega) (show (3:ℕ) < 15 by omega),
      snoc_lt _ _ (show (3:ℕ) < 15 by omega) (show (3:ℕ) < 14 by omega),
      snoc_lt _ _ (show (3:ℕ) < 14 by omega) (show (3:ℕ) < 13 by omega),
      snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
      snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
      snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
      snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
      snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega),
      snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
      snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
      snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (10:ℕ) < 17 by omega) (show (10:ℕ) < 16 by omega),
      snoc_lt _ _ (show (10:ℕ) < 16 by omega) (show (10:ℕ) < 15 by omega),
      snoc_lt _ _ (show (10:ℕ) < 15 by omega) (show (10:ℕ) < 14 by omega),
      snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega),
      snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (11:ℕ) < 18 by omega) (show (11:ℕ) < 17 by omega),
      snoc_lt _ _ (show (11:ℕ) < 17 by omega) (show (11:ℕ) < 16 by omega),
      snoc_lt _ _ (show (11:ℕ) < 16 by omega) (show (11:ℕ) < 15 by omega),
      snoc_lt _ _ (show (11:ℕ) < 15 by omega) (show (11:ℕ) < 14 by omega),
      snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_lt _ _ (show (12:ℕ) < 16 by omega) (show (12:ℕ) < 15 by omega),
      snoc_lt _ _ (show (12:ℕ) < 15 by omega) (show (12:ℕ) < 14 by omega),
      snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (12:ℕ) < 19 by omega) (show (12:ℕ) < 18 by omega),
      snoc_lt _ _ (show (12:ℕ) < 18 by omega) (show (12:ℕ) < 17 by omega),
      snoc_lt _ _ (show (12:ℕ) < 17 by omega) (show (12:ℕ) < 16 by omega),
      snoc_lt _ _ (show (12:ℕ) < 16 by omega) (show (12:ℕ) < 15 by omega),
      snoc_lt _ _ (show (12:ℕ) < 15 by omega) (show (12:ℕ) < 14 by omega),
      snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (13:ℕ) < 19 by omega) (show (13:ℕ) < 18 by omega),
      snoc_lt _ _ (show (13:ℕ) < 18 by omega) (show (13:ℕ) < 17 by omega),
      snoc_lt _ _ (show (13:ℕ) < 17 by omega) (show (13:ℕ) < 16 by omega),
      snoc_lt _ _ (show (13:ℕ) < 16 by omega) (show (13:ℕ) < 15 by omega),
      snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega),
      snoc_lt _ _ (show (14:ℕ) < 17 by omega) (show (14:ℕ) < 16 by omega),
      snoc_lt _ _ (show (14:ℕ) < 16 by omega) (show (14:ℕ) < 15 by omega),
      snoc_lt _ _ (show (15:ℕ) < 19 by omega) (show (15:ℕ) < 18 by omega),
      snoc_lt _ _ (show (15:ℕ) < 18 by omega) (show (15:ℕ) < 17 by omega),
      snoc_lt _ _ (show (15:ℕ) < 17 by omega) (show (15:ℕ) < 16 by omega),
      snoc_lt _ _ (show (16:ℕ) < 18 by omega) (show (16:ℕ) < 17 by omega),
      snoc_lt _ _ (show (17:ℕ) < 19 by omega) (show (17:ℕ) < 18 by omega),
      snoc_eq, hps0, hps1, hps2, hps3, ← hone_eq]
    have hAF := toFinset_isFinset hM hwm
    constructor
    · rintro ⟨a', _, t', _, he, w, hv2, len, fn, hwp, m, hmω, ⟨i0, hi0, hi0m⟩, hmax_f,
        ht0, hHt, Lset, hLset, gm, hgm, r, hr_eq, hpar⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      have hweq : w = val (val W t) a := (val2_iff_eq hW ht ha).mp ((realize_val2EqFm W t a w).mp (by
        have harg1 : (fun j : Fin 4 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (pair a t)) a) t) w : Fin 10 → M)
              ((![⟨4, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10) j)) =
            ![W, t, a, w] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps4 | rfl
        rwa [harg1] at hv2))
      subst hweq
      obtain ⟨hleq, hfeq⟩ := (ax_pair_inj hM _ _ _ _).mp (hwp.symm.trans hwi.2.2)
      subst hleq; subst hfeq
      have hhteq := (val_eq_of_app hH ht hHt).symm; subst hhteq
      have hgmeq := (val_eq_of_app hG hmω hgm).symm; subst hgmeq
      have hmA : Mem m (toFinset_word hM (A := ω₁) (val (val W t) a)) :=
        (mem_toFinset_iff hM hwm).mpr ⟨i0, hi0, val_eq_of_app hwf hi0 hi0m⟩
      have hmaxA : ∀ v : M, Mem v (toFinset_word hM (A := ω₁) (val (val W t) a)) → v = m ∨ Mem v m := fun v hv => by
        obtain ⟨i, hi, hiv⟩ := (mem_toFinset_iff hM hwm).mp hv
        exact hmax_f i hi v (hiv ▸ app_val_of_funcOn hwf hi)
      have hLspec : ∀ z : M, Mem z Lset ↔ ∃ v : M, Mem v (toFinset_word hM (A := ω₁) (val (val W t) a)) ∧
          (val (val H t) v = m ∨ Mem (val (val H t) v) m) ∧ z = pair emp (pair v (val (val H t) v)) := fun z =>
        (hLset z).trans ⟨fun ⟨i, hi, v, hv, c, hc, hcm, hez⟩ => by
            have hveq := (val_eq_of_app hwf hi hv).symm
            have hceq := (val_eq_of_app hht_f (hveq ▸ val_mem_cod hwf hi) hc).symm
            exact ⟨v, (mem_toFinset_iff hM hwm).mpr ⟨i, hi, hveq.symm⟩, hceq ▸ hcm, by rw [hez, hceq]⟩,
          fun ⟨v, hv, hcm, hez⟩ => by
            obtain ⟨i, hi, hiv⟩ := (mem_toFinset_iff hM hwm).mp hv
            exact ⟨i, hi, v, hiv ▸ app_val_of_funcOn hwf hi, val (val H t) v,
              app_val_of_funcOn hht_f (hAF.1 v hv), hcm, hez⟩⟩
      have hLsub : Sub Lset (Tag_M hM ω₁) := fun z hz => by
        obtain ⟨v, hv, _, rfl⟩ := (hLspec z).mp hz
        exact (pair_mem_prod_iff hM om _ emp _).mpr ⟨om_zero hM,
          (pair_mem_prod_iff hM ω₁ ω₁ v _).mpr ⟨hAF.1 v hv, val_mem_cod hht_f (hAF.1 v hv)⟩⟩
      obtain ⟨B, L0, _, hB0, hL0F, hL0, hpval⟩ := paintOn_eval (G := G) hM hω₁.1 hH ht hAF hmA hmaxA
      have hLeq : Lset = L0 := ax_ext hM _ _ fun z => by
        rw [hLspec z, hL0 z]
        exact exists_congr fun v => by rw [hB0]; tauto
      subst hLeq
      have harg2 : (fun j : Fin 4 =>
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc ps (pair a t)) a) t) (val (val W t) a))
            (wlen hM (A := ω₁) (val (val W t) a))) (wfn hM (A := ω₁) (val (val W t) a))) m)
            (val H t)) Lset) (val G m)) r : Fin 17 → M)
            ((![⟨5, by omega⟩, ⟨15, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] : Fin 4 → Fin 17) j)) =
          ![ev, val G m, Lset, r] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps5 | rfl
      have hpar' := (realize_isParityFm hM ((mem_funSpace_iff hM _ _ (val G m)).mp (val_mem_cod hG hmω)).2 hL0F).mp
        (by rwa [harg2] at hpar)
      rw [hpval, ← hr_eq]; exact hpar'.symm
    · intro hpaint
      let Aset := toFinset_word hM (A := ω₁) (val (val W t) a)
      have hAne : Aset ≠ emp := fun he => emp_ne_one hM (by
        have hpe : paintOn hM ω₁ H G emp t = emp := by
          unfold paintOn; rw [dif_neg]; rintro ⟨m, hm, _⟩; exact ax_emptyset hM m hm
        rw [← hpaint, show toFinset_word hM (A := ω₁) (val (val W t) a) = emp from he, hpe])
      obtain ⟨m, hmA, hmaxA⟩ := finset_nonempty_max hM hω₁.1 hAF hAne
      have hmω := hAF.1 m hmA
      obtain ⟨i0, hi0, hi0m⟩ := (mem_toFinset_iff hM hwm).mp hmA
      obtain ⟨B, Lset, _, hB0, hLF, hL, hpval⟩ := paintOn_eval (G := G) hM hω₁.1 hH ht hAF hmA hmaxA
      refine ⟨a, ha, t, ht, rfl, val (val W t) a, ?_,
        wlen hM (A := ω₁) (val (val W t) a), wfn hM (A := ω₁) (val (val W t) a), hwi.2.2,
        m, hmω, ⟨i0, hi0, hi0m ▸ app_val_of_funcOn hwf hi0⟩,
        fun i hi v hv => hmaxA v ((mem_toFinset_iff hM hwm).mpr ⟨i, hi, val_eq_of_app hwf hi hv⟩),
        val H t, app_val_of_funcOn hH ht, Lset, ?_,
        val G m, app_val_of_funcOn hG hmω, one_M, rfl, ?_⟩
      · have harg1 : (fun j : Fin 4 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (pair a t)) a) t) (val (val W t) a) : Fin 10 → M)
              ((![⟨4, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10) j)) =
            ![W, t, a, val (val W t) a] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps4 | rfl
        rw [harg1]; exact (realize_val2EqFm W t a _).mpr ((val2_iff_eq hW ht ha).mpr rfl)
      · intro z; rw [hL z]
        constructor
        · rintro ⟨v, hvB, rfl⟩
          obtain ⟨hvA, hcm⟩ := (hB0 v).mp hvB
          obtain ⟨i, hi, hiv⟩ := (mem_toFinset_iff hM hwm).mp hvA
          exact ⟨i, hi, v, hiv ▸ app_val_of_funcOn hwf hi, val (val H t) v,
            app_val_of_funcOn hht_f (hAF.1 v hvA), hcm, rfl⟩
        · rintro ⟨i, hi, v, hv, c, hc, hcm, rfl⟩
          have hveq := (val_eq_of_app hwf hi hv).symm
          have hceq := (val_eq_of_app hht_f (hveq ▸ val_mem_cod hwf hi) hc).symm
          have hvA := (mem_toFinset_iff hM hwm).mpr ⟨i, hi, hveq.symm⟩
          exact ⟨v, (hB0 v).mpr ⟨hvA, hceq ▸ hcm⟩, by rw [hceq]⟩
      · have harg2 : (fun j : Fin 4 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc (Fin.snoc ps (pair a t)) a) t) (val (val W t) a))
              (wlen hM (A := ω₁) (val (val W t) a))) (wfn hM (A := ω₁) (val (val W t) a))) m)
              (val H t)) Lset) (val G m)) one_M : Fin 17 → M)
              ((![⟨5, by omega⟩, ⟨15, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] : Fin 4 → Fin 17) j)) =
            ![ev, val G m, Lset, one_M] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps5 | rfl
        rw [harg2]
        exact (realize_isParityFm hM ((mem_funSpace_iff hM _ _ (val G m)).mp (val_mem_cod hG hmω)).2 hLF).mpr
          (hpval.symm.trans hpaint).symm
  -- Apply target_exists to R and derive contradiction via row_split_1170!
  refine ⟨δ, hδ, R, ?_, ?_⟩
  · intro hhom
    obtain ⟨Hb, T, S, hHb, hT, hHrow, hHcol, hTrow, hTcol, hSdef, hSlt, hSns, z, hz⟩ := htarget R (Or.inl hhom)
    have hSsub : Sub S ω₂ := fun a ha => by
      obtain ⟨i, p, hi, hp, rfl⟩ := (hSdef a).mp ha
      exact val_mem_cod hHb ((pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩)
    obtain ⟨a, haS, n, i, j, hn, hi, hj, hne⟩ :=
      row_split_1170 hM hω₁ hω₂ hH hG hcode hapart hguard hsplit hKi hW hW_step hadd haddF hT hTrow hTcol hSsub hSns
        (fun a ha => hSlt a ha emp emp (om_zero hM) (om_zero hM))
    have hti := val_mem_cod hT ((pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩)
    have htj := val_mem_cod hT ((pair_mem_prod_iff hM om om n j).mpr ⟨hn, hj⟩)
    have hci := paintOn_mem_two hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n i))) a)) (val T (pair n i))
    have hcj := paintOn_mem_two hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n j))) a)) (val T (pair n j))
    have hz_i := hz a haS n i hn hi; have hz_j := hz a haS n j hn hj
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz_i hz_j
      have e1 : _ = emp := ((mem_two_iff hM _).mp hci).resolve_right fun h => hz_i ((hR_spec a _ (hSsub a haS) hti).mpr h)
      have e2 : _ = emp := ((mem_two_iff hM _).mp hcj).resolve_right fun h => hz_j ((hR_spec a _ (hSsub a haS) htj).mpr h)
      exact hne (e1.trans e2.symm)
    · simp only [↓reduceIte] at hz_i hz_j
      exact hne (((hR_spec a _ (hSsub a haS) hti).mp hz_i).trans ((hR_spec a _ (hSsub a haS) htj).mp hz_j).symm)
  · intro hhom
    obtain ⟨Hb, T, S, hHb, hT, _, _, hTrow, hTcol, hSdef, hSlt, hSns, z, hz⟩ := htarget R (Or.inr hhom)
    have hSsub : Sub S ω₂ := fun a ha => by
      obtain ⟨i, p, hi, hp, rfl⟩ := (hSdef a).mp ha
      exact val_mem_cod hHb ((pair_mem_prod_iff hM ω₁ ω₁ i p).mpr ⟨hi, hp⟩)
    obtain ⟨a, haS, n, i, j, hn, hi, hj, hne⟩ :=
      row_split_1170 hM hω₁ hω₂ hH hG hcode hapart hguard hsplit hKi hW hW_step hadd haddF hT hTrow hTcol hSsub hSns
        (fun a ha => hSlt a ha emp emp (om_zero hM) (om_zero hM))
    have hti := val_mem_cod hT ((pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩)
    have htj := val_mem_cod hT ((pair_mem_prod_iff hM om om n j).mpr ⟨hn, hj⟩)
    have hci := paintOn_mem_two hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n i))) a)) (val T (pair n i))
    have hcj := paintOn_mem_two hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n j))) a)) (val T (pair n j))
    have hz_i := hz a haS n i hn hi; have hz_j := hz a haS n j hn hj
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz_i hz_j
      have e1 : _ = emp := ((mem_two_iff hM _).mp hci).resolve_right fun h => hz_i ((hR_spec a _ (hSsub a haS) hti).mpr h)
      have e2 : _ = emp := ((mem_two_iff hM _).mp hcj).resolve_right fun h => hz_j ((hR_spec a _ (hSsub a haS) htj).mpr h)
      exact hne (e1.trans e2.symm)
    · simp only [↓reduceIte] at hz_i hz_j
      exact hne (((hR_spec a _ (hSsub a haS) hti).mp hz_i).trans ((hR_spec a _ (hSsub a haS) htj).mp hz_j).symm)

end Colour1170C

end Erdos1170V2
