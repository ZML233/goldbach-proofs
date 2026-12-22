import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Colour1170

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Row splitting lemma under CH.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Colour1170B
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

theorem row_split_1170 (hM : M ⊨ ZFC) {ω₁ ω₂ H G code K W addG T S : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (hH : FuncOn H ω₂ (funSpace hM ω₁ ω₁))
    (hG : FuncOn G ω₁ (funSpace hM (Tag_M hM ω₁) (two_M hM)))
    (hcode : InjOn_M code (Test_M hM ω₁) ω₁)
    (hapart : ∀ s t : M, Mem s ω₂ → Mem t ω₂ → Mem s t →
      ∃ b : M, Mem b ω₁ ∧ ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
        val (val H s) y ≠ val (val H t) y ∧ Mem (val (val H s) y) (val (val H t) y))
    (hguard : ∀ t s B : M, Mem t ω₂ → FuncOn s om t → Mem B (Test_M hM ω₁) →
      ∃ b : M, Mem b ω₁ ∧ ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
        ∀ p : M, Mem p (Pat_M hM ω₁) → (∀ k v : M, Mem (pair k v) p → v = y ∨ Mem v y) →
        ∀ T' : M, Mem T' (Test_M hM ω₁) →
          (∀ i : M, Mem i om → ∀ w : M, Mem w (val T' i) ↔
            Mem w (val B i) ∨ ∃ k v : M, Mem k om ∧ Mem v ω₁ ∧ Mem (pair k v) p ∧
              w = pair k (pair v (val (val H (val s i)) v))) →
          Mem (val code T') (val (val H t) y))
    (hsplit : ∀ m B : M, Mem m ω₁ → Mem B (Test_M hM ω₁) →
      InjOn_M B om (finsetSet hM (Tag_M hM ω₁)) →
      (val code B = m ∨ Mem (val code B) m) →
      ∃ i j : M, Mem i om ∧ Mem j om ∧
        parity_M hM (A := Tag_M hM ω₁) (val G m) (val B i) ≠
        parity_M hM (A := Tag_M hM ω₁) (val G m) (val B j))
    (hKi : ∀ t : M, Mem t ω₂ → InjOn_M (val K t) t ω₁)
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hW_step : ∀ t a d : M, Mem t ω₂ → Mem a t → IsPivot K t a d →
      val (val W t) a = snocWord hM (A := ω₁) (val (val W d) a) (val (val K t) d))
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om)
    (hT : FuncOn T (prod hM om om) ω₂)
    (hT_row : ∀ i p q : M, Mem i om → Mem p om → Mem q om → Mem p q →
      Mem (val T (pair i p)) (val T (pair i q)))
    (hT_col : ∀ i j p q : M, Mem i om → Mem j om → Mem p om → Mem q om → Mem i j →
      Mem (val T (pair i p)) (val T (pair j q)))
    (hSsub : Sub S ω₂) (hS : ¬ Small hM ω₂ S)
    (hSlt : ∀ a : M, Mem a S → Mem a (val T (pair emp emp))) :
    ∃ a : M, Mem a S ∧ ∃ n i j : M, Mem n om ∧ Mem i om ∧ Mem j om ∧
      paintOn hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n i))) a)) (val T (pair n i)) ≠
      paintOn hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n j))) a)) (val T (pair n j)) := by
  let om2 := prod hM om om
  let t0 := val T (pair emp emp)
  have h0_om : Mem (emp : M) om := om_zero hM
  have h00 : Mem (pair emp emp) om2 := (pair_mem_prod_iff hM om om emp emp).mpr ⟨h0_om, h0_om⟩
  have ht0 : Mem t0 ω₂ := val_mem_cod hT h00
  have h0_lt_succ : ∀ k : M, Mem k om → Mem emp (succ hM k) := fun k hk => by
    rcases ord_trichotomy_all hM (ord_mem_isOrd hM (om_isOrd hM) h0_om)
        (ord_succ hM (ord_mem_isOrd hM (om_isOrd hM) hk)) with he | hlt | hgt
    · exact (ax_emptyset hM k (he.symm ▸ (mem_succ_iff hM k k).mpr (Or.inr rfl))).elim
    · exact hlt
    · exact (ax_emptyset hM _ hgt).elim
  have ht_min : ∀ p : M, Mem p om2 → t0 = val T p ∨ Mem t0 (val T p) := fun p hp => by
    obtain ⟨i, j, hi, hj, rfl⟩ := (mem_prod_iff hM om om p).mp hp
    rcases om_zero_or_succ hM hi with rfl | ⟨i', hi', rfl⟩
    · rcases om_zero_or_succ hM hj with rfl | ⟨j', hj', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (hT_row emp emp (succ hM j') h0_om h0_om hj (h0_lt_succ j' hj'))
    · exact Or.inr (hT_col emp (succ hM i') emp j h0_om hi h0_om hj (h0_lt_succ i' hi'))
  obtain ⟨A, hAS, hAns, P, R, hP_mem, hR_mem, hjoin⟩ :=
    joint_1170 hM hω₁ hω₂ hKi hW hW_step hadd haddF hT ht_min hSsub hS hSlt
  obtain ⟨a0, ha0A⟩ := largeNonempty hM hAns
  obtain ⟨Rf, hRf, hRfv⟩ := suffix_fun_exists hM hW hT hadd haddF (hSsub a0 (hAS a0 ha0A))
    (hP_mem a0 ha0A) hR_mem (hjoin a0 ha0A)
  -- Step 1: b₁ strictly above all letters of R(p) for p ∈ om × om.
  have h01 : Mem (emp : M) ω₁ := ord_trans hω₁.1 (om_lt_ω₁ hM hω₁) emp h0_om
  have hom2_c : Countable_M om2 := countable_prod hM (countable_om hM) (countable_om hM)
  let b1Fm : L.BoundedFormula Empty 3 :=
    (exF fun w => andF (app (varT 0) (varT 1) (varT w))
      (exF fun len => exF fun fn => andF (eqF (varT w) (pairT (varT len) (varT fn)))
        (allIn (varT len) fun k => allF fun v => impF (app (varT fn) (varT k) (varT v))
          (memF (varT v) (varT 2))))) 3
  obtain ⟨b1, hb1, hb1_spec⟩ := uniform_at_1170 hM hω₁ hom2_c b1Fm ![Rf]
    (fun p b => ∃ w : M, App Rf p w ∧ ∃ len fn : M, w = pair len fn ∧
      ∀ k : M, Mem k len → ∀ v : M, App fn k v → Mem v b)
    (fun p b => by
      let ps : Fin 1 → M := ![Rf]
      have hps0 : ps ⟨0, by omega⟩ = Rf := rfl
      change b1Fm.Realize Empty.elim (Fin.snoc (Fin.snoc ps p) b) ↔ _
      simp only [b1Fm, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_andF, realize_app, realize_eqF,
        realize_pairT, realize_allF, realize_impF, realize_memF,
        realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 8 by omega),
        realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_eq, hps0])
    (fun p c1 c2 _ _ hc2 hlt ⟨w, hw, len, fn, hp, hall⟩ =>
      ⟨w, hw, len, fn, hp, fun k hk v hv => ord_trans (ord_mem_isOrd hM hω₁.1 hc2) hlt v (hall k hk v hv)⟩)
    (fun p hp => by
      have hwm := val_mem_cod hRf hp
      have hwi := isWord_of_mem hM hwm
      have hwf := ((mem_funSpace_iff hM _ ω₁ _).mp hwi.2.1).2
      have hlenc : Countable_M (wlen hM (A := ω₁) (val Rf p)) :=
        injects_of_sub hM fun x hx => ord_trans (om_isOrd hM) hwi.1 x hx
      obtain ⟨bp, hbp, hbd⟩ := upper_bound_ω₁ hM hω₁ hlenc hwf
      refine ⟨bp, hbp, val Rf p, app_val_of_funcOn hRf hp,
        wlen hM (A := ω₁) (val Rf p), wfn hM (A := ω₁) (val Rf p), hwi.2.2,
        fun k hk v hv => (val_eq_of_app hwf hk hv) ▸ hbd k hk⟩)
  have hsuf_lt : ∀ p v : M, Mem p om2 → wmem hM (A := ω₁) v (val Rf p) → Mem v b1 := by
    intro p v hp ⟨k, hk, hvk⟩
    obtain ⟨w, hw, len, fn, hpair, hall⟩ := hb1_spec p hp
    have hwm := val_mem_cod hRf hp
    have hwi := isWord_of_mem hM hwm
    have hwf := ((mem_funSpace_iff hM _ ω₁ _).mp hwi.2.1).2
    have hweq : w = val Rf p := (val_eq_of_app hRf hp hw).symm
    obtain ⟨hleq, hfeq⟩ := (ax_pair_inj hM _ _ _ _).mp ((hweq ▸ hpair).symm.trans hwi.2.2)
    subst hleq; subst hfeq
    exact hall k hk v (hvk ▸ app_val_of_funcOn hwf hk)
  -- Step 2: b₂ uniform growth/apartness bound over (om2 × om2).
  let om4 := prod hM om2 om2
  have hom4_c : Countable_M om4 := countable_prod hM hom2_c hom2_c
  -- Clean b2Fm with params 0=ω₁, 1=H, 2=T; zp=3, b=4.
  let b2Fm' : L.BoundedFormula Empty 5 :=
    (allIn (varT 0) fun y => impF (orF (eqF (varT 4) (varT y)) (memF (varT 4) (varT y)))
      (allF fun p => allF fun q => impF (eqF (varT 3) (pairT (varT p) (varT q)))
        (allF fun s => allF fun t => impF (andF (app (varT 2) (varT p) (varT s))
          (andF (app (varT 2) (varT q) (varT t)) (memF (varT s) (varT t))))
          (exF fun hs => exF fun ht => exF fun u => exF fun v =>
            andF (app (varT 1) (varT s) (varT hs))
            (andF (app (varT 1) (varT t) (varT ht))
            (andF (app (varT hs) (varT y) (varT u))
            (andF (app (varT ht) (varT y) (varT v))
                  (andF (notF (eqF (varT u) (varT v))) (memF (varT u) (varT v)))))))))) 5
  obtain ⟨b2, hb2, hb2_spec⟩ := uniform_at_1170 hM hω₁ hom4_c b2Fm' ![ω₁, H, T]
    (fun zp b => ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
      ∀ p q : M, zp = pair p q → ∀ s t : M, App T p s → App T q t → Mem s t →
        ∃ hs ht u v : M, App H s hs ∧ App H t ht ∧ App hs y u ∧ App ht y v ∧ u ≠ v ∧ Mem u v)
    (fun zp b => by
      let ps : Fin 3 → M := ![ω₁, H, T]
      have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
      have hps1 : ps ⟨1, by omega⟩ = H := rfl
      have hps2 : ps ⟨2, by omega⟩ = T := rfl
      change b2Fm'.Realize Empty.elim (Fin.snoc (Fin.snoc ps zp) b) ↔ _
      simp only [b2Fm', allIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_allF, realize_impF, realize_memF, realize_orF, realize_eqF,
        realize_pairT, realize_andF, realize_app, BoundedFormula.realize_ex, realize_notF,
        realize_varT_lt (show (0:ℕ) < 6 by omega),
        realize_varT_lt (show (1:ℕ) < 14 by omega),
        realize_varT_lt (show (2:ℕ) < 10 by omega),
        realize_varT_lt (show (3:ℕ) < 8 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (5:ℕ) < 13 by omega),
        realize_varT_lt (show (5:ℕ) < 13 by omega),
        realize_varT_lt (show (5:ℕ) < 14 by omega),
        realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 10 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 10 by omega),
        realize_varT_lt (show (8:ℕ) < 10 by omega),
        realize_varT_lt (show (8:ℕ) < 14 by omega),
        realize_varT_lt (show (9:ℕ) < 10 by omega),
        realize_varT_lt (show (9:ℕ) < 14 by omega),
        realize_varT_lt (show (10:ℕ) < 14 by omega),
        realize_varT_lt (show (11:ℕ) < 14 by omega),
        realize_varT_lt (show (12:ℕ) < 14 by omega),
        realize_varT_lt (show (13:ℕ) < 14 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 14 by omega) (show (1:ℕ) < 13 by omega),
        snoc_lt _ _ (show (1:ℕ) < 13 by omega) (show (1:ℕ) < 12 by omega),
        snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
        snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
        snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 14 by omega) (show (5:ℕ) < 13 by omega),
        snoc_lt _ _ (show (5:ℕ) < 13 by omega) (show (5:ℕ) < 12 by omega),
        snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
        snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
        snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega),
        snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
        snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
        snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (9:ℕ) < 14 by omega) (show (9:ℕ) < 13 by omega),
        snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
        snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
        snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
        snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega),
        snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
        snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
        snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega),
        snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
        snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
        snoc_eq, hps0, hps1, hps2, and_imp])
    (fun _ c1 c2 _ _ hc2 hlt h y hy hcy => h y hy (le_trans_ord hM hω₁.1 hy (Or.inr hlt) hcy))
    (fun zp hzp => by
      obtain ⟨p, q, hp, hq, rfl⟩ := (mem_prod_iff hM om2 om2 zp).mp hzp
      have hsp := val_mem_cod hT hp; have htq := val_mem_cod hT hq
      by_cases hlt : Mem (val T p) (val T q)
      · obtain ⟨b, hb, hba⟩ := hapart (val T p) (val T q) hsp htq hlt
        refine ⟨b, hb, fun y hy hby p' q' he s t hsp' htq' _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
        have hs := (val_eq_of_app hT hp hsp').symm; subst hs
        have ht := (val_eq_of_app hT hq htq').symm; subst ht
        have hhs := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T p))).mp (val_mem_cod hH hsp)).2
        have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T q))).mp (val_mem_cod hH htq)).2
        obtain ⟨hne, hmem⟩ := hba y hy hby
        exact ⟨val H (val T p), val H (val T q), val (val H (val T p)) y, val (val H (val T q)) y,
          app_val_of_funcOn hH hsp, app_val_of_funcOn hH htq,
          app_val_of_funcOn hhs hy, app_val_of_funcOn hht hy, hne, hmem⟩
      · refine ⟨emp, h01, fun _ _ _ p' q' he s t hsp' htq' hst => ?_⟩
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
        exact (hlt ((val_eq_of_app hT hp hsp') ▸ (val_eq_of_app hT hq htq') ▸ hst)).elim)
  have hgrowth : ∀ y : M, Mem y ω₁ → (b2 = y ∨ Mem b2 y) →
      ∀ p q : M, Mem p om2 → Mem q om2 → Mem (val T p) (val T q) →
        val (val H (val T p)) y ≠ val (val H (val T q)) y ∧
        Mem (val (val H (val T p)) y) (val (val H (val T q)) y) := by
    intro y hy hby p q hp hq hlt
    have hzp := (pair_mem_prod_iff hM om2 om2 p q).mpr ⟨hp, hq⟩
    obtain ⟨hs, ht, u, v, hHs, hHt, hu, hv, hne, hmem⟩ :=
      hb2_spec (pair p q) hzp y hy hby p q rfl (val T p) (val T q)
        (app_val_of_funcOn hT hp) (app_val_of_funcOn hT hq) hlt
    have hse := (val_eq_of_app hH (val_mem_cod hT hp) hHs).symm; subst hse
    have hte := (val_eq_of_app hH (val_mem_cod hT hq) hHt).symm; subst hte
    have hhs := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T p))).mp (val_mem_cod hH (val_mem_cod hT hp))).2
    have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T q))).mp (val_mem_cod hH (val_mem_cod hT hq))).2
    have hue := (val_eq_of_app hhs hy hu).symm; subst hue
    have hve := (val_eq_of_app hht hy hv).symm; subst hve
    exact ⟨hne, hmem⟩
  -- Step 3: Build uniform guard bound b₃ over om using compact helper formulas!
  let Test := Test_M hM ω₁
  let Pat := Pat_M hM ω₁
  let isBnPred (n B : M) : Prop :=
    ∀ i bi : M, Mem i om → App B i bi → ∀ w : M, Mem w bi ↔
      ∃ t : M, App T (pair n i) t ∧ ∃ ht : M, App H t ht ∧
        ∃ rw0 : M, App Rf (pair n i) rw0 ∧ ∃ len fn : M, rw0 = pair len fn ∧
          ∃ k : M, Mem k len ∧ ∃ v : M, App fn k v ∧ ∃ c : M, App ht v c ∧ w = pair emp (pair v c)
  let isBnFm : L.BoundedFormula Empty 5 :=
    (allIn omT fun i => allF fun bi => impF (app (varT 4) (varT i) (varT bi))
      (allF fun w => iffF (memF (varT w) (varT bi))
        (exF fun t => andF (app (varT 1) (pairT (varT 3) (varT i)) (varT t))
          (exF fun ht => andF (app (varT 0) (varT t) (varT ht))
            (exF fun rw0 => andF (app (varT 2) (pairT (varT 3) (varT i)) (varT rw0))
              (exF fun len => exF fun fn => andF (eqF (varT rw0) (pairT (varT len) (varT fn)))
                (exIn (varT len) fun k => exF fun v => andF (app (varT fn) (varT k) (varT v))
                  (exF fun c => andF (app (varT ht) (varT v) (varT c))
                    (eqF (varT w) (pairT empT (pairT (varT v) (varT c)))))))))))) 5
  have hBn_real : ∀ n B : M, isBnFm.Realize Empty.elim ![H, T, Rf, n, B] ↔ isBnPred n B := fun n B => by
    let ps : Fin 5 → M := ![H, T, Rf, n, B]
    have hps0 : ps ⟨0, by omega⟩ = H := rfl
    have hps1 : ps ⟨1, by omega⟩ = T := rfl
    have hps2 : ps ⟨2, by omega⟩ = Rf := rfl
    have hps3 : ps ⟨3, by omega⟩ = n := rfl
    have hps4 : ps ⟨4, by omega⟩ = B := rfl
    change isBnFm.Realize Empty.elim ps ↔ _
    simp only [isBnFm, allIn, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, realize_omT, realize_app,
      realize_iffF, BoundedFormula.realize_ex, realize_andF, realize_pairT,
      realize_eqF, realize_empT,
      realize_varT_lt (show (8:ℕ) < 10 by omega),
      realize_varT_lt (show (14:ℕ) < 16 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (14:ℕ) < 16 by omega) (show (14:ℕ) < 15 by omega),
      realize_varT_lt (show (0:ℕ) < 10 by omega), realize_varT_lt (show (1:ℕ) < 9 by omega),
      realize_varT_lt (show (2:ℕ) < 11 by omega), realize_varT_lt (show (3:ℕ) < 9 by omega),
      realize_varT_lt (show (3:ℕ) < 11 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
      realize_varT_lt (show (5:ℕ) < 11 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
      realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 16 by omega), realize_varT_lt (show (7:ℕ) < 17 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
      realize_varT_lt (show (8:ℕ) < 17 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
      realize_varT_lt (show (9:ℕ) < 16 by omega), realize_varT_lt (show (10:ℕ) < 11 by omega),
      realize_varT_lt (show (10:ℕ) < 13 by omega), realize_varT_lt (show (11:ℕ) < 13 by omega),
      realize_varT_lt (show (11:ℕ) < 14 by omega), realize_varT_lt (show (12:ℕ) < 13 by omega),
      realize_varT_lt (show (12:ℕ) < 14 by omega), realize_varT_lt (show (12:ℕ) < 15 by omega),
      realize_varT_lt (show (13:ℕ) < 14 by omega), realize_varT_lt (show (13:ℕ) < 15 by omega),
      realize_varT_lt (show (14:ℕ) < 15 by omega), realize_varT_lt (show (14:ℕ) < 17 by omega),
      realize_varT_lt (show (15:ℕ) < 16 by omega), realize_varT_lt (show (15:ℕ) < 17 by omega),
      realize_varT_lt (show (16:ℕ) < 17 by omega),
      snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
      snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
      snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
      snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
      snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
      snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
      snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 17 by omega) (show (7:ℕ) < 16 by omega),
      snoc_lt _ _ (show (7:ℕ) < 16 by omega) (show (7:ℕ) < 15 by omega),
      snoc_lt _ _ (show (7:ℕ) < 15 by omega) (show (7:ℕ) < 14 by omega),
      snoc_lt _ _ (show (7:ℕ) < 14 by omega) (show (7:ℕ) < 13 by omega),
      snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
      snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
      snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (9:ℕ) < 16 by omega) (show (9:ℕ) < 15 by omega),
      snoc_lt _ _ (show (9:ℕ) < 15 by omega) (show (9:ℕ) < 14 by omega),
      snoc_lt _ _ (show (9:ℕ) < 14 by omega) (show (9:ℕ) < 13 by omega),
      snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
      snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_lt _ _ (show (12:ℕ) < 15 by omega) (show (12:ℕ) < 14 by omega),
      snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega),
      snoc_lt _ _ (show (14:ℕ) < 17 by omega) (show (14:ℕ) < 16 by omega),
      snoc_lt _ _ (show (14:ℕ) < 16 by omega) (show (14:ℕ) < 15 by omega),
      snoc_lt _ _ (show (15:ℕ) < 17 by omega) (show (15:ℕ) < 16 by omega),
      snoc_eq, hps0, hps1, hps2, hps3, hps4, isBnPred]
    constructor
    · intro h i bi hi hbi w
      exact h i hi bi hbi w
    · intro h i hi bi hbi w
      exact h i bi hi hbi w
  let isTnPred (n B p T' : M) : Prop :=
    ∀ i ti : M, Mem i om → App T' i ti → ∀ w : M, Mem w ti ↔
      (∃ bi : M, App B i bi ∧ Mem w bi) ∨
      (∃ k : M, Mem k om ∧ ∃ v : M, Mem v ω₁ ∧ Mem (pair k v) p ∧
        ∃ t ht c : M, App T (pair n i) t ∧ App H t ht ∧ App ht v c ∧ w = pair k (pair v c))
  let isTnFm : L.BoundedFormula Empty 7 :=
    (allIn omT fun i => allF fun ti => impF (app (varT 6) (varT i) (varT ti))
      (allF fun w => iffF (memF (varT w) (varT ti))
        (orF (exF fun bi => andF (app (varT 4) (varT i) (varT bi)) (memF (varT w) (varT bi)))
          (exIn omT fun k => exIn (varT 0) fun v => andF (memF (pairT (varT k) (varT v)) (varT 5))
            (exF fun t => andF (app (varT 2) (pairT (varT 3) (varT i)) (varT t))
              (exF fun ht => andF (app (varT 1) (varT t) (varT ht))
                (exF fun c => andF (app (varT ht) (varT v) (varT c))
                  (eqF (varT w) (pairT (varT k) (pairT (varT v) (varT c))))))))))) 7
  have hTn_real : ∀ n B p T' : M, isTnFm.Realize Empty.elim ![ω₁, H, T, n, B, p, T'] ↔ isTnPred n B p T' := fun n B p T' => by
    let ps : Fin 7 → M := ![ω₁, H, T, n, B, p, T']
    have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
    have hps1 : ps ⟨1, by omega⟩ = H := rfl
    have hps2 : ps ⟨2, by omega⟩ = T := rfl
    have hps3 : ps ⟨3, by omega⟩ = n := rfl
    have hps4 : ps ⟨4, by omega⟩ = B := rfl
    have hps5 : ps ⟨5, by omega⟩ = p := rfl
    have hps6 : ps ⟨6, by omega⟩ = T' := rfl
    change isTnFm.Realize Empty.elim ps ↔ _
    simp only [isTnFm, allIn, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_allF, realize_impF, realize_memF, realize_omT, realize_app,
      realize_iffF, realize_orF, BoundedFormula.realize_ex, realize_andF,
      realize_pairT, realize_eqF,
      realize_varT_lt (show (0:ℕ) < 12 by omega), realize_varT_lt (show (1:ℕ) < 14 by omega),
      realize_varT_lt (show (2:ℕ) < 13 by omega), realize_varT_lt (show (3:ℕ) < 13 by omega),
      realize_varT_lt (show (4:ℕ) < 11 by omega), realize_varT_lt (show (5:ℕ) < 12 by omega),
      realize_varT_lt (show (6:ℕ) < 9 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
      realize_varT_lt (show (7:ℕ) < 11 by omega), realize_varT_lt (show (7:ℕ) < 13 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
      realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
      realize_varT_lt (show (9:ℕ) < 15 by omega), realize_varT_lt (show (10:ℕ) < 11 by omega),
      realize_varT_lt (show (10:ℕ) < 12 by omega), realize_varT_lt (show (10:ℕ) < 15 by omega),
      realize_varT_lt (show (11:ℕ) < 12 by omega), realize_varT_lt (show (11:ℕ) < 15 by omega),
      realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 14 by omega),
      realize_varT_lt (show (13:ℕ) < 14 by omega), realize_varT_lt (show (13:ℕ) < 15 by omega),
      realize_varT_lt (show (14:ℕ) < 15 by omega),
      snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega),
      snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
      snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
      snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (1:ℕ) < 14 by omega) (show (1:ℕ) < 13 by omega),
      snoc_lt _ _ (show (1:ℕ) < 13 by omega) (show (1:ℕ) < 12 by omega),
      snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
      snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
      snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
      snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
      snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
      snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
      snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
      snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
      snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
      snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
      snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
      snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
      snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
      snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
      snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
      snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
      snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
      snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
      snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (9:ℕ) < 15 by omega) (show (9:ℕ) < 14 by omega),
      snoc_lt _ _ (show (9:ℕ) < 14 by omega) (show (9:ℕ) < 13 by omega),
      snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
      snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (10:ℕ) < 15 by omega) (show (10:ℕ) < 14 by omega),
      snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega),
      snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (11:ℕ) < 15 by omega) (show (11:ℕ) < 14 by omega),
      snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega),
      snoc_eq, hps0, hps1, hps2, hps3, hps4, hps5, hps6, isTnPred]
    constructor
    · intro h i ti hi hti w
      exact (iff_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun k => and_congr_right fun _ => exists_congr fun v =>
        and_congr_right fun _ => and_congr_right fun _ =>
          ⟨fun ⟨t, h1, ht, h2, c, h3, h4⟩ => ⟨t, ht, c, h1, h2, h3, h4⟩,
           fun ⟨t, ht, c, h1, h2, h3, h4⟩ => ⟨t, h1, ht, h2, c, h3, h4⟩⟩))).mp (h i hi ti hti w)
    · intro h i hi ti hti w
      exact (iff_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun k => and_congr_right fun _ => exists_congr fun v =>
        and_congr_right fun _ => and_congr_right fun _ =>
          ⟨fun ⟨t, ht, c, h1, h2, h3, h4⟩ => ⟨t, h1, ht, h2, c, h3, h4⟩,
           fun ⟨t, h1, ht, h2, c, h3, h4⟩ => ⟨t, ht, c, h1, h2, h3, h4⟩⟩))).mp (h i ti hi hti w)
  -- Params: 0=ω₁, 1=H, 2=T, 3=Rf, 4=Test, 5=Pat, 6=code, 7=succFun; n=8, b=9.
  let isGuardFm : L.BoundedFormula Empty 10 :=
    (allIn (varT 0) fun y => impF (orF (eqF (varT 9) (varT y)) (memF (varT 9) (varT y)))
      (allIn (varT 4) fun B =>
        impF (embedFm isBnFm (![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩] : Fin 5 → Fin 12))
        (allIn (varT 5) fun p =>
          impF (allF fun k => allF fun v => impF (memF (pairT (varT k) (varT v)) (varT p))
                  (orF (eqF (varT v) (varT y)) (memF (varT v) (varT y))))
          (allIn (varT 4) fun T' =>
            impF (embedFm isTnFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 7 → Fin 14))
            (allF fun c => impF (app (varT 6) (varT T') (varT c))
              (allF fun sn => impF (app (varT 7) (varT 8) (varT sn))
                (allF fun t1 => impF (app (varT 2) (pairT (varT sn) empT) (varT t1))
                  (allF fun ht1 => impF (app (varT 1) (varT t1) (varT ht1))
                    (allF fun u => impF (app (varT ht1) (varT y) (varT u))
                      (memF (varT c) (varT u))))))))))) 10
  let isGuardPred (n b : M) : Prop :=
    ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
      ∀ B : M, Mem B Test → isBnPred n B →
      ∀ p : M, Mem p Pat → (∀ k v : M, Mem (pair k v) p → v = y ∨ Mem v y) →
      ∀ T' : M, Mem T' Test → isTnPred n B p T' →
      ∀ c : M, App code T' c → ∀ sn : M, App (succFun hM) n sn →
      ∀ t1 : M, App T (pair sn emp) t1 → ∀ ht1 : M, App H t1 ht1 →
      ∀ u : M, App ht1 y u → Mem c u
  obtain ⟨b3, hb3, hb3_spec⟩ := uniform_at_1170 hM hω₁ (countable_om hM) isGuardFm
    ![ω₁, H, T, Rf, Test, Pat, code, succFun hM] isGuardPred
    (fun n b => by
      let ps : Fin 8 → M := ![ω₁, H, T, Rf, Test, Pat, code, succFun hM]
      have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
      have hps1 : ps ⟨1, by omega⟩ = H := rfl
      have hps2 : ps ⟨2, by omega⟩ = T := rfl
      have hps3 : ps ⟨3, by omega⟩ = Rf := rfl
      have hps4 : ps ⟨4, by omega⟩ = Test := rfl
      have hps5 : ps ⟨5, by omega⟩ = Pat := rfl
      have hps6 : ps ⟨6, by omega⟩ = code := rfl
      have hps7 : ps ⟨7, by omega⟩ = succFun hM := rfl
      change isGuardFm.Realize Empty.elim (Fin.snoc (Fin.snoc ps n) b) ↔ _
      simp only [isGuardFm, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_allF, realize_impF, realize_memF, realize_orF, realize_eqF,
        realize_pairT, realize_embedFm, realize_app, realize_empT,
        realize_varT_lt (show (0:ℕ) < 11 by omega), realize_varT_lt (show (1:ℕ) < 18 by omega),
        realize_varT_lt (show (2:ℕ) < 17 by omega),
        realize_varT_lt (show (4:ℕ) < 12 by omega), realize_varT_lt (show (4:ℕ) < 14 by omega),
        realize_varT_lt (show (5:ℕ) < 13 by omega), realize_varT_lt (show (6:ℕ) < 15 by omega),
        realize_varT_lt (show (7:ℕ) < 16 by omega), realize_varT_lt (show (8:ℕ) < 16 by omega),
        realize_varT_lt (show (9:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 11 by omega),
        realize_varT_lt (show (10:ℕ) < 15 by omega), realize_varT_lt (show (10:ℕ) < 19 by omega),
        realize_varT_lt (show (11:ℕ) < 12 by omega), realize_varT_lt (show (12:ℕ) < 13 by omega),
        realize_varT_lt (show (12:ℕ) < 15 by omega), realize_varT_lt (show (13:ℕ) < 14 by omega),
        realize_varT_lt (show (13:ℕ) < 15 by omega), realize_varT_lt (show (14:ℕ) < 15 by omega),
        realize_varT_lt (show (14:ℕ) < 19 by omega),
        realize_varT_lt (show (15:ℕ) < 16 by omega), realize_varT_lt (show (15:ℕ) < 17 by omega),
        realize_varT_lt (show (16:ℕ) < 17 by omega), realize_varT_lt (show (16:ℕ) < 18 by omega),
        realize_varT_lt (show (17:ℕ) < 18 by omega), realize_varT_lt (show (17:ℕ) < 19 by omega),
        realize_varT_lt (show (18:ℕ) < 19 by omega),
        snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
        snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
        snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 18 by omega) (show (1:ℕ) < 17 by omega),
        snoc_lt _ _ (show (1:ℕ) < 17 by omega) (show (1:ℕ) < 16 by omega),
        snoc_lt _ _ (show (1:ℕ) < 16 by omega) (show (1:ℕ) < 15 by omega),
        snoc_lt _ _ (show (1:ℕ) < 15 by omega) (show (1:ℕ) < 14 by omega),
        snoc_lt _ _ (show (1:ℕ) < 14 by omega) (show (1:ℕ) < 13 by omega),
        snoc_lt _ _ (show (1:ℕ) < 13 by omega) (show (1:ℕ) < 12 by omega),
        snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
        snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
        snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (2:ℕ) < 17 by omega) (show (2:ℕ) < 16 by omega),
        snoc_lt _ _ (show (2:ℕ) < 16 by omega) (show (2:ℕ) < 15 by omega),
        snoc_lt _ _ (show (2:ℕ) < 15 by omega) (show (2:ℕ) < 14 by omega),
        snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega),
        snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
        snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
        snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
        snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 14 by omega) (show (4:ℕ) < 13 by omega),
        snoc_lt _ _ (show (4:ℕ) < 13 by omega) (show (4:ℕ) < 12 by omega),
        snoc_lt _ _ (show (4:ℕ) < 12 by omega) (show (4:ℕ) < 11 by omega),
        snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
        snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 13 by omega) (show (5:ℕ) < 12 by omega),
        snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
        snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
        snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 15 by omega) (show (6:ℕ) < 14 by omega),
        snoc_lt _ _ (show (6:ℕ) < 14 by omega) (show (6:ℕ) < 13 by omega),
        snoc_lt _ _ (show (6:ℕ) < 13 by omega) (show (6:ℕ) < 12 by omega),
        snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
        snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (7:ℕ) < 16 by omega) (show (7:ℕ) < 15 by omega),
        snoc_lt _ _ (show (7:ℕ) < 15 by omega) (show (7:ℕ) < 14 by omega),
        snoc_lt _ _ (show (7:ℕ) < 14 by omega) (show (7:ℕ) < 13 by omega),
        snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
        snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
        snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (8:ℕ) < 16 by omega) (show (8:ℕ) < 15 by omega),
        snoc_lt _ _ (show (8:ℕ) < 15 by omega) (show (8:ℕ) < 14 by omega),
        snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega),
        snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
        snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
        snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
        snoc_lt _ _ (show (10:ℕ) < 19 by omega) (show (10:ℕ) < 18 by omega),
        snoc_lt _ _ (show (10:ℕ) < 18 by omega) (show (10:ℕ) < 17 by omega),
        snoc_lt _ _ (show (10:ℕ) < 17 by omega) (show (10:ℕ) < 16 by omega),
        snoc_lt _ _ (show (10:ℕ) < 16 by omega) (show (10:ℕ) < 15 by omega),
        snoc_lt _ _ (show (10:ℕ) < 15 by omega) (show (10:ℕ) < 14 by omega),
        snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega),
        snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
        snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
        snoc_lt _ _ (show (12:ℕ) < 15 by omega) (show (12:ℕ) < 14 by omega),
        snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
        snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega),
        snoc_lt _ _ (show (14:ℕ) < 19 by omega) (show (14:ℕ) < 18 by omega),
        snoc_lt _ _ (show (14:ℕ) < 18 by omega) (show (14:ℕ) < 17 by omega),
        snoc_lt _ _ (show (14:ℕ) < 17 by omega) (show (14:ℕ) < 16 by omega),
        snoc_lt _ _ (show (14:ℕ) < 16 by omega) (show (14:ℕ) < 15 by omega),
        snoc_lt _ _ (show (15:ℕ) < 17 by omega) (show (15:ℕ) < 16 by omega),
        snoc_lt _ _ (show (16:ℕ) < 18 by omega) (show (16:ℕ) < 17 by omega),
        snoc_lt _ _ (show (17:ℕ) < 19 by omega) (show (17:ℕ) < 18 by omega),
        snoc_eq, hps0, hps1, hps2, hps3, hps4, hps5, hps6, hps7, isGuardPred]
      refine forall_congr' fun y => imp_congr_right fun _ => imp_congr_right fun _ =>
        forall_congr' fun B => imp_congr_right fun _ => imp_congr ?_
        (forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ =>
          forall_congr' fun T' => imp_congr_right fun _ => imp_congr ?_ Iff.rfl)
      · have harg : (fun j : Fin 5 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps n) b) y) B : Fin 12 → M)
              ((![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩] : Fin 5 → Fin 12) j)) =
            ![H, T, Rf, n, B] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;>
            first | exact hps1 | exact hps2 | exact hps3 | rfl
        exact (Iff.of_eq (congrArg (isBnFm.Realize Empty.elim) harg)).trans (hBn_real n B)
      · have harg : (fun j : Fin 7 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps n) b) y) B) p) T' : Fin 14 → M)
              ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] : Fin 7 → Fin 14) j)) =
            ![ω₁, H, T, n, B, p, T'] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;>
            first | exact hps0 | exact hps1 | exact hps2 | rfl
        exact (Iff.of_eq (congrArg (isTnFm.Realize Empty.elim) harg)).trans (hTn_real n B p T'))
    (fun _ c1 c2 _ _ hc2 hlt h y hy hcy => h y hy (le_trans_ord hM hω₁.1 hy (Or.inr hlt) hcy))
    (fun n hn => by
      have hsn := om_succ_mem hM hn
      have ht1 := val_mem_cod hT ((pair_mem_prod_iff hM om om (succ hM n) emp).mpr ⟨hsn, h0_om⟩)
      let sFm' : L.BoundedFormula Empty 4 := (app (varT 0) (pairT (varT 1) (varT 2)) (varT 3)) 4
      obtain ⟨sM, hsM, hsv⟩ := mk_fun_of_graph hM om (val T (pair (succ hM n) emp)) (embedFm sFm' id)
        ![T, n] (fun i x => App T (pair n i) x)
        (fun i x => by
          let ps : Fin 2 → M := ![T, n]
          have hps0 : ps ⟨0, by omega⟩ = T := rfl
          have hps1 : ps ⟨1, by omega⟩ = n := rfl
          rw [realize_embedFm]
          change sFm'.Realize Empty.elim (Fin.snoc (Fin.snoc ps i) x) ↔ _
          simp only [sFm', realize_app, realize_pairT,
            realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
            realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
            snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
            snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
            snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
            snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
            snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
            snoc_eq, hps0, hps1])
        (fun i hi => by
          have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
          exact ⟨val T (pair n i), app_val_of_funcOn hT hp, fun x hx => (val_eq_of_app hT hp hx).symm⟩)
        (fun i x hi hx => by
          have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
          rw [← val_eq_of_app hT hp hx]
          exact hT_col n (succ hM n) i emp hn hsn hi h0_om ((mem_succ_iff hM n n).mpr (Or.inr rfl)))
      have hsf := ((mem_funSpace_iff hM om _ sM).mp hsM).2
      have hsv' : ∀ i : M, Mem i om → val sM i = val T (pair n i) := fun i hi =>
        (val_eq_of_app hT ((pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩) (hsv i hi)).symm
      obtain ⟨Bn, hBn, hBn_spec⟩ := fixedTest_exists hM hH hT hRf hn
      obtain ⟨b, hb, hgb⟩ := hguard (val T (pair (succ hM n) emp)) sM Bn ht1 hsf hBn
      refine ⟨b, hb, fun y hy hby B hB hBsp p hp hpy T' hT' hT'sp c hc sn hsn' t1 ht1' ht1v ht1H u hu => ?_⟩
      have hBeq : B = Bn := by
        refine fun_ext_graph hM hB hBn fun i hi => ax_ext hM _ _ fun w => ?_
        have hBf := ((mem_funSpace_iff hM om _ B).mp hB).2
        have hwm := val_mem_cod hRf ((pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩)
        have hwi := isWord_of_mem hM hwm
        have hwf := ((mem_funSpace_iff hM _ ω₁ _).mp hwi.2.1).2
        have hti := val_mem_cod hT ((pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩)
        have hhti := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH hti)).2
        rw [hBsp i (val B i) hi (app_val_of_funcOn hBf hi) w, hBn_spec i hi w]
        constructor
        · rintro ⟨t, htp, ht0, hHt, rw0, hRfp, len, fn, hpair, k, hk, v, hv, c0, hc0, rfl⟩
          have hp0 := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
          have := (val_eq_of_app hT hp0 htp).symm; subst this
          have := (val_eq_of_app hH hti hHt).symm; subst this
          have := (val_eq_of_app hRf hp0 hRfp).symm; subst this
          obtain ⟨hleq, hfeq⟩ := (ax_pair_inj hM _ _ _ _).mp (hpair.symm.trans hwi.2.2)
          subst hleq; subst hfeq
          have hveq := (val_eq_of_app hwf hk hv).symm
          have hceq := (val_eq_of_app hhti (hveq ▸ val_mem_cod hwf hk) hc0).symm
          exact ⟨v, ⟨k, hk, hveq.symm⟩, by rw [hceq]⟩
        · rintro ⟨v, ⟨k, hk, hvk⟩, rfl⟩
          have hp0 := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
          exact ⟨val T (pair n i), app_val_of_funcOn hT hp0,
            val H (val T (pair n i)), app_val_of_funcOn hH hti,
            val Rf (pair n i), app_val_of_funcOn hRf hp0,
            wlen hM (A := ω₁) (val Rf (pair n i)), wfn hM (A := ω₁) (val Rf (pair n i)), hwi.2.2,
            k, hk, v, hvk ▸ app_val_of_funcOn hwf hk,
            val (val H (val T (pair n i))) v, app_val_of_funcOn hhti (hvk ▸ val_mem_cod hwf hk), rfl⟩
      subst hBeq
      have hT'f := ((mem_funSpace_iff hM om _ T').mp hT').2
      have hBnf := ((mem_funSpace_iff hM om _ B).mp hBn).2
      have hsneq : sn = succ hM n :=
        (val_eq_of_app ((mem_funSpace_iff hM om om (succFun hM)).mp (succFun_mem hM)).2 hn hsn').symm.trans (succFun_val hM hn)
      subst hsneq
      have ht1eq : t1 = val T (pair (succ hM n) emp) :=
        (val_eq_of_app hT ((pair_mem_prod_iff hM om om (succ hM n) emp).mpr ⟨hsn, h0_om⟩) ht1').symm
      subst ht1eq
      have hht1eq : ht1v = val H (val T (pair (succ hM n) emp)) := (val_eq_of_app hH ht1 ht1H).symm
      subst hht1eq
      have hht1f := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair (succ hM n) emp)))).mp (val_mem_cod hH ht1)).2
      have hueq : u = val (val H (val T (pair (succ hM n) emp))) y := (val_eq_of_app hht1f hy hu).symm
      subst hueq
      have hceq : c = val code T' := (val_eq_of_app hcode.1 hT' hc).symm
      subst hceq
      refine hgb y hy hby p hp hpy T' hT' fun i hi w => ?_
      rw [hT'sp i (val T' i) hi (app_val_of_funcOn hT'f hi) w]
      refine or_congr
        ⟨fun ⟨bi, hbi, hw⟩ => (val_eq_of_app hBnf hi hbi) ▸ hw,
         fun hw => ⟨val B i, app_val_of_funcOn hBnf hi, hw⟩⟩
        (exists_congr fun k => ?_)
      have hp0 := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
      have hti := val_mem_cod hT hp0
      have hhti := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH hti)).2
      constructor
      · rintro ⟨hk, v, hv, hpv, t, ht, c0, ht0, hHt, hc0, rfl⟩
        have := (val_eq_of_app hT hp0 ht0).symm; subst this
        have := (val_eq_of_app hH hti hHt).symm; subst this
        have := (val_eq_of_app hhti hv hc0).symm; subst this
        exact ⟨v, hk, hv, hpv, by rw [hsv' i hi]⟩
      · rintro ⟨v, hk, hv, hpv, he⟩
        exact ⟨hk, v, hv, hpv, val T (pair n i), val H (val T (pair n i)),
          val (val H (val T (pair n i))) v, app_val_of_funcOn hT hp0,
          app_val_of_funcOn hH hti, app_val_of_funcOn hhti hv, by rwa [hsv' i hi] at he⟩)
  -- Step 4: Take b = max(b1, b2, b3) and pick ξ ≥ b via large_1170!
  obtain ⟨b, hb, h1b, h2b, h3b⟩ := ord_max_three hM hω₁.1 hb1 hb2 hb3
  obtain ⟨ξ, hξ, hbξ, Bset, hBset, hBns⟩ :=
    large_1170 hM hω₁ hω₂ hKi hW hW_step ht0 (fun a ha => hSsub a (hAS a ha)) hAns
      (fun a ha => hSlt a (hAS a ha)) hb
  -- Bound r strictly above all val (val H (val T p)) v for p ∈ om2, v ≤ ξ.
  have hI_c : Countable_M (prod hM om2 (succ hM ξ)) := countable_prod hM hom2_c (countable_Iic_ω₁ hM hω₁ hξ)
  let rFm : L.BoundedFormula Empty 4 :=
    (exF fun p => exF fun v => andF (eqF (varT 2) (pairT (varT p) (varT v)))
      (exF fun t => andF (app (varT 1) (varT p) (varT t))
        (exF fun ht => andF (app (varT 0) (varT t) (varT ht))
          (app (varT ht) (varT v) (varT 3))))) 4
  obtain ⟨rf, hrf, hrfv⟩ := mk_fun_of_graph hM (prod hM om2 (succ hM ξ)) ω₁ (embedFm rFm id)
    ![H, T] (fun pv u => ∃ p v : M, pv = pair p v ∧
      ∃ t ht : M, App T p t ∧ App H t ht ∧ App ht v u)
    (fun pv u => by
      let ps : Fin 2 → M := ![H, T]
      have hps0 : ps ⟨0, by omega⟩ = H := rfl
      have hps1 : ps ⟨1, by omega⟩ = T := rfl
      rw [realize_embedFm]
      change rFm.Realize Empty.elim (Fin.snoc (Fin.snoc ps pv) u) ↔ _
      simp only [rFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_andF, realize_eqF, realize_pairT, realize_app,
        realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
        realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 8 by omega),
        realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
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
        snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
        snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_eq, hps0, hps1]
      exact exists_congr fun p => exists_congr fun v => and_congr_right fun _ =>
        exists_congr fun t =>
          ⟨fun ⟨h1, ht, h2, h3⟩ => ⟨ht, h1, h2, h3⟩,
           fun ⟨ht, h1, h2, h3⟩ => ⟨h1, ht, h2, h3⟩⟩)
    (fun pv hpv => by
      obtain ⟨p, v, hp, hv, rfl⟩ := (mem_prod_iff hM om2 (succ hM ξ) pv).mp hpv
      have hvω : Mem v ω₁ := ((mem_succ_iff hM ξ v).mp hv).elim (ord_trans hω₁.1 hξ v) (· ▸ hξ)
      have ht := val_mem_cod hT hp
      have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T p))).mp (val_mem_cod hH ht)).2
      refine ⟨val (val H (val T p)) v, ⟨p, v, rfl, val T p, val H (val T p),
        app_val_of_funcOn hT hp, app_val_of_funcOn hH ht, app_val_of_funcOn hht hvω⟩, ?_⟩
      rintro u ⟨p', v', he, t, ht0, hTp, hHt, hu⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      have := (val_eq_of_app hT hp hTp).symm; subst this
      have := (val_eq_of_app hH ht hHt).symm; subst this
      exact (val_eq_of_app hht hvω hu).symm)
    (fun pv u hpv ⟨p, v, he, t, ht0, hTp, hHt, hu⟩ => by
      obtain ⟨p', v', hp, hv, he'⟩ := (mem_prod_iff hM om2 (succ hM ξ) pv).mp hpv
      obtain ⟨hpe, hve⟩ := (ax_pair_inj hM _ _ _ _).mp (he'.symm.trans he)
      rw [hpe] at hp; rw [hve] at hv
      have hvω : Mem v ω₁ := ((mem_succ_iff hM ξ v).mp hv).elim (ord_trans hω₁.1 hξ v) (· ▸ hξ)
      have ht := val_mem_cod hT hp
      have := (val_eq_of_app hT hp hTp).symm; subst this
      have := (val_eq_of_app hH ht hHt).symm; subst this
      have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T p))).mp (val_mem_cod hH ht)).2
      exact (val_eq_of_app hht hvω hu) ▸ val_mem_cod hht hvω)
  obtain ⟨r, hr_ω₁, hrbd⟩ := upper_bound_ω₁ hM hω₁ hI_c ((mem_funSpace_iff hM _ ω₁ rf).mp hrf).2
  have hsmall_bd : ∀ p v : M, Mem p om2 → Mem v ω₁ → (v = ξ ∨ Mem v ξ) →
      Mem (val (val H (val T p)) v) r := fun p v hp hv hvξ => by
    have hpv := (pair_mem_prod_iff hM om2 (succ hM ξ) p v).mpr ⟨hp, (mem_succ_iff hM ξ v).mpr (hvξ.elim Or.inr Or.inl)⟩
    obtain ⟨p', v', he, t, ht0, hTp, hHt, hu⟩ := hrfv (pair p v) hpv
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
    have := (val_eq_of_app hT hp hTp).symm; subst this
    have := (val_eq_of_app hH (val_mem_cod hT hp) hHt).symm; subst this
    have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T p))).mp (val_mem_cod hH (val_mem_cod hT hp))).2
    exact (val_eq_of_app hht hv hu) ▸ hrbd (pair p v) hpv
  -- Step 5: Pick a ∈ Bset outside the countable set of low words at t0!
  obtain ⟨Lset_low, hLlow, hLlow_c⟩ := low_1170 hM hω₁ hω₂ hKi hW hW_step t0 r ht0 hr_ω₁
  have hex_a : ∃ a : M, Mem a Bset ∧ ¬ Mem a Lset_low := by
    by_contra h; push Not at h
    exact hBns (countable_of_sub hM h hLlow_c)
  obtain ⟨a, haB, haNL⟩ := hex_a
  obtain ⟨haA, hξw⟩ := (hBset a).mp haB
  have hPa_m : Mem (P a) (wordsSet hM ω₁) := hP_mem a haA
  have hPAF : IsFinset hM ω₁ (toFinset_word hM (A := ω₁) (P a)) := toFinset_isFinset hM hPa_m
  let PA := toFinset_word hM (A := ω₁) (P a)
  have hheq : ∀ p : M, Mem p om2 →
      toFinset_word hM (A := ω₁) (val (val W (val T p)) a) =
        binUnion hM PA (toFinset_word hM (A := ω₁) (val Rf p)) := fun p hp => by
    rw [hjoin a haA p hp, toFinset_append hM hPa_m (hR_mem p hp), hRfv p hp]
  have hsuf_ξ : ∀ p v : M, Mem p om2 → Mem v (toFinset_word hM (A := ω₁) (val Rf p)) → Mem v ξ :=
    fun p v hp hv => by
      have h1ξ := le_trans_ord hM hω₁.1 hξ h1b hbξ
      have hvb1 := hsuf_lt p v hp ((mem_toFinset_iff hM (val_mem_cod hRf hp)).mp hv)
      exact h1ξ.elim (· ▸ hvb1) (fun h => ord_trans (ord_mem_isOrd hM hω₁.1 hξ) h v hvb1)
  have hξ_PA : Mem ξ PA := by
    have hmem := (mem_toFinset_iff hM (val_mem_cod ((mem_funSpace_iff hM ω₂ _ (val W t0)).mp (val_mem_cod hW ht0)).2 (hSsub a (hAS a haA)))).mpr hξw
    rw [hheq (pair emp emp) h00, mem_binUnion_iff] at hmem
    exact hmem.resolve_right fun h => not_mem_self hM ξ (hsuf_ξ (pair emp emp) ξ h00 h)
  have hPAne : PA ≠ emp := fun he => ax_emptyset hM ξ (he ▸ hξ_PA)
  obtain ⟨m, hmPA, hmmax⟩ := finset_nonempty_max hM hω₁.1 hPAF hPAne
  have hm_ω₁ : Mem m ω₁ := hPAF.1 m hmPA
  have hr_lt_m : Mem r m := by
    have hnh : ¬ ∀ v : M, wmem hM (A := ω₁) v (val (val W t0) a) → v = r ∨ Mem v r :=
      fun hall => haNL ((hLlow a).mpr ⟨hSlt a (hAS a haA), hall⟩)
    push Not at hnh
    obtain ⟨v, hvw, hnr⟩ := hnh
    have hv_in := (mem_toFinset_iff hM (val_mem_cod ((mem_funSpace_iff hM ω₂ _ (val W t0)).mp (val_mem_cod hW ht0)).2 (hSsub a (hAS a haA)))).mpr hvw
    rw [hheq (pair emp emp) h00, mem_binUnion_iff] at hv_in
    have hv_ω₁ : Mem v ω₁ := hv_in.elim (hPAF.1 v) ((toFinset_isFinset hM (val_mem_cod hRf h00)).1 v)
    have hrv : Mem r v := ord_le_of_not_le hM hω₁.1 hv_ω₁ hr_ω₁ (fun h => h.elim hnr.1 hnr.2)
    have hvm : v = m ∨ Mem v m := hv_in.elim (hmmax v)
      (fun h => le_trans_ord hM hω₁.1 hm_ω₁ (Or.inr (hsuf_ξ (pair emp emp) v h00 h)) (hmmax ξ hξ_PA))
    exact hvm.elim (· ▸ hrv) (ord_trans (ord_mem_isOrd hM hω₁.1 hm_ω₁) · r hrv)
  have hsmall_m : ∀ p v : M, Mem p om2 → Mem v ω₁ → (v = ξ ∨ Mem v ξ) →
      val (val H (val T p)) v = m ∨ Mem (val (val H (val T p)) v) m :=
    fun p v hp hv hvξ => Or.inr (ord_trans (ord_mem_isOrd hM hω₁.1 hm_ω₁) hr_lt_m _ (hsmall_bd p v hp hv hvξ))
  -- Step 6: Stabilize active set on rows of T!
  have h2ξ : b2 = ξ ∨ Mem b2 ξ := le_trans_ord hM hω₁.1 hξ h2b hbξ
  have h3ξ : b3 = ξ ∨ Mem b3 ξ := le_trans_ord hM hω₁.1 hξ h3b hbξ
  have hgrow_ξ : ∀ y : M, Mem y ω₁ → (ξ = y ∨ Mem ξ y) →
      ∀ p q : M, Mem p om2 → Mem q om2 → Mem (val T p) (val T q) →
        val (val H (val T p)) y ≠ val (val H (val T q)) y ∧
        Mem (val (val H (val T p)) y) (val (val H (val T q)) y) :=
    fun y hy hξy => hgrowth y hy (le_trans_ord hM hω₁.1 hy h2ξ hξy)
  obtain ⟨n, hn_om, hstab⟩ := stable_active hM hω₁.1 hH hT hPAF fun i j p q hi hj hp hq hij v hvP hact => by
    have hvω := hPAF.1 v hvP
    have hpi := (pair_mem_prod_iff hM om om i p).mpr ⟨hi, hp⟩
    have hqj := (pair_mem_prod_iff hM om om j q).mpr ⟨hj, hq⟩
    rcases ord_trichotomy_all hM (ord_mem_isOrd hM hω₁.1 hvω) (ord_mem_isOrd hM hω₁.1 hξ) with h | h | h
    · exact hsmall_m (pair i p) v hpi hvω (Or.inl h)
    · exact hsmall_m (pair i p) v hpi hvω (Or.inr h)
    · have hlt := (hgrow_ξ v hvω (Or.inr h) (pair i p) (pair j q) hpi hqj (hT_col i j p q hi hj hp hq hij)).2
      exact Or.inr (hact.elim (· ▸ hlt) (ord_trans (ord_mem_isOrd hM hω₁.1 hm_ω₁) · _ hlt))
  -- Step 7: Apply hsplit to A_stab = active(T(n+1, 0), PA) and conclude!
  have hsn_om := om_succ_mem hM hn_om
  have hp_sn0 := (pair_mem_prod_iff hM om om (succ hM n) emp).mpr ⟨hsn_om, h0_om⟩
  have hht_sn0 := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair (succ hM n) emp)))).mp (val_mem_cod hH (val_mem_cod hT hp_sn0))).2
  obtain ⟨Ast, hAstF, hAst⟩ := active_exists hM (m := m) hht_sn0 hPAF
  have hξ_Ast : Mem ξ Ast := (hAst ξ).mpr ⟨hξ_PA, hsmall_m (pair (succ hM n) emp) ξ hp_sn0 hξ (Or.inl rfl)⟩
  have hAst_ne : Ast ≠ emp := fun he => ax_emptyset hM ξ (he ▸ hξ_Ast)
  obtain ⟨y, hy_Ast, hymax⟩ := finset_nonempty_max hM hω₁.1 hAstF hAst_ne
  have hy_ω₁ := hAstF.1 y hy_Ast
  have hξy : ξ = y ∨ Mem ξ y := hymax ξ hξ_Ast
  have hlit : val (val H (val T (pair (succ hM n) emp))) y = m ∨
      Mem (val (val H (val T (pair (succ hM n) emp))) y) m := ((hAst y).mp hy_Ast).2
  -- Build Bn and Tn(i) = Bn(i) ∪ labels(T(n, i), Ast)
  obtain ⟨Bn, hBn, hBn_spec⟩ := fixedTest_exists hM hH hT hRf hn_om
  obtain ⟨pAst, hpAst, hpAst_m⟩ := pad_exists hM hAstF
  -- Params: 0=H, 1=T, 2=Bn, 3=Ast, 4=n; i=5, ti=6.
  let TnFm' : L.BoundedFormula Empty 7 :=
    (allF fun w => iffF (memF (varT w) (varT 6))
      (orF (exF fun bi => andF (app (varT 2) (varT 5) (varT bi)) (memF (varT w) (varT bi)))
        (exIn (varT 3) fun v =>
          exF fun t => andF (app (varT 1) (pairT (varT 4) (varT 5)) (varT t))
            (exF fun ht => andF (app (varT 0) (varT t) (varT ht))
              (exF fun c => andF (app (varT ht) (varT v) (varT c))
                (eqF (varT w) (pairT empT (pairT (varT v) (varT c))))))))) 7
  let QTn (i ti : M) : Prop :=
    ∀ w : M, Mem w ti ↔
      (∃ bi : M, App Bn i bi ∧ Mem w bi) ∨
      (∃ v : M, Mem v Ast ∧ ∃ t : M, App T (pair n i) t ∧ ∃ ht : M, App H t ht ∧
        ∃ c : M, App ht v c ∧ w = pair emp (pair v c))
  have hQTn_iff : ∀ i ti : M, Mem i om →
      (QTn i ti ↔ ∀ w : M, Mem w ti ↔
        Mem w (val Bn i) ∨ ∃ v : M, Mem v Ast ∧
          w = pair emp (pair v (val (val H (val T (pair n i))) v))) := fun i ti hi => by
    have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn_om, hi⟩
    have ht := val_mem_cod hT hp
    have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH ht)).2
    have hBnf := ((mem_funSpace_iff hM om _ Bn).mp hBn).2
    refine forall_congr' fun w => iff_congr Iff.rfl (or_congr
      ⟨fun ⟨bi, hbi, hw⟩ => (val_eq_of_app hBnf hi hbi) ▸ hw,
       fun hw => ⟨val Bn i, app_val_of_funcOn hBnf hi, hw⟩⟩
      (exists_congr fun v => ⟨fun ⟨hv, t, htp, ht0, hHt, c, hc, he⟩ => by
        have := (val_eq_of_app hT hp htp).symm; subst this
        have := (val_eq_of_app hH ht hHt).symm; subst this
        have := (val_eq_of_app hht (hAstF.1 v hv) hc).symm; subst this
        exact ⟨hv, he⟩,
       fun ⟨hv, he⟩ => ⟨hv, val T (pair n i), app_val_of_funcOn hT hp,
        val H (val T (pair n i)), app_val_of_funcOn hH ht,
        val (val H (val T (pair n i))) v, app_val_of_funcOn hht (hAstF.1 v hv), he⟩⟩))
  let finTag := finsetSet hM (Tag_M hM ω₁)
  obtain ⟨Tn_raw, hTn_raw, hTn_v⟩ := choose_witness_fun hM om finTag TnFm' ![H, T, Bn, Ast, n] QTn
    (fun i ti => by
      let ps : Fin 5 → M := ![H, T, Bn, Ast, n]
      have hps0 : ps ⟨0, by omega⟩ = H := rfl
      have hps1 : ps ⟨1, by omega⟩ = T := rfl
      have hps2 : ps ⟨2, by omega⟩ = Bn := rfl
      have hps3 : ps ⟨3, by omega⟩ = Ast := rfl
      have hps4 : ps ⟨4, by omega⟩ = n := rfl
      change TnFm'.Realize Empty.elim (Fin.snoc (Fin.snoc ps i) ti) ↔ _
      simp only [TnFm', exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_allF, realize_iffF, realize_memF, realize_orF,
        BoundedFormula.realize_ex, realize_andF, realize_app, realize_pairT,
        realize_eqF, realize_empT,
        realize_varT_lt (show (0:ℕ) < 11 by omega), realize_varT_lt (show (1:ℕ) < 10 by omega),
        realize_varT_lt (show (2:ℕ) < 9 by omega), realize_varT_lt (show (3:ℕ) < 9 by omega),
        realize_varT_lt (show (4:ℕ) < 10 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
        realize_varT_lt (show (5:ℕ) < 10 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 12 by omega),
        realize_varT_lt (show (7:ℕ) < 13 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 12 by omega), realize_varT_lt (show (8:ℕ) < 13 by omega),
        realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
        realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
        realize_varT_lt (show (11:ℕ) < 12 by omega), realize_varT_lt (show (11:ℕ) < 13 by omega),
        realize_varT_lt (show (12:ℕ) < 13 by omega),
        snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
        snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
        snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
        snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
        snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
        snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
        snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
        snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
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
        snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
        snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
        snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
        snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
        snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
        snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
        snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
        snoc_eq, hps0, hps1, hps2, hps3, hps4, QTn])
    (fun i hi => by
      have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn_om, hi⟩
      have ht := val_mem_cod hT hp
      have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH ht)).2
      have hBniF := (mem_finsetSet_iff hM _ (val Bn i)).mp (val_mem_cod ((mem_funSpace_iff hM om _ Bn).mp hBn).2 hi)
      obtain ⟨LA, hLAF, hLA⟩ := labels_exists hM hht hAstF
      refine ⟨binUnion hM (val Bn i) LA, (mem_finsetSet_iff hM _ _).mpr (finset_binUnion hM hBniF hLAF),
        (hQTn_iff i _ hi).mpr fun w => by rw [mem_binUnion_iff, hLA]⟩)
  obtain ⟨hTnM, _, hTnval⟩ := restrict_to_funSpace hM hTn_raw
  let Tn := binInter hM Tn_raw (prod hM om finTag)
  have hTn_sp : ∀ i : M, Mem i om → ∀ w : M, Mem w (val Tn i) ↔
      Mem w (val Bn i) ∨ ∃ v : M, Mem v Ast ∧
        w = pair emp (pair v (val (val H (val T (pair n i))) v)) :=
    fun i hi => by rw [hTnval i hi]; exact (hQTn_iff i _ hi).mp (hTn_v i hi)
  -- Verify hTn_sp matches guard predicate!
  have hcode_lt : Mem (val code Tn) (val (val H (val T (pair (succ hM n) emp))) y) := by
    have hBnf := ((mem_funSpace_iff hM om _ Bn).mp hBn).2
    have hTnf := ((mem_funSpace_iff hM om _ Tn).mp hTnM).2
    refine hb3_spec n hn_om y hy_ω₁ (le_trans_ord hM hω₁.1 hy_ω₁ h3ξ hξy) Bn hBn ?_
      pAst hpAst ?_ Tn hTnM ?_ (val code Tn) (app_val_of_funcOn hcode.1 hTnM)
      (succ hM n) (by rw [← succFun_val hM hn_om]; exact app_val_of_funcOn ((mem_funSpace_iff hM om om (succFun hM)).mp (succFun_mem hM)).2 hn_om)
      (val T (pair (succ hM n) emp)) (app_val_of_funcOn hT hp_sn0)
      (val H (val T (pair (succ hM n) emp))) (app_val_of_funcOn hH (val_mem_cod hT hp_sn0))
      (val (val H (val T (pair (succ hM n) emp))) y) (app_val_of_funcOn hht_sn0 hy_ω₁)
    · intro i bi hi hbi w
      have := (val_eq_of_app hBnf hi hbi).symm; subst this
      have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn_om, hi⟩
      have hti := val_mem_cod hT hp
      have hhti := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH hti)).2
      have hwm := val_mem_cod hRf hp
      have hwi := isWord_of_mem hM hwm
      have hwf := ((mem_funSpace_iff hM _ ω₁ _).mp hwi.2.1).2
      rw [hBn_spec i hi w]
      constructor
      · rintro ⟨v, ⟨k, hk, hvk⟩, rfl⟩
        exact ⟨val T (pair n i), app_val_of_funcOn hT hp,
          val H (val T (pair n i)), app_val_of_funcOn hH hti,
          val Rf (pair n i), app_val_of_funcOn hRf hp,
          wlen hM (A := ω₁) (val Rf (pair n i)), wfn hM (A := ω₁) (val Rf (pair n i)), hwi.2.2,
          k, hk, v, hvk ▸ app_val_of_funcOn hwf hk,
          val (val H (val T (pair n i))) v, app_val_of_funcOn hhti (hvk ▸ val_mem_cod hwf hk), rfl⟩
      · rintro ⟨t, htp, ht0, hHt, rw0, hRfp, len, fn, hpair, k, hk, v, hv, c0, hc0, rfl⟩
        have := (val_eq_of_app hT hp htp).symm; subst this
        have := (val_eq_of_app hH hti hHt).symm; subst this
        have := (val_eq_of_app hRf hp hRfp).symm; subst this
        obtain ⟨hleq, hfeq⟩ := (ax_pair_inj hM _ _ _ _).mp (hpair.symm.trans hwi.2.2)
        subst hleq; subst hfeq
        have hveq := (val_eq_of_app hwf hk hv).symm
        have hceq := (val_eq_of_app hhti (hveq ▸ val_mem_cod hwf hk) hc0).symm
        exact ⟨v, ⟨k, hk, hveq.symm⟩, by rw [hceq]⟩
    · intro k v hkv
      obtain ⟨v', hv', he⟩ := (hpAst_m (pair k v)).mp hkv
      obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
      exact hymax v hv'
    · intro i ti hi hti w
      have := (val_eq_of_app hTnf hi hti).symm; subst this
      have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn_om, hi⟩
      have hti' := val_mem_cod hT hp
      have hhti := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH hti')).2
      rw [hTn_sp i hi w]
      refine or_congr
        ⟨fun hw => ⟨val Bn i, app_val_of_funcOn hBnf hi, hw⟩,
         fun ⟨bi, hbi, hw⟩ => (val_eq_of_app hBnf hi hbi) ▸ hw⟩
        ⟨fun ⟨v, hv, he⟩ => ⟨emp, h0_om, v, hAstF.1 v hv, (hpAst_m _).mpr ⟨v, hv, rfl⟩,
            val T (pair n i), val H (val T (pair n i)), val (val H (val T (pair n i))) v,
            app_val_of_funcOn hT hp, app_val_of_funcOn hH hti', app_val_of_funcOn hhti (hAstF.1 v hv), he⟩,
         fun ⟨k, _, v, hv, hkv, t, ht0, c0, htp, hHt, hc0, he⟩ => by
            obtain ⟨v', hv', hek⟩ := (hpAst_m _).mp hkv
            obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp hek
            have := (val_eq_of_app hT hp htp).symm; subst this
            have := (val_eq_of_app hH hti' hHt).symm; subst this
            have := (val_eq_of_app hhti (hAstF.1 v hv') hc0).symm; subst this
            exact ⟨v, hv', he⟩⟩
  have hcode_le : val code Tn = m ∨ Mem (val code Tn) m :=
    hlit.elim (fun he => Or.inr (he ▸ hcode_lt)) (fun hlt => Or.inr (ord_trans (ord_mem_isOrd hM hω₁.1 hm_ω₁) hlt _ hcode_lt))
  -- Verify Tn is injective on om using marker ξ!
  have hTn_inj : InjOn_M Tn om finTag := by
    have hTnf := ((mem_funSpace_iff hM om _ Tn).mp hTnM).2
    refine ⟨hTnf, fun i hi j hj x _ hix hjx => ?_⟩
    have hveq : val Tn i = val Tn j := (val_eq_of_app hTnf hi hix).trans (val_eq_of_app hTnf hj hjx).symm
    have hsep : ∀ p q : M, Mem p om → Mem q om → Mem p q → val Tn p ≠ val Tn q := fun p q hp hq hpq he => by
      have hw : Mem (pair emp (pair ξ (val (val H (val T (pair n p))) ξ))) (val Tn p) :=
        (hTn_sp p hp _).mpr (Or.inr ⟨ξ, hξ_Ast, rfl⟩)
      rw [he, hTn_sp q hq _] at hw
      have hf_eq : val (val H (val T (pair n p))) ξ = val (val H (val T (pair n q))) ξ := by
        rcases hw with hb_in | ⟨v, _, hpair⟩
        · obtain ⟨v, _, hpair⟩ := (hBn_spec q hq _).mp hb_in
          obtain ⟨_, h2⟩ := (ax_pair_inj hM _ _ _ _).mp hpair
          obtain ⟨rfl, hf⟩ := (ax_pair_inj hM _ _ _ _).mp h2
          exact hf
        · obtain ⟨_, h2⟩ := (ax_pair_inj hM _ _ _ _).mp hpair
          obtain ⟨rfl, hf⟩ := (ax_pair_inj hM _ _ _ _).mp h2
          exact hf
      exact (hgrow_ξ ξ hξ (Or.inl rfl) (pair n p) (pair n q)
        ((pair_mem_prod_iff hM om om n p).mpr ⟨hn_om, hp⟩)
        ((pair_mem_prod_iff hM om om n q).mpr ⟨hn_om, hq⟩)
        (hT_row n p q hn_om hp hq hpq)).1 hf_eq
    rcases ord_trichotomy_all hM (ord_mem_isOrd hM (om_isOrd hM) hi) (ord_mem_isOrd hM (om_isOrd hM) hj) with h | h | h
    · exact h
    · exact (hsep i j hi hj h hveq).elim
    · exact (hsep j i hj hi h hveq.symm).elim
  obtain ⟨i, j, hi, hj, hne⟩ := hsplit m Tn hm_ω₁ hTnM hTn_inj hcode_le
  -- Match paintOn at (n, i) and (n, j) with parity_M (val G m) (val Tn i/j)!
  have hpaint_eq : ∀ q : M, Mem q om →
      paintOn hM ω₁ H G (toFinset_word hM (A := ω₁) (val (val W (val T (pair n q))) a)) (val T (pair n q)) =
        parity_M hM (A := Tag_M hM ω₁) (val G m) (val Tn q) := fun q hq => by
    have hp := (pair_mem_prod_iff hM om om n q).mpr ⟨hn_om, hq⟩
    have hAW := hheq (pair n q) hp
    have hAWF : IsFinset hM ω₁ (binUnion hM PA (toFinset_word hM (A := ω₁) (val Rf (pair n q)))) :=
      finset_binUnion hM hPAF (toFinset_isFinset hM (val_mem_cod hRf hp))
    have hm_u : Mem m (binUnion hM PA (toFinset_word hM (A := ω₁) (val Rf (pair n q)))) :=
      (mem_binUnion_iff hM _ _ m).mpr (Or.inl hmPA)
    have hmax_u : ∀ v : M, Mem v (binUnion hM PA (toFinset_word hM (A := ω₁) (val Rf (pair n q)))) →
        v = m ∨ Mem v m := fun v hv => by
      rcases (mem_binUnion_iff hM _ _ v).mp hv with h1 | h2
      · exact hmmax v h1
      · exact le_trans_ord hM hω₁.1 hm_ω₁ (Or.inr (hsuf_ξ (pair n q) v hp h2)) (hmmax ξ hξ_PA)
    have hTnqF := (mem_finsetSet_iff hM _ (val Tn q)).mp (val_mem_cod ((mem_funSpace_iff hM om _ Tn).mp hTnM).2 hq)
    rw [hAW]
    refine paintOn_eq hM hω₁.1 hAWF.1 hm_u hmax_u hTnqF fun w => ?_
    rw [hTn_sp q hq w, hBn_spec q hq w]
    constructor
    · rintro (⟨v, hvR, rfl⟩ | ⟨v, hvA, rfl⟩)
      · have hv_in := (mem_toFinset_iff hM (val_mem_cod hRf hp)).mpr hvR
        have hv_ω₁ := (toFinset_isFinset hM (val_mem_cod hRf hp)).1 v hv_in
        have hv_le := hsmall_m (pair n q) v hp hv_ω₁ (Or.inr (hsuf_ξ (pair n q) v hp hv_in))
        exact ⟨v, (mem_binUnion_iff hM _ _ v).mpr (Or.inr hv_in), hv_le, rfl⟩
      · obtain ⟨hvP, hact_sn⟩ := (hAst v).mp hvA
        have hact_nq := (hstab q hq v hvP).mpr hact_sn
        exact ⟨v, (mem_binUnion_iff hM _ _ v).mpr (Or.inl hvP), hact_nq, rfl⟩
    · rintro ⟨v, hvU, hact_nq, rfl⟩
      rcases (mem_binUnion_iff hM _ _ v).mp hvU with hvP | hvR
      · exact Or.inr ⟨v, (hAst v).mpr ⟨hvP, (hstab q hq v hvP).mp hact_nq⟩, rfl⟩
      · exact Or.inl ⟨v, (mem_toFinset_iff hM (val_mem_cod hRf hp)).mp hvR, rfl⟩
  refine ⟨a, hAS a haA, n, i, j, hn_om, hi, hj, ?_⟩
  rw [hpaint_eq i hi, hpaint_eq j hj]
  exact hne


end Colour1170B

end Erdos1170V2
