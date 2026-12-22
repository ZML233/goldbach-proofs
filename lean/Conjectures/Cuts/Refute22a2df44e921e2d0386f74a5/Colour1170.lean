import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Words1170B
import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Words1170C
import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Scheme1170C

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Two-colouring with no separated rectangle and CH_negative1170.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Colour1170
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Basic ordinal and word helpers -/

lemma emp_ne_one (hM : M ⊨ ZFC) : (emp : M) ≠ one_M := fun h =>
  ax_emptyset hM emp (h.symm ▸ (mem_one_iff hM emp).mpr rfl)

lemma ord_max_two (hM : M ⊨ ZFC) {α a b : M} (hα : IsOrd α) (ha : Mem a α) (hb : Mem b α) :
    ∃ c : M, Mem c α ∧ (a = c ∨ Mem a c) ∧ (b = c ∨ Mem b c) := by
  rcases ord_trichotomy_all hM (ord_mem_isOrd hM hα ha) (ord_mem_isOrd hM hα hb) with h | h | h
  · exact ⟨b, hb, Or.inl h, Or.inl rfl⟩
  · exact ⟨b, hb, Or.inr h, Or.inl rfl⟩
  · exact ⟨a, ha, Or.inl rfl, Or.inr h⟩

lemma ord_max_three (hM : M ⊨ ZFC) {α a b c : M} (hα : IsOrd α)
    (ha : Mem a α) (hb : Mem b α) (hc : Mem c α) :
    ∃ d : M, Mem d α ∧ (a = d ∨ Mem a d) ∧ (b = d ∨ Mem b d) ∧ (c = d ∨ Mem c d) := by
  obtain ⟨e, he, hae, hbe⟩ := ord_max_two hM hα ha hb
  obtain ⟨d, hd, hed, hcd⟩ := ord_max_two hM hα he hc
  refine ⟨d, hd, ?_, ?_, hcd⟩
  · rcases hae with rfl | h1
    · exact hed
    · rcases hed with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (ord_trans (ord_mem_isOrd hM hα hd) h2 a h1)
  · rcases hbe with rfl | h1
    · exact hed
    · rcases hed with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (ord_trans (ord_mem_isOrd hM hα hd) h2 b h1)

lemma le_trans_ord (hM : M ⊨ ZFC) {α a b c : M} (hα : IsOrd α)
    (hc : Mem c α) (hab : a = b ∨ Mem a b) (hbc : b = c ∨ Mem b c) : a = c ∨ Mem a c := by
  rcases hab with rfl | h1
  · exact hbc
  · rcases hbc with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (ord_trans (ord_mem_isOrd hM hα hc) h2 a h1)

lemma ord_le_of_not_le (hM : M ⊨ ZFC) {α a b : M} (hα : IsOrd α)
    (ha : Mem a α) (hb : Mem b α) (h : ¬ (a = b ∨ Mem a b)) : Mem b a := by
  rcases ord_trichotomy_all hM (ord_mem_isOrd hM hα ha) (ord_mem_isOrd hM hα hb) with he | hlt | hgt
  · exact (h (Or.inl he)).elim
  · exact (h (Or.inr hlt)).elim
  · exact hgt

lemma appendWord_left_cancel (hM : M ⊨ ZFC) {A p u₁ u₂ : M}
    (hp : Mem p (wordsSet hM A)) (h1 : Mem u₁ (wordsSet hM A)) (h2 : Mem u₂ (wordsSet hM A))
    (he : appendWord hM (A := A) p u₁ = appendWord hM (A := A) p u₂) : u₁ = u₂ := by
  have hln := (wlen_append hM hp h1).symm.trans ((congrArg (wlen hM (A := A)) he).trans (wlen_append hM hp h2))
  have hlen : wlen hM (A := A) u₁ = wlen hM (A := A) u₂ :=
    omAdd_left_cancel hM (isWord_of_mem hM hp).1 (isWord_of_mem hM h1).1 (isWord_of_mem hM h2).1 hln
  refine word_eq_of_mem hM h1 h2 hlen fun j hj => ?_
  have hj2 : Mem j (wlen hM (A := A) u₂) := hlen ▸ hj
  calc val (wfn hM (A := A) u₁) j
      = val (wfn hM (A := A) (appendWord hM (A := A) p u₁)) (omAdd hM (wlen hM (A := A) p) j) :=
        (wfn_append_right hM hp h1 hj).symm
    _ = val (wfn hM (A := A) (appendWord hM (A := A) p u₂)) (omAdd hM (wlen hM (A := A) p) j) := by
        rw [he]
    _ = val (wfn hM (A := A) u₂) j := wfn_append_right hM hp h2 hj2

/-! ### Padding, labels, active letters, and paint -/

lemma pad_exists (hM : M ⊨ ZFC) {ω₁ A : M} (hA : IsFinset hM ω₁ A) :
    ∃ p : M, Mem p (Pat_M hM ω₁) ∧
      ∀ w : M, Mem w p ↔ ∃ v : M, Mem v A ∧ w = pair emp v := by
  let patDom := prod hM om ω₁
  let φ : Fm := exF fun v => andF (eqF (varT 0) (varT v)) (eqF (varT 1) (pairT empT (varT v)))
  obtain ⟨f, hfM, hfv⟩ := mk_fun_of_graph hM A patDom φ Fin.elim0
    (fun v w => w = pair emp v)
    (fun v w => by
      simp only [φ, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_andF, realize_eqF, realize_pairT, realize_empT,
        realize_varT_lt (show (0:ℕ) < 3 by omega),
        realize_varT_lt (show (1:ℕ) < 3 by omega),
        realize_varT_lt (show (2:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_eq]
      exact ⟨fun ⟨x, hx, hw⟩ => hx ▸ hw, fun hw => ⟨v, rfl, hw⟩⟩)
    (fun v _ => ⟨pair emp v, rfl, fun _ h => h⟩)
    (fun v w hv hw => hw ▸ (pair_mem_prod_iff hM om ω₁ emp v).mpr ⟨om_zero hM, hA.1 v hv⟩)
  have hff := ((mem_funSpace_iff hM A patDom f).mp hfM).2
  obtain ⟨p, hp⟩ := ran_exists hM f A patDom hff
  have hpF := finset_image_fun hM hA hff hp
  refine ⟨p, (mem_finsetSet_iff hM patDom p).mpr hpF, fun w => (hp w).trans ?_⟩
  constructor
  · rintro ⟨v, hv, hvw⟩
    exact ⟨v, hv, (val_eq_of_app hff hv hvw).symm.trans (hfv v hv)⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (hfv v hv) ▸ app_val_of_funcOn hff hv⟩

lemma labels_exists (hM : M ⊨ ZFC) {ω₁ f A : M}
    (hf : FuncOn f ω₁ ω₁) (hA : IsFinset hM ω₁ A) :
    ∃ Lset : M, IsFinset hM (Tag_M hM ω₁) Lset ∧
      ∀ w : M, Mem w Lset ↔ ∃ v : M, Mem v A ∧ w = pair emp (pair v (val f v)) := by
  obtain ⟨p, hp, hpM⟩ := pad_exists hM hA
  obtain ⟨Lset, hLM, hL⟩ := marks_exists hM hf hp
  refine ⟨Lset, (mem_finsetSet_iff hM (Tag_M hM ω₁) Lset).mp hLM, fun w => (hL w).trans ?_⟩
  constructor
  · rintro ⟨k, v, _, _, hkp, rfl⟩
    obtain ⟨v', hv', he⟩ := (hpM (pair k v)).mp hkp
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
    exact ⟨v, hv', rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨emp, v, om_zero hM, hA.1 v hv, (hpM (pair emp v)).mpr ⟨v, hv, rfl⟩, rfl⟩

lemma active_exists (hM : M ⊨ ZFC) {ω₁ f m A : M}
    (hf : FuncOn f ω₁ ω₁) (hA : IsFinset hM ω₁ A) :
    ∃ B : M, IsFinset hM ω₁ B ∧
      ∀ v : M, Mem v B ↔ Mem v A ∧ (val f v = m ∨ Mem (val f v) m) := by
  let φ : L.BoundedFormula Empty 3 :=
    (exF fun c => andF (app (varT 0) (varT 2) (varT c))
                       (orF (eqF (varT c) (varT 1)) (memF (varT c) (varT 1)))) 3
  obtain ⟨B, hB⟩ := sep_exists hM φ ![f, m] A
  have hB' : ∀ v : M, Mem v B ↔ Mem v A ∧ (val f v = m ∨ Mem (val f v) m) := fun v =>
    (hB v).trans (and_congr_right fun hv => by
      change φ.Realize Empty.elim (Fin.snoc ![f, m] v) ↔ _
      simp only [φ, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        BoundedFormula.realize_ex, realize_andF, realize_app, realize_orF,
        realize_eqF, realize_memF,
        realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
        realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_eq]
      exact ⟨fun ⟨c, hc, hle⟩ => (val_eq_of_app hf (hA.1 v hv) hc) ▸ hle,
        fun hle => ⟨val f v, app_val_of_funcOn hf (hA.1 v hv), hle⟩⟩)
  exact ⟨B, (finset_sub_isFinset hM hA fun v hv => ((hB' v).mp hv).1).1, hB'⟩

noncomputable def paintOn (hM : M ⊨ ZFC) (ω₁ H G A t : M) : M :=
  letI := Classical.propDecidable
  if h : ∃ m : M, Mem m A ∧ (∀ v : M, Mem v A → v = m ∨ Mem v m) ∧
      ∃ Lset : M, IsFinset hM (Tag_M hM ω₁) Lset ∧
        ∀ w : M, Mem w Lset ↔ ∃ v : M, Mem v A ∧
          (val (val H t) v = m ∨ Mem (val (val H t) v) m) ∧
          w = pair emp (pair v (val (val H t) v)) then
    parity_M hM (A := Tag_M hM ω₁) (val G h.choose) h.choose_spec.2.2.choose
  else emp

lemma paintOn_eq (hM : M ⊨ ZFC) {ω₁ H G A t m Lset : M}
    (hω₁ : IsOrd ω₁) (hA : Sub A ω₁)
    (hm : Mem m A) (hmax : ∀ v : M, Mem v A → v = m ∨ Mem v m)
    (hLF : IsFinset hM (Tag_M hM ω₁) Lset)
    (hL : ∀ w : M, Mem w Lset ↔ ∃ v : M, Mem v A ∧
      (val (val H t) v = m ∨ Mem (val (val H t) v) m) ∧
      w = pair emp (pair v (val (val H t) v))) :
    paintOn hM ω₁ H G A t = parity_M hM (A := Tag_M hM ω₁) (val G m) Lset := by
  letI := Classical.propDecidable
  have hex : ∃ m' : M, Mem m' A ∧ (∀ v : M, Mem v A → v = m' ∨ Mem v m') ∧
      ∃ L' : M, IsFinset hM (Tag_M hM ω₁) L' ∧
        ∀ w : M, Mem w L' ↔ ∃ v : M, Mem v A ∧
          (val (val H t) v = m' ∨ Mem (val (val H t) v) m') ∧
          w = pair emp (pair v (val (val H t) v)) :=
    ⟨m, hm, hmax, Lset, hLF, hL⟩
  unfold paintOn; rw [dif_pos hex]
  have hm' := hex.choose_spec.1
  have hmax' := hex.choose_spec.2.1
  have hL' := hex.choose_spec.2.2.choose_spec.2
  have hmeq : hex.choose = m := by
    rcases hmax hex.choose hm' with he | h1
    · exact he
    · rcases hmax' m hm with he | h2
      · exact he.symm
      · exact (not_mem_self hM m (ord_trans (ord_mem_isOrd hM hω₁ (hA m hm)) h1 m h2)).elim
  have hLeq : hex.choose_spec.2.2.choose = Lset := ax_ext hM _ _ fun w => by
    rw [hL', hL, hmeq]
  exact congrArg₂ (fun g s => parity_M hM (A := Tag_M hM ω₁) (val G g) s) hmeq hLeq

lemma paintOn_mem_two (hM : M ⊨ ZFC) (ω₁ H G A t : M) :
    Mem (paintOn hM ω₁ H G A t) (two_M hM) := by
  letI := Classical.propDecidable
  unfold paintOn
  split_ifs with h
  · exact parity_mem_two hM h.choose_spec.2.2.choose_spec.1
  · exact (mem_two_iff hM emp).mpr (Or.inl rfl)

lemma paintOn_eval (hM : M ⊨ ZFC) {ω₁ ω₂ H G A t m : M}
    (hω₁ : IsOrd ω₁) (hH : FuncOn H ω₂ (funSpace hM ω₁ ω₁))
    (ht : Mem t ω₂) (hA : IsFinset hM ω₁ A)
    (hm : Mem m A) (hmax : ∀ v : M, Mem v A → v = m ∨ Mem v m) :
    ∃ B Lset : M, IsFinset hM ω₁ B ∧
      (∀ v : M, Mem v B ↔ Mem v A ∧ (val (val H t) v = m ∨ Mem (val (val H t) v) m)) ∧
      IsFinset hM (Tag_M hM ω₁) Lset ∧
      (∀ w : M, Mem w Lset ↔ ∃ v : M, Mem v B ∧ w = pair emp (pair v (val (val H t) v))) ∧
      paintOn hM ω₁ H G A t = parity_M hM (A := Tag_M hM ω₁) (val G m) Lset := by
  have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H t)).mp (val_mem_cod hH ht)).2
  obtain ⟨B, hBF, hB⟩ := active_exists hM (m := m) hht hA
  obtain ⟨Lset, hLF, hL⟩ := labels_exists hM hht hBF
  refine ⟨B, Lset, hBF, hB, hLF, hL, paintOn_eq hM hω₁ hA.1 hm hmax hLF fun w => ?_⟩
  rw [hL]
  exact exists_congr fun v => by rw [hB]; tauto

/-! ### Uniform upper bound on ω₁ for countable families -/

lemma uniform_at_1170 (hM : M ⊨ ZFC) {ω₁ I : M}
    (hω₁ : IsHartogs om ω₁) (hI : Countable_M I)
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 2)) (ps : Fin n → M) (P : M → M → Prop)
    (hφ : ∀ i b : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps i) b) ↔ P i b)
    (hmono : ∀ i b1 b2 : M, Mem i I → Mem b1 ω₁ → Mem b2 ω₁ → Mem b1 b2 → P i b1 → P i b2)
    (hex : ∀ i : M, Mem i I → ∃ b : M, Mem b ω₁ ∧ P i b) :
    ∃ b : M, Mem b ω₁ ∧ ∀ i : M, Mem i I → P i b := by
  obtain ⟨f, hf, hfv⟩ := choose_witness_fun hM I ω₁ φ ps P hφ hex
  obtain ⟨b, hb, hbd⟩ := upper_bound_ω₁ hM hω₁ hI hf
  exact ⟨b, hb, fun i hi => hmono i (val f i) b hi (val_mem_cod hf hi) hb (hbd i hi) (hfv i hi)⟩

/-! ### Suffix function Rf and fixed test construction -/

lemma suffix_fun_exists (hM : M ⊨ ZFC) {ω₁ ω₂ W T addG a0 p0 : M} {R : M → M}
    (hW : FuncOn W ω₂ (funSpace hM ω₂ (wordsSet hM ω₁)))
    (hT : FuncOn T (prod hM om om) ω₂)
    (hadd : ∀ x y : M, Mem x om → Mem y om → val addG (pair x y) = omAdd hM x y)
    (haddF : FuncOn addG (prod hM om om) om)
    (ha0 : Mem a0 ω₂) (hp0 : Mem p0 (wordsSet hM ω₁))
    (hR : ∀ p : M, Mem p (prod hM om om) → Mem (R p) (wordsSet hM ω₁))
    (heq : ∀ p : M, Mem p (prod hM om om) →
      val (val W (val T p)) a0 = appendWord hM (A := ω₁) p0 (R p)) :
    ∃ Rf : M, FuncOn Rf (prod hM om om) (wordsSet hM ω₁) ∧
      ∀ p : M, Mem p (prod hM om om) → val Rf p = R p := by
  let words := wordsSet hM ω₁
  let G := prod hM om om
  -- Params: 0=W, 1=T, 2=addG, 3=a0, 4=p0, 5=words; p=6, u=7.
  let φ : L.BoundedFormula Empty 8 :=
    (andF (memF (varT 7) (varT 5))
      (exF fun t => andF (app (varT 1) (varT 6) (varT t))
        (exF fun w => andF (embedFm val2EqFm (![⟨0, by omega⟩, ⟨8, by omega⟩, ⟨3, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10))
          (embedFm isAppendFm (![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10))))) 8
  let P (p u : M) : Prop :=
    Mem u words ∧ ∃ t : M, App T p t ∧ ∃ w : M,
      val2EqFm.Realize Empty.elim ![W, t, a0, w] ∧
      isAppendFm.Realize Empty.elim ![addG, p0, u, w]
  have hP_iff : ∀ p u : M, Mem p G → (P p u ↔ u = R p) := fun p u hp => by
    have ht := val_mem_cod hT hp
    have hwt_f := ((mem_funSpace_iff hM ω₂ words (val W (val T p))).mp (val_mem_cod hW ht)).2
    have hwm := val_mem_cod hwt_f ha0
    constructor
    · rintro ⟨hu, t, htp, w, hv2, happ⟩
      have hteq : t = val T p := (val_eq_of_app hT hp htp).symm; subst hteq
      have hweq : w = val (val W (val T p)) a0 :=
        (val2_iff_eq hW ht ha0).mp ((realize_val2EqFm W (val T p) a0 w).mp hv2)
      subst hweq
      have hwa : val (val W (val T p)) a0 = appendWord hM (A := ω₁) p0 u :=
        (realize_isAppendFm hM hadd haddF hp0 hu hwm).mp happ
      exact appendWord_left_cancel hM hp0 hu (hR p hp) (hwa.symm.trans (heq p hp))
    · rintro rfl
      refine ⟨hR p hp, val T p, app_val_of_funcOn hT hp, val (val W (val T p)) a0, ?_, ?_⟩
      · exact (realize_val2EqFm W (val T p) a0 _).mpr ((val2_iff_eq hW ht ha0).mpr rfl)
      · exact (realize_isAppendFm hM hadd haddF hp0 (hR p hp) hwm).mpr (heq p hp)
  obtain ⟨Rf, hRfM, hRfV⟩ := mk_fun_of_graph hM G words (embedFm φ id)
    ![W, T, addG, a0, p0, words] P
    (fun p u => by
      let ps : Fin 6 → M := ![W, T, addG, a0, p0, words]
      have hps0 : ps ⟨0, by omega⟩ = W := rfl
      have hps1 : ps ⟨1, by omega⟩ = T := rfl
      have hps2 : ps ⟨2, by omega⟩ = addG := rfl
      have hps3 : ps ⟨3, by omega⟩ = a0 := rfl
      have hps4 : ps ⟨4, by omega⟩ = p0 := rfl
      have hps5 : ps ⟨5, by omega⟩ = words := rfl
      rw [realize_embedFm]
      change φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps p) u) ↔ _
      simp only [φ, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_andF, realize_memF, BoundedFormula.realize_ex, realize_app, realize_embedFm,
        realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
        realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
        snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
        snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_eq, hps1, hps5, P]
      refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ =>
        exists_congr fun w => and_congr ?_ ?_
      · have harg : (fun j : Fin 4 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) u) t) w : Fin 10 → M)
              ((![⟨0, by omega⟩, ⟨8, by omega⟩, ⟨3, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10) j)) =
            ![W, t, a0, w] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps3 | rfl
        exact Iff.of_eq (congrArg (val2EqFm.Realize Empty.elim) harg)
      · have harg : (fun j : Fin 4 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) u) t) w : Fin 10 → M)
              ((![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] : Fin 4 → Fin 10) j)) =
            ![addG, p0, u, w] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps2 | exact hps4 | rfl
        exact Iff.of_eq (congrArg (isAppendFm.Realize Empty.elim) harg))
    (fun p hp => ⟨R p, (hP_iff p (R p) hp).mpr rfl, fun u hu => (hP_iff p u hp).mp hu⟩)
    (fun p u hp hu => ((hP_iff p u hp).mp hu) ▸ hR p hp)
  exact ⟨Rf, ((mem_funSpace_iff hM G words Rf).mp hRfM).2,
    fun p hp => (hP_iff p (val Rf p) hp).mp (hRfV p hp)⟩

/-! ### Fixed test construction -/

lemma fixedTest_exists (hM : M ⊨ ZFC) {ω₁ ω₂ H T Rf n : M}
    (hH : FuncOn H ω₂ (funSpace hM ω₁ ω₁))
    (hT : FuncOn T (prod hM om om) ω₂)
    (hRf : FuncOn Rf (prod hM om om) (wordsSet hM ω₁))
    (hn : Mem n om) :
    ∃ B : M, Mem B (Test_M hM ω₁) ∧
      ∀ i : M, Mem i om → ∀ w : M, Mem w (val B i) ↔
        ∃ v : M, wmem hM (A := ω₁) v (val Rf (pair n i)) ∧
          w = pair emp (pair v (val (val H (val T (pair n i))) v)) := by
  let finTag := finsetSet hM (Tag_M hM ω₁)
  -- Params: 0=H, 1=T, 2=Rf, 3=n; i=4, Lset=5.
  let φ : L.BoundedFormula Empty 6 :=
    (allF fun w => iffF (memF (varT w) (varT 5))
      (exF fun t => andF (app (varT 1) (pairT (varT 3) (varT 4)) (varT t))
        (exF fun ht => andF (app (varT 0) (varT t) (varT ht))
          (exF fun rw0 => andF (app (varT 2) (pairT (varT 3) (varT 4)) (varT rw0))
            (exF fun len => exF fun fn => andF (eqF (varT rw0) (pairT (varT len) (varT fn)))
              (exIn (varT len) fun k => exF fun v => andF (app (varT fn) (varT k) (varT v))
                (exF fun c => andF (app (varT ht) (varT v) (varT c))
                  (eqF (varT w) (pairT empT (pairT (varT v) (varT c))))))))))) 6
  let Q (i Lset : M) : Prop :=
    ∀ w : M, Mem w Lset ↔
      ∃ t : M, App T (pair n i) t ∧ ∃ ht : M, App H t ht ∧
        ∃ rw0 : M, App Rf (pair n i) rw0 ∧
          ∃ len fn : M, rw0 = pair len fn ∧
            ∃ k : M, Mem k len ∧ ∃ v : M, App fn k v ∧
              ∃ c : M, App ht v c ∧ w = pair emp (pair v c)
  have hQ_iff : ∀ i Lset : M, Mem i om →
      (Q i Lset ↔ ∀ w : M, Mem w Lset ↔
        ∃ v : M, wmem hM (A := ω₁) v (val Rf (pair n i)) ∧
          w = pair emp (pair v (val (val H (val T (pair n i))) v))) := fun i Lset hi => by
    have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
    have ht := val_mem_cod hT hp
    have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH ht)).2
    have hwm := val_mem_cod hRf hp
    have hwi := isWord_of_mem hM hwm
    have hwf := ((mem_funSpace_iff hM _ ω₁ _).mp hwi.2.1).2
    refine forall_congr' fun w => iff_congr Iff.rfl ?_
    constructor
    · rintro ⟨t, htp, ht0, hHt, rw0, hRfp, len, fn, hpair, k, hk, v, hv, c, hc, rfl⟩
      have hteq : t = val T (pair n i) := (val_eq_of_app hT hp htp).symm; subst hteq
      have hhteq : ht0 = val H (val T (pair n i)) := (val_eq_of_app hH ht hHt).symm; subst hhteq
      have hrweq : rw0 = val Rf (pair n i) := (val_eq_of_app hRf hp hRfp).symm; subst hrweq
      obtain ⟨hleq, hfeq⟩ := (ax_pair_inj hM _ _ _ _).mp (hpair.symm.trans hwi.2.2)
      subst hleq; subst hfeq
      have hvm := val_mem_cod hwf hk
      have hveq : v = val (wfn hM (A := ω₁) (val Rf (pair n i))) k := (val_eq_of_app hwf hk hv).symm
      have hceq : c = val (val H (val T (pair n i))) v := (val_eq_of_app hht (hveq ▸ hvm) hc).symm
      exact ⟨v, ⟨k, hk, hveq.symm⟩, by rw [hceq]⟩
    · rintro ⟨v, ⟨k, hk, hvk⟩, rfl⟩
      have hvω := hvk ▸ val_mem_cod hwf hk
      exact ⟨val T (pair n i), app_val_of_funcOn hT hp,
        val H (val T (pair n i)), app_val_of_funcOn hH ht,
        val Rf (pair n i), app_val_of_funcOn hRf hp,
        wlen hM (A := ω₁) (val Rf (pair n i)), wfn hM (A := ω₁) (val Rf (pair n i)), hwi.2.2,
        k, hk, v, hvk ▸ app_val_of_funcOn hwf hk,
        val (val H (val T (pair n i))) v, app_val_of_funcOn hht hvω, rfl⟩
  have hQ_ex : ∀ i : M, Mem i om → ∃ Lset : M, Mem Lset finTag ∧ Q i Lset := fun i hi => by
    have hp := (pair_mem_prod_iff hM om om n i).mpr ⟨hn, hi⟩
    have ht := val_mem_cod hT hp
    have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair n i)))).mp (val_mem_cod hH ht)).2
    have hwm := val_mem_cod hRf hp
    obtain ⟨Lset, hLF, hL⟩ := labels_exists hM hht (toFinset_isFinset hM hwm)
    refine ⟨Lset, (mem_finsetSet_iff hM _ Lset).mpr hLF, (hQ_iff i Lset hi).mpr fun w => ?_⟩
    rw [hL]
    exact exists_congr fun v => and_congr_left fun _ => mem_toFinset_iff hM hwm
  obtain ⟨B, hBF, hBV⟩ := choose_witness_fun hM om finTag φ ![H, T, Rf, n] Q
    (fun i Lset => by
      let ps : Fin 4 → M := ![H, T, Rf, n]
      have hps0 : ps ⟨0, by omega⟩ = H := rfl
      have hps1 : ps ⟨1, by omega⟩ = T := rfl
      have hps2 : ps ⟨2, by omega⟩ = Rf := rfl
      have hps3 : ps ⟨3, by omega⟩ = n := rfl
      change φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps i) Lset) ↔ _
      simp only [φ, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
        realize_allF, realize_iffF, realize_memF, BoundedFormula.realize_ex,
        realize_andF, realize_app, realize_pairT, realize_eqF, realize_empT,
        realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (1:ℕ) < 8 by omega),
        realize_varT_lt (show (2:ℕ) < 10 by omega),
        realize_varT_lt (show (3:ℕ) < 8 by omega), realize_varT_lt (show (3:ℕ) < 10 by omega),
        realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 10 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
        realize_varT_lt (show (6:ℕ) < 15 by omega),
        realize_varT_lt (show (6:ℕ) < 16 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
        realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 16 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 15 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
        realize_varT_lt (show (9:ℕ) < 12 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
        realize_varT_lt (show (10:ℕ) < 13 by omega), realize_varT_lt (show (11:ℕ) < 12 by omega),
        realize_varT_lt (show (11:ℕ) < 13 by omega), realize_varT_lt (show (11:ℕ) < 14 by omega),
        realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 14 by omega),
        realize_varT_lt (show (12:ℕ) < 16 by omega),
        realize_varT_lt (show (13:ℕ) < 14 by omega), realize_varT_lt (show (13:ℕ) < 15 by omega),
        realize_varT_lt (show (13:ℕ) < 16 by omega),
        realize_varT_lt (show (14:ℕ) < 15 by omega), realize_varT_lt (show (14:ℕ) < 16 by omega),
        realize_varT_lt (show (15:ℕ) < 16 by omega),
        snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
        snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
        snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
        snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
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
        snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
        snoc_lt _ _ (show (6:ℕ) < 16 by omega) (show (6:ℕ) < 15 by omega),
        snoc_lt _ _ (show (6:ℕ) < 15 by omega) (show (6:ℕ) < 14 by omega),
        snoc_lt _ _ (show (6:ℕ) < 14 by omega) (show (6:ℕ) < 13 by omega),
        snoc_lt _ _ (show (6:ℕ) < 13 by omega) (show (6:ℕ) < 12 by omega),
        snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
        snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (8:ℕ) < 15 by omega) (show (8:ℕ) < 14 by omega),
        snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega),
        snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
        snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
        snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
        snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
        snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
        snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
        snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega),
        snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
        snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
        snoc_lt _ _ (show (13:ℕ) < 16 by omega) (show (13:ℕ) < 15 by omega),
        snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega),
        snoc_lt _ _ (show (14:ℕ) < 16 by omega) (show (14:ℕ) < 15 by omega),
        snoc_eq, hps0, hps1, hps2, hps3, Q])
    hQ_ex
  obtain ⟨hBm, _, hBval⟩ := restrict_to_funSpace hM hBF
  exact ⟨binInter hM B (prod hM om finTag), hBm, fun i hi => by
    rw [hBval i hi]; exact (hQ_iff i (val B i) hi).mp (hBV i hi)⟩

/-! ### Stability of active sets across rows of T -/

lemma stable_active (hM : M ⊨ ZFC) {ω₁ ω₂ H T P m : M}
    (hω₁ : IsOrd ω₁) (hH : FuncOn H ω₂ (funSpace hM ω₁ ω₁))
    (hT : FuncOn T (prod hM om om) ω₂) (hP : IsFinset hM ω₁ P)
    (hdec : ∀ i j p q : M, Mem i om → Mem j om → Mem p om → Mem q om → Mem i j →
      ∀ v : M, Mem v P → (val (val H (val T (pair j q))) v = m ∨ Mem (val (val H (val T (pair j q))) v) m) →
        (val (val H (val T (pair i p))) v = m ∨ Mem (val (val H (val T (pair i p))) v) m)) :
    ∃ n : M, Mem n om ∧ ∀ i : M, Mem i om →
      ∀ v : M, Mem v P →
        ((val (val H (val T (pair n i))) v = m ∨ Mem (val (val H (val T (pair n i))) v) m) ↔
         (val (val H (val T (pair (succ hM n) emp))) v = m ∨ Mem (val (val H (val T (pair (succ hM n) emp))) v) m)) := by
  let F (i p : M) : M :=
    letI := Classical.propDecidable
    if h : Mem i om ∧ Mem p om then
      (active_exists hM (m := m)
        ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair i p)))).mp
          (val_mem_cod hH (val_mem_cod hT ((pair_mem_prod_iff hM om om i p).mpr h)))).2 hP).choose
    else emp
  have hF_spec : ∀ i p : M, Mem i om → Mem p om →
      IsFinset hM ω₁ (F i p) ∧
      ∀ v : M, Mem v (F i p) ↔ Mem v P ∧
        (val (val H (val T (pair i p))) v = m ∨ Mem (val (val H (val T (pair i p))) v) m) := by
    intro i p hi hp
    letI := Classical.propDecidable
    have hspec := (active_exists hM (m := m)
      ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair i p)))).mp
        (val_mem_cod hH (val_mem_cod hT ((pair_mem_prod_iff hM om om i p).mpr ⟨hi, hp⟩)))).2 hP).choose_spec
    simpa only [F, dif_pos (And.intro hi hp)] using hspec
  -- Build Y = {k ∈ om | ∃ i ∈ om, |F(i, emp)| = k} using sep_exists + isBijOnFm!
  -- Params: 0=H, 1=T, 2=P, 3=m; k=4.
  let φY : L.BoundedFormula Empty 5 :=
    (exIn omT fun i => exF fun ti => andF (app (varT 1) (pairT (varT i) empT) (varT ti))
      (exF fun ht => andF (app (varT 0) (varT ti) (varT ht))
        (exF fun S => andF (allF fun v => iffF (memF (varT v) (varT S))
          (andF (memF (varT v) (varT 2))
            (exF fun c => andF (app (varT ht) (varT v) (varT c))
              (orF (eqF (varT c) (varT 3)) (memF (varT c) (varT 3))))))
          (exF fun e => embedFm isBijOnFm (![⟨9, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩] : Fin 3 → Fin 10))))) 5
  obtain ⟨Y, hY0⟩ := sep_exists hM φY ![H, T, P, m] om
  have hY : ∀ k : M, Mem k Y ↔ Mem k om ∧ ∃ i : M, Mem i om ∧ finset_card hM (A := ω₁) (F i emp) = k := by
    intro k
    refine (hY0 k).trans (and_congr_right fun hk => ?_)
    let ps : Fin 4 → M := ![H, T, P, m]
    have hps0 : ps ⟨0, by omega⟩ = H := rfl
    have hps1 : ps ⟨1, by omega⟩ = T := rfl
    have hps2 : ps ⟨2, by omega⟩ = P := rfl
    have hps3 : ps ⟨3, by omega⟩ = m := rfl
    change φY.Realize Empty.elim (Fin.snoc ps k) ↔ _
    simp only [φY, exIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      BoundedFormula.realize_ex, realize_andF, realize_memF, realize_omT,
      realize_app, realize_pairT, realize_empT, realize_allF, realize_iffF,
      realize_orF, realize_eqF, realize_embedFm,
      realize_varT_lt (show (0:ℕ) < 8 by omega), realize_varT_lt (show (1:ℕ) < 7 by omega),
      realize_varT_lt (show (2:ℕ) < 10 by omega), realize_varT_lt (show (3:ℕ) < 11 by omega),
      realize_varT_lt (show (5:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 11 by omega),
      realize_varT_lt (show (7:ℕ) < 12 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
      realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
      realize_varT_lt (show (9:ℕ) < 12 by omega),
      realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
      realize_varT_lt (show (11:ℕ) < 12 by omega),
      snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
      snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
      snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
      snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
      snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
      snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
      snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_eq, hps0, hps1, hps2, hps3]
    constructor
    · rintro ⟨i, hi, ti, hti, ht, hHt, S, hS, e, hbij⟩
      have hp := (pair_mem_prod_iff hM om om i emp).mpr ⟨hi, om_zero hM⟩
      have htm := val_mem_cod hT hp
      have hteq : ti = val T (pair i emp) := (val_eq_of_app hT hp hti).symm; subst hteq
      have hhteq : ht = val H (val T (pair i emp)) := (val_eq_of_app hH htm hHt).symm; subst hhteq
      have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair i emp)))).mp (val_mem_cod hH htm)).2
      have harg : ∀ (t0 h0 S0 e0 : M),
          (fun j : Fin 3 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps k) i) t0) h0) S0) e0 : Fin 10 → M)
              ((![⟨9, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩] : Fin 3 → Fin 10) j)) = ![e0, k, S0] := by
        intro t0 h0 S0 e0; funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> rfl
      have hbij' : BijOn_M e k S := (realize_isBijOnFm e k S).mp (by rwa [harg _ _ S e] at hbij)
      have hSeq : S = F i emp := ax_ext hM _ _ fun v => by
        rw [hS v, (hF_spec i emp hi (om_zero hM)).2 v]
        refine and_congr_right fun hvP => ?_
        exact ⟨fun ⟨c, hc, hle⟩ => (val_eq_of_app hht (hP.1 v hvP) hc) ▸ hle,
          fun hle => ⟨_, app_val_of_funcOn hht (hP.1 v hvP), hle⟩⟩
      subst hSeq
      exact ⟨i, hi, finset_card_eq hM hk ⟨e, hbij'⟩⟩
    · rintro ⟨i, hi, hcard⟩
      have hp := (pair_mem_prod_iff hM om om i emp).mpr ⟨hi, om_zero hM⟩
      have htm := val_mem_cod hT hp
      have hht := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val T (pair i emp)))).mp (val_mem_cod hH htm)).2
      obtain ⟨_, e, hbij⟩ := finset_card_spec hM (hF_spec i emp hi (om_zero hM)).1
      rw [hcard] at hbij
      refine ⟨i, hi, val T (pair i emp), app_val_of_funcOn hT hp,
        val H (val T (pair i emp)), app_val_of_funcOn hH htm, F i emp, ?_, e, ?_⟩
      · intro v
        rw [(hF_spec i emp hi (om_zero hM)).2 v]
        refine and_congr_right fun hvP => ?_
        exact ⟨fun hle => ⟨_, app_val_of_funcOn hht (hP.1 v hvP), hle⟩,
          fun ⟨c, hc, hle⟩ => (val_eq_of_app hht (hP.1 v hvP) hc) ▸ hle⟩
      · have harg : (fun j : Fin 3 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps k) i) (val T (pair i emp)))
              (val H (val T (pair i emp)))) (F i emp)) e : Fin 10 → M)
              ((![⟨9, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩] : Fin 3 → Fin 10) j)) = ![e, k, F i emp] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> rfl
        rw [harg]; exact (realize_isBijOnFm e k (F i emp)).mpr hbij
  have hYne : Y ≠ emp := fun he => by
    have hmem : Mem (finset_card hM (A := ω₁) (F emp emp)) Y :=
      (hY _).mpr ⟨(finset_card_spec hM (hF_spec emp emp (om_zero hM) (om_zero hM)).1).1, emp, om_zero hM, rfl⟩
    exact ax_emptyset hM _ (he ▸ hmem)
  obtain ⟨k0, hk0Y, hk0min⟩ := ord_min hM (om_isOrd hM) (fun k hk => ((hY k).mp hk).1) hYne
  obtain ⟨hk0_om, k, hk_om, hkcard⟩ := (hY k0).mp hk0Y
  let n := succ hM k
  have hn_om : Mem n om := om_succ_mem hM hk_om
  have hsn_om : Mem (succ hM n) om := om_succ_mem hM hn_om
  refine ⟨n, hn_om, fun i hi => ?_⟩
  have hsub1 : Sub (F (succ hM n) emp) (F n i) := fun v hv => by
    obtain ⟨hvP, hle⟩ := ((hF_spec (succ hM n) emp hsn_om (om_zero hM)).2 v).mp hv
    exact ((hF_spec n i hn_om hi).2 v).mpr ⟨hvP,
      hdec n (succ hM n) i emp hn_om hsn_om hi (om_zero hM) ((mem_succ_iff hM n n).mpr (Or.inr rfl)) v hvP hle⟩
  have hsub2 : Sub (F n i) (F k emp) := fun v hv => by
    obtain ⟨hvP, hle⟩ := ((hF_spec n i hn_om hi).2 v).mp hv
    exact ((hF_spec k emp hk_om (om_zero hM)).2 v).mpr ⟨hvP,
      hdec k n emp i hk_om hn_om (om_zero hM) hi ((mem_succ_iff hM k k).mpr (Or.inr rfl)) v hvP hle⟩
  have hc1 := finset_card_le_of_sub hM (hF_spec k emp hk_om (om_zero hM)).1 hsub2
  have hc_ge : k0 = finset_card hM (A := ω₁) (F (succ hM n) emp) ∨
      Mem k0 (finset_card hM (A := ω₁) (F (succ hM n) emp)) := by
    have hcm := (finset_card_spec hM (hF_spec (succ hM n) emp hsn_om (om_zero hM)).1).1
    have hcY : Mem (finset_card hM (A := ω₁) (F (succ hM n) emp)) Y :=
      (hY _).mpr ⟨hcm, succ hM n, hsn_om, rfl⟩
    rcases ord_trichotomy_all hM (ord_mem_isOrd hM (om_isOrd hM) hk0_om)
        (ord_mem_isOrd hM (om_isOrd hM) hcm) with he | hlt | hgt
    · exact Or.inl he
    · exact Or.inr hlt
    · exact (hk0min _ hcY hgt).elim
  have hle_card : finset_card hM (A := ω₁) (F n i) = finset_card hM (A := ω₁) (F (succ hM n) emp) ∨
      Mem (finset_card hM (A := ω₁) (F n i)) (finset_card hM (A := ω₁) (F (succ hM n) emp)) :=
    le_trans_ord hM (om_isOrd hM) (finset_card_spec hM (hF_spec (succ hM n) emp hsn_om (om_zero hM)).1).1
      (hkcard ▸ hc1) hc_ge
  have heq_F : F (succ hM n) emp = F n i :=
    finset_eq_of_sub_of_card_le hM (hF_spec n i hn_om hi).1 hsub1 hle_card
  intro v hvP
  have hiff := congrArg (fun S => Mem v S) heq_F
  simp only [eq_iff_iff] at hiff
  rw [(hF_spec (succ hM n) emp hsn_om (om_zero hM)).2 v, (hF_spec n i hn_om hi).2 v] at hiff
  exact ⟨fun h => (hiff.mpr ⟨hvP, h⟩).2, fun h => (hiff.mp ⟨hvP, h⟩).2⟩

/-! ### Row splitting and CH_negative1170 -/

end Colour1170

end Erdos1170V2
