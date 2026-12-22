import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCFin

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Existence of Hartogs ordinals, ordinal-isomorphism uniqueness, omega x omega
pairing, and countability closure lemmas inside an arbitrary model M of ZFC.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Hartogs
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Strict well-orders and ordinal collapses -/

def IsStrictWO (hM : M ⊨ ZFC) (S R : M) : Prop :=
  Sub R (prod hM S S) ∧
  (∀ x y : M, Mem x S → Mem y S → x = y ∨ Mem (pair x y) R ∨ Mem (pair y x) R) ∧
  (∀ T : M, Sub T S → T ≠ emp → ∃ m : M, Mem m T ∧ ∀ w : M, Mem w T → ¬ Mem (pair w m) R)

def IsOrderIso (α S R e : M) : Prop :=
  IsOrd α ∧ BijOn_M e α S ∧
  ∀ a b : M, Mem a α → Mem b α → (Mem a b ↔ Mem (pair (val e a) (val e b)) R)

lemma strictWO_irrefl (hM : M ⊨ ZFC) {S R x : M} (hwo : IsStrictWO hM S R) (hx : Mem x S) :
    ¬ Mem (pair x x) R := by
  intro hxx
  obtain ⟨m, hm, hmin⟩ := hwo.2.2 (sing hM x)
    (fun z hz => (mem_sing_iff hM x z).mp hz ▸ hx)
    (fun h => ax_emptyset hM x (h ▸ (mem_sing_iff hM x x).mpr rfl))
  rw [mem_sing_iff] at hm
  exact hmin x (hm ▸ (mem_sing_iff hM x x).mpr rfl) (hm ▸ hxx)

lemma strictWO_asymm (hM : M ⊨ ZFC) {S R x y : M} (hwo : IsStrictWO hM S R)
    (hx : Mem x S) (hy : Mem y S) (hxy : Mem (pair x y) R) : ¬ Mem (pair y x) R := by
  intro hyx
  obtain ⟨m, hm, hmin⟩ := hwo.2.2 (upair hM x y)
    (fun z hz => ((mem_upair_iff hM x y z).mp hz).elim (fun h => h ▸ hx) (fun h => h ▸ hy))
    (fun h => ax_emptyset hM x (h ▸ (mem_upair_iff hM x y x).mpr (Or.inl rfl)))
  rcases (mem_upair_iff hM x y m).mp hm with hm_e | hm_e
  · exact hmin y ((mem_upair_iff hM x y y).mpr (Or.inr rfl)) (hm_e ▸ hyx)
  · exact hmin x ((mem_upair_iff hM x y x).mpr (Or.inl rfl)) (hm_e ▸ hxy)

lemma strictWO_trans (hM : M ⊨ ZFC) {S R x y z : M} (hwo : IsStrictWO hM S R)
    (hx : Mem x S) (hy : Mem y S) (hz : Mem z S)
    (hxy : Mem (pair x y) R) (hyz : Mem (pair y z) R) : Mem (pair x z) R := by
  rcases hwo.2.1 x z hx hz with rfl | hxz | hzx
  · exact (strictWO_asymm hM hwo hx hy hxy hyz).elim
  · exact hxz
  · let T := binUnion hM (upair hM x y) (sing hM z)
    obtain ⟨m, hm, hmin⟩ := hwo.2.2 T
      (fun w hw => by
        rcases (mem_binUnion_iff hM _ _ w).mp hw with h1 | h2
        · exact ((mem_upair_iff hM x y w).mp h1).elim (fun h => h ▸ hx) (fun h => h ▸ hy)
        · exact (mem_sing_iff hM z w).mp h2 ▸ hz)
      (fun h => ax_emptyset hM z (h ▸ (mem_binUnion_iff hM _ _ z).mpr (Or.inr ((mem_sing_iff hM z z).mpr rfl))))
    rcases (mem_binUnion_iff hM _ _ m).mp hm with h1 | h2
    · rcases (mem_upair_iff hM x y m).mp h1 with hm_e | hm_e
      · exact (hmin z ((mem_binUnion_iff hM _ _ z).mpr (Or.inr ((mem_sing_iff hM z z).mpr rfl))) (hm_e ▸ hzx)).elim
      · exact (hmin x ((mem_binUnion_iff hM _ _ x).mpr (Or.inl ((mem_upair_iff hM x y x).mpr (Or.inl rfl)))) (hm_e ▸ hxy)).elim
    · rw [mem_sing_iff] at h2
      exact (hmin y ((mem_binUnion_iff hM _ _ y).mpr (Or.inl ((mem_upair_iff hM x y y).mpr (Or.inr rfl)))) (h2 ▸ hyz)).elim

lemma strictWO_restrict (hM : M ⊨ ZFC) {S R T : M} (hwo : IsStrictWO hM S R) (hTS : Sub T S) :
    IsStrictWO hM T (binInter hM R (prod hM T T)) := by
  refine ⟨fun z hz => ((mem_binInter_iff hM R (prod hM T T) z).mp hz).2,
    fun x y hx hy => ?_, fun U hUT hUne => ?_⟩
  · rcases hwo.2.1 x y (hTS x hx) (hTS y hy) with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((mem_binInter_iff hM R (prod hM T T) _).mpr
        ⟨h1, (pair_mem_prod_iff hM T T x y).mpr ⟨hx, hy⟩⟩))
    · exact Or.inr (Or.inr ((mem_binInter_iff hM R (prod hM T T) _).mpr
        ⟨h2, (pair_mem_prod_iff hM T T y x).mpr ⟨hy, hx⟩⟩))
  · obtain ⟨m, hm, hmin⟩ := hwo.2.2 U (sub_trans hUT hTS) hUne
    exact ⟨m, hm, fun w hw hlt => hmin w hw ((mem_binInter_iff hM R (prod hM T T) _).mp hlt).1⟩

/-- Order-preserving bijection between two ordinals is the identity. -/
theorem ord_iso_eq (hM : M ⊨ ZFC) {α β e : M}
    (hα : IsOrd α) (hβ : IsOrd β) (he : BijOn_M e α β)
    (hiso : ∀ a b : M, Mem a α → Mem b α → (Mem a b ↔ Mem (val e a) (val e b))) :
    α = β ∧ ∀ a : M, Mem a α → val e a = a := by
  have hval : ∀ a : M, Mem a α → val e a = a := by
    obtain ⟨B, hB⟩ := sep_Fm hM
      (notF (app (varT 0) (varT 1) (varT 1)))
      ![e] α (fun a => ¬ App e a a)
      (fun a => by
        simp [show (0:ℕ) < 2 by omega, show (1:ℕ) < 2 by omega,
          snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega), snoc_eq])
    by_cases hBe : B = emp
    · intro a ha
      have hna : ¬ ¬ App e a a := fun h => ax_emptyset hM a (hBe ▸ (hB a).mpr ⟨ha, h⟩)
      push Not at hna
      exact val_eq_of_app he.1.1 ha hna
    · obtain ⟨m, hm, hmin⟩ := ord_min hM hα (fun z hz => ((hB z).mp hz).1) hBe
      obtain ⟨hmα, hnm⟩ := (hB m).mp hm
      have hprev : ∀ z : M, Mem z m → val e z = z := fun z hzm => by
        have hzα := ord_trans hα hmα z hzm
        have hzz : App e z z := by
          by_contra hc; exact hmin z ((hB z).mpr ⟨hzα, hc⟩) hzm
        exact val_eq_of_app he.1.1 hzα hzz
      have hem_eq : val e m = m := ax_ext hM (val e m) m fun w => by
        constructor
        · intro hw
          have hwβ := ord_trans hβ (val_mem_cod he.1.1 hmα) w hw
          obtain ⟨z, hzα, hzw⟩ := he.2 w hwβ
          have hwe := val_eq_of_app he.1.1 hzα hzw
          have hzm : Mem z m := (hiso z m hzα hmα).mpr (hwe ▸ hw)
          rw [hprev z hzm] at hwe
          exact hwe ▸ hzm
        · intro hw
          have hwα := ord_trans hα hmα w hw
          have := (hiso w m hwα hmα).mp hw
          rwa [hprev w hw] at this
      have happ := app_val_of_funcOn he.1.1 hmα
      rw [hem_eq] at happ
      exact (hnm happ).elim
  refine ⟨ax_ext hM α β fun z => ⟨fun hz => hval z hz ▸ val_mem_cod he.1.1 hz, fun hz => ?_⟩, hval⟩
  obtain ⟨a, ha, hya⟩ := he.2 z hz
  have := (val_eq_of_app he.1.1 ha hya).symm.trans (hval a ha)
  exact this ▸ ha

theorem ord_iso_unique (hM : M ⊨ ZFC) {α₁ α₂ S R e₁ e₂ : M}
    (h1 : IsOrderIso α₁ S R e₁) (h2 : IsOrderIso α₂ S R e₂) : α₁ = α₂ := by
  obtain ⟨inv2, _, hinv2_bij, hinv2_l, hinv2_r⟩ := inv_func_on_exists hM h2.2.1
  obtain ⟨c, hc, hcv⟩ := comp_exists hM h1.2.1.1.1 hinv2_bij.1.1
  have hc_f := ((mem_funSpace_iff hM α₁ α₂ c).mp hc).2
  have hc_inj : InjOn_M c α₁ α₂ := ⟨hc_f, fun i hi j hj z hz hiz hjz => by
    have hci := (val_eq_of_app hc_f hi hiz).symm.trans (hcv i hi)
    have hcj := (val_eq_of_app hc_f hj hjz).symm.trans (hcv j hj)
    have he1i := val_mem_cod h1.2.1.1.1 hi
    have he1j := val_mem_cod h1.2.1.1.1 hj
    have he_eq : val e₁ i = val e₁ j := by
      have := hinv2_r _ he1i
      have h2' := hinv2_r _ he1j
      rw [← hci, hcj] at this
      exact this.symm.trans h2'
    exact h1.2.1.1.2 i hi j hj (val e₁ i) he1i (app_val_of_funcOn h1.2.1.1.1 hi)
      (he_eq ▸ app_val_of_funcOn h1.2.1.1.1 hj)⟩
  have hc_bij : BijOn_M c α₁ α₂ := bij_of_inj_surj hc_inj fun y hy => by
    have hey := val_mem_cod h2.2.1.1.1 hy
    obtain ⟨x, hx, hxy⟩ := h1.2.1.2 (val e₂ y) hey
    refine ⟨x, hx, ?_⟩
    rw [hcv x hx, val_eq_of_app h1.2.1.1.1 hx hxy, hinv2_l y hy]
  have hc_iso : ∀ a b : M, Mem a α₁ → Mem b α₁ → (Mem a b ↔ Mem (val c a) (val c b)) := by
    intro a b ha hb
    rw [h1.2.2 a b ha hb, h2.2.2 (val c a) (val c b) (val_mem_cod hc_f ha) (val_mem_cod hc_f hb),
      hcv a ha, hcv b hb, hinv2_r _ (val_mem_cod h1.2.1.1.1 ha), hinv2_r _ (val_mem_cod h1.2.1.1.1 hb)]
  exact (ord_iso_eq hM h1.1 h2.1 hc_bij hc_iso).1

lemma ord_iso_restrict (hM : M ⊨ ZFC) {α S R e β : M}
    (hwo : IsStrictWO hM S R) (hiso : IsOrderIso α S R e) (hβα : Mem β α) :
    ∃ (P f : M), (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z (val e β)) R) ∧
      IsOrderIso β P (binInter hM R (prod hM P P)) f := by
  let w := val e β
  have hwS : Mem w S := val_mem_cod hiso.2.1.1.1 hβα
  obtain ⟨P, hP⟩ := sep_Fm hM (memF (pairT (varT 2) (varT 0)) (varT 1)) ![w, R] S
    (fun z => Mem (pair z w) R)
    (fun z => by
      simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
  let f := binInter hM e (prod hM β P)
  have hf_f : FuncOn f β P := fun t ht => by
    have htα := ord_trans hiso.1 hβα t ht
    have hvtP : Mem (val e t) P := (hP _).mpr ⟨val_mem_cod hiso.2.1.1.1 htα,
      (hiso.2.2 t β htα hβα).mp ht⟩
    refine ⟨val e t, hvtP, (mem_binInter_iff hM e (prod hM β P) _).mpr
      ⟨app_val_of_funcOn hiso.2.1.1.1 htα, (pair_mem_prod_iff hM β P t _).mpr ⟨ht, hvtP⟩⟩,
      fun y hy => (val_eq_of_app hiso.2.1.1.1 htα ((mem_binInter_iff hM e (prod hM β P) _).mp hy).1).symm⟩
  have hf_inj : InjOn_M f β P := ⟨hf_f, fun t₁ ht₁ t₂ ht₂ x hx h1 h2 =>
    hiso.2.1.1.2 t₁ (ord_trans hiso.1 hβα t₁ ht₁) t₂ (ord_trans hiso.1 hβα t₂ ht₂) x
      ((hP x).mp hx).1 ((mem_binInter_iff hM _ _ _).mp h1).1 ((mem_binInter_iff hM _ _ _).mp h2).1⟩
  have hf_bij : BijOn_M f β P := ⟨hf_inj, fun z hz => by
    obtain ⟨hzS, hzw⟩ := (hP z).mp hz
    obtain ⟨t, htα, htz⟩ := hiso.2.1.2 z hzS
    have htβ : Mem t β := (hiso.2.2 t β htα hβα).mpr
      (val_eq_of_app hiso.2.1.1.1 htα htz ▸ hzw)
    exact ⟨t, htβ, (mem_binInter_iff hM e (prod hM β P) _).mpr
      ⟨htz, (pair_mem_prod_iff hM β P t z).mpr ⟨htβ, hz⟩⟩⟩⟩
  have hf_val : ∀ t : M, Mem t β → val f t = val e t := fun t ht => by
    have htα := ord_trans hiso.1 hβα t ht
    have hvtP : Mem (val e t) P := (hP _).mpr ⟨val_mem_cod hiso.2.1.1.1 htα,
      (hiso.2.2 t β htα hβα).mp ht⟩
    exact val_eq_of_app hf_f ht ((mem_binInter_iff hM e (prod hM β P) _).mpr
      ⟨app_val_of_funcOn hiso.2.1.1.1 htα, (pair_mem_prod_iff hM β P t _).mpr ⟨ht, hvtP⟩⟩)
  refine ⟨P, f, hP, ord_mem_isOrd hM hiso.1 hβα, hf_bij, fun t₁ t₂ ht₁ ht₂ => ?_⟩
  rw [hiso.2.2 t₁ t₂ (ord_trans hiso.1 hβα t₁ ht₁) (ord_trans hiso.1 hβα t₂ ht₂),
    mem_binInter_iff, hf_val t₁ ht₁, hf_val t₂ ht₂]
  exact ⟨fun h => ⟨h, (pair_mem_prod_iff hM P P _ _).mpr
      ⟨hf_val t₁ ht₁ ▸ val_mem_cod hf_f ht₁, hf_val t₂ ht₂ ▸ val_mem_cod hf_f ht₂⟩⟩, And.left⟩

/-! ### Formulas for strict well-orders and ordinal isomorphisms -/

private noncomputable def isOrdFm (a : ℕ) : Fm :=
  andF
    (andF
      (allIn (varT a) fun y => allIn (varT a) fun z =>
        orF (orF (eqF (varT y) (varT z)) (memF (varT y) (varT z))) (memF (varT z) (varT y)))
      (allF fun y => impF (subsetF (varT y) (varT a)) (impF (notF (eqF (varT y) empT))
        (exIn (varT y) fun z => allIn (varT y) fun w => notF (memF (varT w) (varT z))))))
    (allIn (varT a) fun y => subsetF (varT y) (varT a))

private noncomputable def isStrictWOFm (s r : ℕ) : Fm :=
  andF
    (allIn (varT r) fun z => exIn (varT s) fun x => exIn (varT s) fun y =>
      eqF (varT z) (pairT (varT x) (varT y)))
    (andF
      (allIn (varT s) fun x => allIn (varT s) fun y =>
        orF (eqF (varT x) (varT y))
          (orF (memF (pairT (varT x) (varT y)) (varT r))
               (memF (pairT (varT y) (varT x)) (varT r))))
      (allIn (powT (varT s)) fun t => impF (notF (eqF (varT t) empT))
        (exIn (varT t) fun m => allIn (varT t) fun w =>
          notF (memF (pairT (varT w) (varT m)) (varT r)))))

private noncomputable def isOrderIsoFm (a s r e : ℕ) : Fm :=
  andF (isOrdFm a)
    (andF
      (andF
        (andF (functionOn (varT e) (varT a) (varT s))
          (allIn (varT a) fun i => allIn (varT a) fun j => allIn (varT s) fun x =>
            impF (andF (app (varT e) (varT i) (varT x)) (app (varT e) (varT j) (varT x)))
              (eqF (varT i) (varT j))))
        (allIn (varT s) fun y => exIn (varT a) fun x => app (varT e) (varT x) (varT y)))
      (allIn (varT a) fun i => allIn (varT a) fun j => allIn (varT s) fun x => allIn (varT s) fun y =>
        impF (andF (app (varT e) (varT i) (varT x)) (app (varT e) (varT j) (varT y)))
          (iffF (memF (varT i) (varT j)) (memF (pairT (varT x) (varT y)) (varT r)))))

lemma realize_isOrdFm {n a : ℕ} (ha : a < n) (xs : Fin n → M) :
    (isOrdFm a n).Realize Empty.elim xs ↔ IsOrd (xs ⟨a, ha⟩) := by
  unfold isOrdFm IsOrd allIn exIn subsetF
  simp [realize_varT_lt ha,
    realize_varT_lt (show a < n + 1 by omega),
    realize_varT_lt (show a < n + 2 by omega),
    realize_varT_lt (show a < n + 3 by omega),
    realize_varT_lt (show n < n + 1 by omega),
    realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    snoc_lt _ _ (show a < n + 1 by omega) ha,
    snoc_lt _ _ (show a < n + 2 by omega) (show a < n + 1 by omega),
    snoc_lt _ _ (show a < n + 3 by omega) (show a < n + 2 by omega),
    snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
    snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
    snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
    snoc_eq, Sub, Mem, emp]

lemma realize_isStrictWOFm (hM : M ⊨ ZFC) {n s r : ℕ} (hs : s < n) (hr : r < n) (xs : Fin n → M) :
    (isStrictWOFm s r n).Realize Empty.elim xs ↔ IsStrictWO hM (xs ⟨s, hs⟩) (xs ⟨r, hr⟩) := by
  unfold isStrictWOFm IsStrictWO allIn exIn
  simp only [realize_andF, realize_allF, realize_exF, realize_impF, realize_notF,
    realize_orF, realize_memF, realize_eqF, realize_pairT, realize_powT, realize_empT,
    realize_varT_lt hs, realize_varT_lt hr,
    realize_varT_lt (show s < n + 1 by omega), realize_varT_lt (show r < n + 1 by omega),
    realize_varT_lt (show s < n + 2 by omega), realize_varT_lt (show r < n + 2 by omega),
    realize_varT_lt (show s < n + 3 by omega), realize_varT_lt (show r < n + 3 by omega),
    realize_varT_lt (show n < n + 1 by omega), realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega), realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    snoc_lt _ _ (show s < n + 1 by omega) hs, snoc_lt _ _ (show r < n + 1 by omega) hr,
    snoc_lt _ _ (show s < n + 2 by omega) (show s < n + 1 by omega),
    snoc_lt _ _ (show r < n + 2 by omega) (show r < n + 1 by omega),
    snoc_lt _ _ (show s < n + 3 by omega) (show s < n + 2 by omega),
    snoc_lt _ _ (show r < n + 3 by omega) (show r < n + 2 by omega),
    snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
    snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
    snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
    snoc_eq, ax_pow hM, mem_prod_iff hM]
  exact and_congr
    (forall_congr' fun z => imp_congr_right fun _ => by
      rw [mem_prod_iff hM]
      exact ⟨fun ⟨x, hx, y, hy, he⟩ => ⟨x, y, hx, hy, he⟩,
        fun ⟨x, y, hx, hy, he⟩ => ⟨x, hx, y, hy, he⟩⟩)
    (and_congr
      (forall_congr' fun x =>
        ⟨fun h hx y hy => h y hx hy, fun h y hx hy => h hx y hy⟩)
      (forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun _ =>
        exists_congr fun m => and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => Iff.rfl))

lemma realize_isOrderIsoFm {n a s r e : ℕ} (ha : a < n) (hs : s < n) (hr : r < n) (he : e < n)
    (xs : Fin n → M) :
    (isOrderIsoFm a s r e n).Realize Empty.elim xs ↔
      IsOrderIso (xs ⟨a, ha⟩) (xs ⟨s, hs⟩) (xs ⟨r, hr⟩) (xs ⟨e, he⟩) := by
  unfold isOrderIsoFm IsOrderIso BijOn_M InjOn_M FuncOn functionOn allIn exIn
  simp only [realize_andF, realize_allF, realize_exF, realize_impF, realize_iffF,
    realize_memF, realize_eqF, realize_app, realize_pairT, realize_isOrdFm ha,
    realize_varT_lt ha, realize_varT_lt hs, realize_varT_lt hr, realize_varT_lt he,
    realize_varT_lt (show a < n + 1 by omega), realize_varT_lt (show s < n + 1 by omega),
    realize_varT_lt (show r < n + 1 by omega), realize_varT_lt (show e < n + 1 by omega),
    realize_varT_lt (show a < n + 2 by omega), realize_varT_lt (show s < n + 2 by omega),
    realize_varT_lt (show r < n + 2 by omega), realize_varT_lt (show e < n + 2 by omega),
    realize_varT_lt (show a < n + 3 by omega), realize_varT_lt (show s < n + 3 by omega),
    realize_varT_lt (show r < n + 3 by omega), realize_varT_lt (show e < n + 3 by omega),
    realize_varT_lt (show a < n + 4 by omega), realize_varT_lt (show s < n + 4 by omega),
    realize_varT_lt (show r < n + 4 by omega), realize_varT_lt (show e < n + 4 by omega),
    realize_varT_lt (show n < n + 1 by omega), realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n < n + 3 by omega), realize_varT_lt (show n < n + 4 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega), realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 4 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega), realize_varT_lt (show n + 2 < n + 4 by omega),
    realize_varT_lt (show n + 3 < n + 4 by omega),
    snoc_lt _ _ (show a < n + 1 by omega) ha, snoc_lt _ _ (show s < n + 1 by omega) hs,
    snoc_lt _ _ (show r < n + 1 by omega) hr, snoc_lt _ _ (show e < n + 1 by omega) he,
    snoc_lt _ _ (show a < n + 2 by omega) (show a < n + 1 by omega),
    snoc_lt _ _ (show s < n + 2 by omega) (show s < n + 1 by omega),
    snoc_lt _ _ (show r < n + 2 by omega) (show r < n + 1 by omega),
    snoc_lt _ _ (show e < n + 2 by omega) (show e < n + 1 by omega),
    snoc_lt _ _ (show a < n + 3 by omega) (show a < n + 2 by omega),
    snoc_lt _ _ (show s < n + 3 by omega) (show s < n + 2 by omega),
    snoc_lt _ _ (show r < n + 3 by omega) (show r < n + 2 by omega),
    snoc_lt _ _ (show e < n + 3 by omega) (show e < n + 2 by omega),
    snoc_lt _ _ (show a < n + 4 by omega) (show a < n + 3 by omega),
    snoc_lt _ _ (show s < n + 4 by omega) (show s < n + 3 by omega),
    snoc_lt _ _ (show r < n + 4 by omega) (show r < n + 3 by omega),
    snoc_lt _ _ (show e < n + 4 by omega) (show e < n + 3 by omega),
    snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
    snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
    snoc_lt _ _ (show n < n + 4 by omega) (show n < n + 3 by omega),
    snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
    snoc_lt _ _ (show n + 1 < n + 4 by omega) (show n + 1 < n + 3 by omega),
    snoc_lt _ _ (show n + 2 < n + 4 by omega) (show n + 2 < n + 3 by omega),
    snoc_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨⟨hf, hinj⟩, hsurj⟩, hiso⟩
    exact ⟨⟨⟨hf, fun i hi j hj x hx h1 h2 => hinj i hi j hj x hx ⟨h1, h2⟩⟩, hsurj⟩,
      fun i j hi hj => hiso i hi j hj (val (xs ⟨e, he⟩) i) (val_mem_cod hf hi)
        (val (xs ⟨e, he⟩) j) (val_mem_cod hf hj)
        ⟨app_val_of_funcOn hf hi, app_val_of_funcOn hf hj⟩⟩
  · rintro ⟨⟨⟨hf, hinj⟩, hsurj⟩, hiso⟩
    exact ⟨⟨⟨hf, fun i hi j hj x hx ⟨h1, h2⟩ => hinj i hi j hj x hx h1 h2⟩, hsurj⟩,
      fun i hi j hj x _ y _ ⟨hix, hjy⟩ => by
        rw [← val_eq_of_app hf hi hix, ← val_eq_of_app hf hj hjy]
        exact hiso i j hi hj⟩

private noncomputable def isInitIsoFm (s r y a : ℕ) : Fm :=
  exF fun p => exF fun r' => exF fun e =>
    andF (allF fun z => iffF (memF (varT z) (varT p))
            (andF (memF (varT z) (varT s)) (memF (pairT (varT z) (varT y)) (varT r))))
      (andF (allF fun z => iffF (memF (varT z) (varT r'))
              (andF (memF (varT z) (varT r))
                (exIn (varT p) fun u => exIn (varT p) fun v => eqF (varT z) (pairT (varT u) (varT v)))))
        (isOrderIsoFm a p r' e))

lemma realize_isInitIsoFm (hM : M ⊨ ZFC) {n s r y a : ℕ}
    (hs : s < n) (hr : r < n) (hy : y < n) (ha : a < n) (xs : Fin n → M) :
    (isInitIsoFm s r y a n).Realize Empty.elim xs ↔
      ∃ P e : M, (∀ z : M, Mem z P ↔ Mem z (xs ⟨s, hs⟩) ∧ Mem (pair z (xs ⟨y, hy⟩)) (xs ⟨r, hr⟩)) ∧
        IsOrderIso (xs ⟨a, ha⟩) P (binInter hM (xs ⟨r, hr⟩) (prod hM P P)) e := by
  unfold isInitIsoFm
  simp only [realize_exF, realize_andF, realize_allF, realize_iffF, realize_memF, realize_eqF,
    realize_pairT, exIn,
    realize_isOrderIsoFm (show a < n + 3 by omega) (show n < n + 3 by omega)
      (show n + 1 < n + 3 by omega) (show n + 2 < n + 3 by omega),
    realize_varT_lt hs, realize_varT_lt hr, realize_varT_lt hy, realize_varT_lt ha,
    realize_varT_lt (show s < n + 4 by omega), realize_varT_lt (show r < n + 4 by omega),
    realize_varT_lt (show y < n + 4 by omega), realize_varT_lt (show n < n + 4 by omega),
    realize_varT_lt (show n + 1 < n + 4 by omega), realize_varT_lt (show n + 3 < n + 4 by omega),
    realize_varT_lt (show n < n + 5 by omega), realize_varT_lt (show n + 4 < n + 5 by omega),
    realize_varT_lt (show n + 3 < n + 5 by omega),
    realize_varT_lt (show n < n + 6 by omega), realize_varT_lt (show n + 3 < n + 6 by omega),
    realize_varT_lt (show n + 4 < n + 6 by omega), realize_varT_lt (show n + 5 < n + 6 by omega),
    snoc_lt _ _ (show s < n + 1 by omega) hs, snoc_lt _ _ (show r < n + 1 by omega) hr,
    snoc_lt _ _ (show y < n + 1 by omega) hy, snoc_lt _ _ (show a < n + 1 by omega) ha,
    snoc_lt _ _ (show s < n + 2 by omega) (show s < n + 1 by omega),
    snoc_lt _ _ (show r < n + 2 by omega) (show r < n + 1 by omega),
    snoc_lt _ _ (show y < n + 2 by omega) (show y < n + 1 by omega),
    snoc_lt _ _ (show a < n + 2 by omega) (show a < n + 1 by omega),
    snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
    snoc_lt _ _ (show s < n + 3 by omega) (show s < n + 2 by omega),
    snoc_lt _ _ (show r < n + 3 by omega) (show r < n + 2 by omega),
    snoc_lt _ _ (show y < n + 3 by omega) (show y < n + 2 by omega),
    snoc_lt _ _ (show a < n + 3 by omega) (show a < n + 2 by omega),
    snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
    snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
    snoc_lt _ _ (show s < n + 4 by omega) (show s < n + 3 by omega),
    snoc_lt _ _ (show r < n + 4 by omega) (show r < n + 3 by omega),
    snoc_lt _ _ (show y < n + 4 by omega) (show y < n + 3 by omega),
    snoc_lt _ _ (show n < n + 4 by omega) (show n < n + 3 by omega),
    snoc_lt _ _ (show n + 1 < n + 4 by omega) (show n + 1 < n + 3 by omega),
    snoc_lt _ _ (show n < n + 5 by omega) (show n < n + 4 by omega),
    snoc_lt _ _ (show n + 3 < n + 5 by omega) (show n + 3 < n + 4 by omega),
    snoc_lt _ _ (show n < n + 6 by omega) (show n < n + 5 by omega),
    snoc_lt _ _ (show n + 3 < n + 6 by omega) (show n + 3 < n + 5 by omega),
    snoc_lt _ _ (show n + 4 < n + 6 by omega) (show n + 4 < n + 5 by omega),
    snoc_eq]
  constructor
  · rintro ⟨p, r', e, hp, hr', hiso⟩
    have hr'_eq : r' = binInter hM (xs ⟨r, hr⟩) (prod hM p p) := ax_ext hM r' _ fun z =>
      (hr' z).trans (by
        rw [mem_binInter_iff, mem_prod_iff]
        exact and_congr_right fun _ => exists_congr fun u => ⟨fun ⟨hu, v, hv, he⟩ => ⟨v, hu, hv, he⟩, fun ⟨v, hu, hv, he⟩ => ⟨hu, v, hv, he⟩⟩)
    exact ⟨p, e, hp, hr'_eq ▸ hiso⟩
  · rintro ⟨p, e, hp, hiso⟩
    exact ⟨p, binInter hM (xs ⟨r, hr⟩) (prod hM p p), e, hp,
      fun z => by
        rw [mem_binInter_iff, mem_prod_iff]
        exact and_congr_right fun _ => exists_congr fun u => ⟨fun ⟨v, hu, hv, he⟩ => ⟨hu, v, hv, he⟩, fun ⟨hu, v, hv, he⟩ => ⟨v, hu, hv, he⟩⟩,
      hiso⟩

/-- Core collapse step: any downward-closed subset I of a strict WO (S, R)
    whose elements all have ordinal-collapsible proper initial segments is itself
    order-isomorphic to an ordinal. -/
lemma collapse_downward (hM : M ⊨ ZFC) {S R I : M}
    (hwo : IsStrictWO hM S R) (hIS : Sub I S)
    (hdown : ∀ y x : M, Mem x I → Mem y S → Mem (pair y x) R → Mem y I)
    (hgood : ∀ y : M, Mem y I →
      ∃ (P α e : M), (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
        IsOrderIso α P (binInter hM R (prod hM P P)) e) :
    ∃ α e : M, IsOrderIso α I (binInter hM R (prod hM I I)) e := by
  let isInitIso (y α : M) : Prop :=
    ∃ P e : M, (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
      IsOrderIso α P (binInter hM R (prod hM P P)) e
  have hlt_ord : ∀ u w α₁ α₂ : M, Mem u I → Mem w I → Mem (pair u w) R →
      isInitIso u α₁ → isInitIso w α₂ → Mem α₁ α₂ := by
    intro u w α₁ α₂ huI hwI huw ⟨pu, eu, hpu, hisou⟩ ⟨pw, ew, hpw, hisow⟩
    have hpu_sub : ∀ z : M, Mem z pu ↔ Mem z pw ∧ Mem (pair z u) R := fun z => by
      rw [hpu, hpw]
      exact ⟨fun ⟨hzS, hzu⟩ => ⟨⟨hzS, strictWO_trans hM hwo hzS (hIS u huI) (hIS w hwI) hzu huw⟩, hzu⟩,
        fun ⟨⟨hzS, _⟩, hzu⟩ => ⟨hzS, hzu⟩⟩
    obtain ⟨α₀, hα₀, heu₀⟩ := hisow.2.1.2 u ((hpw u).mpr ⟨hIS u huI, huw⟩)
    have hα₀_eq : val ew α₀ = u := val_eq_of_app hisow.2.1.1.1 hα₀ heu₀
    obtain ⟨pu', f, hpu', hf_iso⟩ := ord_iso_restrict hM
      (strictWO_restrict hM hwo fun z hz => ((hpw z).mp hz).1) hisow hα₀
    have hpu_eq : pu' = pu := ax_ext hM pu' pu fun z => by
      rw [hpu', hpu_sub, mem_binInter_iff, hα₀_eq]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2, (pair_mem_prod_iff hM pw pw z u).mpr ⟨h1, (hpw u).mpr ⟨hIS u huI, huw⟩⟩⟩⟩
    have hrel_eq : binInter hM (binInter hM R (prod hM pw pw)) (prod hM pu pu) =
        binInter hM R (prod hM pu pu) := ax_ext hM _ _ fun z => by
      rw [mem_binInter_iff, mem_binInter_iff, mem_binInter_iff]
      exact ⟨fun ⟨⟨hr, _⟩, hp⟩ => ⟨hr, hp⟩, fun ⟨hr, hp⟩ => by
        obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM pu pu z).mp hp
        exact ⟨⟨hr, (pair_mem_prod_iff hM pw pw a b).mpr ⟨((hpu_sub a).mp ha).1, ((hpu_sub b).mp hb).1⟩⟩, hp⟩⟩
    have hf_iso' : IsOrderIso α₀ pu (binInter hM R (prod hM pu pu)) f := by
      rw [hpu_eq] at hf_iso
      rwa [hrel_eq] at hf_iso
    exact (ord_iso_unique hM hisou hf_iso') ▸ hα₀
  have huniq : ∀ y : M, Mem y I → ∃! α : M, isInitIso y α := by
    intro y hy
    obtain ⟨p, α, e, hp, hiso⟩ := hgood y hy
    refine ⟨α, ⟨p, e, hp, hiso⟩, fun α' ⟨p', e', hp', hiso'⟩ => ?_⟩
    have hpe : p' = p := ax_ext hM p' p fun z => (hp' z).trans (hp z).symm
    subst hpe
    exact ord_iso_unique hM hiso' hiso
  obtain ⟨β, hβ⟩ := repl_Fm hM (isInitIsoFm 0 1 2 3) ![S, R] I isInitIso
    (fun y α => by
      rw [realize_isInitIsoFm hM (show (0:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega)
        (show (2:ℕ) < 4 by omega) (show (3:ℕ) < 4 by omega)]
      simp only [snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h2 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![S, R] y) α ⟨2, by omega⟩ = y := by
        change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![S, R] y) α (Fin.castSucc (Fin.last 2)) = y
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h2]
      exact Iff.rfl)
    huniq
  have hβ_ord : ∀ a : M, Mem a β → IsOrd a := fun a ha => by
    obtain ⟨_, _, _, _, _, hiso⟩ := (hβ a).mp ha; exact hiso.1
  have hβ_trans : ∀ a z : M, Mem a β → Mem z a → Mem z β := fun a z ha hza => by
    obtain ⟨y, hyI, p, e, hp, hiso⟩ := (hβ a).mp ha
    let w := val e z
    have hwp : Mem w p := val_mem_cod hiso.2.1.1.1 hza
    obtain ⟨hwS, hwy⟩ := (hp w).mp hwp
    have hwI : Mem w I := hdown w y hyI hwS hwy
    obtain ⟨pw, f, hpw, hf_iso⟩ := ord_iso_restrict hM
      (strictWO_restrict hM hwo fun u hu => ((hp u).mp hu).1) hiso hza
    have hpw_eq : ∀ u : M, Mem u pw ↔ Mem u S ∧ Mem (pair u w) R := fun u => by
      rw [hpw, hp, mem_binInter_iff]
      exact ⟨fun ⟨⟨huS, _⟩, huw, _⟩ => ⟨huS, huw⟩,
        fun ⟨huS, huw⟩ => ⟨⟨huS, strictWO_trans hM hwo huS hwS (hIS y hyI) huw hwy⟩, huw,
          (pair_mem_prod_iff hM p p u w).mpr
            ⟨(hp u).mpr ⟨huS, strictWO_trans hM hwo huS hwS (hIS y hyI) huw hwy⟩, hwp⟩⟩⟩
    have hrel_eq : binInter hM (binInter hM R (prod hM p p)) (prod hM pw pw) =
        binInter hM R (prod hM pw pw) := ax_ext hM _ _ fun t => by
      rw [mem_binInter_iff, mem_binInter_iff, mem_binInter_iff]
      exact ⟨fun ⟨⟨hr, _⟩, hpt⟩ => ⟨hr, hpt⟩, fun ⟨hr, hpt⟩ => by
        obtain ⟨u, v, hu, hv, rfl⟩ := (mem_prod_iff hM pw pw t).mp hpt
        exact ⟨⟨hr, (pair_mem_prod_iff hM p p u v).mpr
          ⟨((hpw u).mp hu).1, ((hpw v).mp hv).1⟩⟩, hpt⟩⟩
    exact (hβ z).mpr ⟨w, hwI, pw, f, hpw_eq, hrel_eq ▸ hf_iso⟩
  have hβ_isOrd : IsOrd β :=
    ⟨⟨fun y hy z hz => (ord_trichotomy_all hM (hβ_ord y hy) (hβ_ord z hz)).elim
        (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr),
      fun y hy hne => by
        have hex : ∃ w : M, Mem w y := by
          by_contra h; push Not at h; exact hne ((eq_emp_iff hM y).mpr h)
        obtain ⟨w₀, hw₀⟩ := hex
        let y' := binInter hM y w₀
        by_cases hy'e : y' = emp
        · exact ⟨w₀, hw₀, fun w hwy hww₀ => ax_emptyset hM w (hy'e ▸ (mem_binInter_iff hM y w₀ w).mpr ⟨hwy, hww₀⟩)⟩
        · obtain ⟨m, hm, hmin⟩ := ord_min hM (hβ_ord w₀ (hy w₀ hw₀))
            (fun z hz => ((mem_binInter_iff hM y w₀ z).mp hz).2) hy'e
          obtain ⟨hmy, hmw₀⟩ := (mem_binInter_iff hM y w₀ m).mp hm
          exact ⟨m, hmy, fun w hwy hwm => hmin w ((mem_binInter_iff hM y w₀ w).mpr
            ⟨hwy, ord_trans (hβ_ord w₀ (hy w₀ hw₀)) hmw₀ w hwm⟩) hwm⟩⟩,
     fun a ha z hz => hβ_trans a z ha hz⟩
  obtain ⟨e, he, hev⟩ := mk_fun_of_graph hM β I
    (andF (memF (varT 4) (varT 2)) (isInitIsoFm 0 1 4 3))
    ![S, R, I]
    (fun α y => Mem y I ∧ isInitIso y α)
    (fun α y => by
      simp only [realize_andF, realize_memF,
        realize_isInitIsoFm hM (show (0:ℕ) < 5 by omega) (show (1:ℕ) < 5 by omega)
          (show (4:ℕ) < 5 by omega) (show (3:ℕ) < 5 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega),
        realize_varT_lt (show (2:ℕ) < 5 by omega),
        snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
        snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
        snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hI : ![S, R, I] (2 : Fin 3) = I := rfl
      rw [show (⟨2, _⟩ : Fin 3) = (2 : Fin 3) from rfl, hI]; exact Iff.rfl)
    (fun α hα => by
      obtain ⟨y, hyI, hya⟩ := (hβ α).mp hα
      refine ⟨y, ⟨hyI, hya⟩, fun y' ⟨hy'I, hy'a⟩ => ?_⟩
      rcases hwo.2.1 y y' (hIS y hyI) (hIS y' hy'I) with rfl | h1 | h2
      · rfl
      · exact (not_mem_self hM α (hlt_ord y y' α α hyI hy'I h1 hya hy'a)).elim
      · exact (not_mem_self hM α (hlt_ord y' y α α hy'I hyI h2 hy'a hya)).elim)
    (fun _ _ _ h => h.1)
  have he_f := ((mem_funSpace_iff hM β I e).mp he).2
  have he_inj : InjOn_M e β I := ⟨he_f, fun α₁ hα₁ α₂ hα₂ y _ h1 h2 => by
    have h1' : isInitIso y α₁ := ((val_eq_of_app he_f hα₁ h1).symm ▸ (hev α₁ hα₁).2)
    have h2' : isInitIso y α₂ := ((val_eq_of_app he_f hα₂ h2).symm ▸ (hev α₂ hα₂).2)
    exact (huniq y ((val_eq_of_app he_f hα₁ h1).symm ▸ (hev α₁ hα₁).1)).unique h1' h2'⟩
  have he_bij : BijOn_M e β I := bij_of_inj_surj he_inj fun y hyI => by
    obtain ⟨p, α, ey, hp, hiso⟩ := hgood y hyI
    have hαβ : Mem α β := (hβ α).mpr ⟨y, hyI, p, ey, hp, hiso⟩
    have hy' : isInitIso (val e α) α := (hev α hαβ).2
    have hval_eq : val e α = y := by
      rcases hwo.2.1 (val e α) y (hIS _ (hev α hαβ).1) (hIS y hyI) with heq | h1 | h2
      · exact heq
      · exact (not_mem_self hM α (hlt_ord _ y α α (hev α hαβ).1 hyI h1 hy' ⟨p, ey, hp, hiso⟩)).elim
      · exact (not_mem_self hM α (hlt_ord y _ α α hyI (hev α hαβ).1 h2 ⟨p, ey, hp, hiso⟩ hy')).elim
    exact ⟨α, hαβ, hval_eq⟩
  refine ⟨β, e, hβ_isOrd, he_bij, fun α₁ α₂ hα₁ hα₂ => ?_⟩
  have h1 := hev α₁ hα₁; have h2 := hev α₂ hα₂
  constructor
  · intro hlt
    rcases hwo.2.1 (val e α₁) (val e α₂) (hIS _ h1.1) (hIS _ h2.1) with heq | hr | hr
    · have := he_inj.2 α₁ hα₁ α₂ hα₂ (val e α₁) (val_mem_cod he_f hα₁)
        (app_val_of_funcOn he_f hα₁) (heq ▸ app_val_of_funcOn he_f hα₂)
      exact (not_mem_self hM α₁ (this ▸ hlt)).elim
    · exact (mem_binInter_iff hM R (prod hM I I) _).mpr ⟨hr, (pair_mem_prod_iff hM I I _ _).mpr ⟨h1.1, h2.1⟩⟩
    · exact (not_mem_two_cycle hM α₁ α₂ ⟨hlt, hlt_ord _ _ α₂ α₁ h2.1 h1.1 hr h2.2 h1.2⟩).elim
  · intro hlt
    exact hlt_ord _ _ α₁ α₂ h1.1 h2.1 ((mem_binInter_iff hM R (prod hM I I) _).mp hlt).1 h1.2 h2.2

/-- Every strict well-order is order-isomorphic to an ordinal. -/
theorem wo_has_collapse (hM : M ⊨ ZFC) {S R : M} (hwo : IsStrictWO hM S R) :
    ∃ α e : M, IsOrderIso α S R e := by
  have hall : ∀ y : M, Mem y S →
      ∃ (P α e : M), (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
        IsOrderIso α P (binInter hM R (prod hM P P)) e := by
    obtain ⟨B, hB⟩ := sep_Fm hM
      (notF (exF fun a => isInitIsoFm 0 1 2 a))
      ![S, R] S
      (fun y => ¬ ∃ a : M, ∃ P e : M,
        (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
        IsOrderIso a P (binInter hM R (prod hM P P)) e)
      (fun y => by
        simp only [realize_notF, realize_exF,
          realize_isInitIsoFm hM (show (0:ℕ) < 4 by omega) (show (1:ℕ) < 4 by omega)
            (show (2:ℕ) < 4 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rfl)
    by_cases hBe : B = emp
    · intro y hy
      have hnn : ¬ ¬ ∃ a P e : M, (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
          IsOrderIso a P (binInter hM R (prod hM P P)) e :=
        fun h => ax_emptyset hM y (hBe ▸ (hB y).mpr ⟨hy, h⟩)
      push Not at hnn
      obtain ⟨α, P, e, hp, hiso⟩ := hnn
      exact ⟨P, α, e, hp, hiso⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hwo.2.2 B (fun z hz => ((hB z).mp hz).1) hBe
      obtain ⟨hy₀S, hbad⟩ := (hB y₀).mp hy₀
      obtain ⟨I, hI⟩ := sep_Fm hM (memF (pairT (varT 2) (varT 0)) (varT 1)) ![y₀, R] S
        (fun z => Mem (pair z y₀) R)
        (fun z => by
          simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
            snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
            snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
      have hgoodI : ∀ y : M, Mem y I →
          ∃ P α e : M, (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
            IsOrderIso α P (binInter hM R (prod hM P P)) e := fun y hy => by
        obtain ⟨hyS, hyy₀⟩ := (hI y).mp hy
        have hnn : ¬ ¬ ∃ a P e : M, (∀ z : M, Mem z P ↔ Mem z S ∧ Mem (pair z y) R) ∧
            IsOrderIso a P (binInter hM R (prod hM P P)) e :=
          fun h => hmin y ((hB y).mpr ⟨hyS, h⟩) hyy₀
        push Not at hnn
        obtain ⟨α, P, e, hp, hiso⟩ := hnn
        exact ⟨P, α, e, hp, hiso⟩
      obtain ⟨α, e, hiso⟩ := collapse_downward hM hwo (fun z hz => ((hI z).mp hz).1)
        (fun w x hx hwS hwx => (hI w).mpr ⟨hwS, strictWO_trans hM hwo hwS ((hI x).mp hx).1 hy₀S hwx ((hI x).mp hx).2⟩)
        hgoodI
      exact (hbad ⟨α, I, e, hI, hiso⟩).elim
  obtain ⟨α, e, hiso⟩ := collapse_downward hM hwo (sub_refl S) (fun _ _ _ hyS _ => hyS) hall
  have hrel : binInter hM R (prod hM S S) = R := ax_ext hM _ _ fun z => by
    rw [mem_binInter_iff]; exact ⟨And.left, fun hz => ⟨hz, hwo.1 z hz⟩⟩
  exact ⟨α, e, hrel ▸ hiso⟩

/-- Existence of Hartogs ordinal for every set A in ZFC. -/
theorem hartogs_exists (hM : M ⊨ ZFC) (A : M) : ∃ ωA : M, IsHartogs A ωA := by
  obtain ⟨W, hW⟩ := sep_prod_exists hM (pow A) (pow (prod hM A A))
    (isStrictWOFm 0 1) Fin.elim0
    (fun S R => IsStrictWO hM S R)
    (fun S R => by
      rw [realize_isStrictWOFm hM (show (0:ℕ) < 2 by omega) (show (1:ℕ) < 2 by omega)]
      simp only [snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega)]
      have h0 : Fin.snoc (α := fun _ => M) Fin.elim0 S (0 : Fin 1) = S := Fin.snoc_last (α := fun _ => M) S Fin.elim0
      have h1 : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) Fin.elim0 S) R (1 : Fin 2) = R :=
        Fin.snoc_last (α := fun _ => M) R (Fin.snoc (α := fun _ => M) Fin.elim0 S)
      change IsStrictWO hM (Fin.snoc (α := fun _ => M) Fin.elim0 S (0 : Fin 1))
        (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) Fin.elim0 S) R (1 : Fin 2)) ↔ _
      rw [h0, h1])
  let pairIso (p α : M) : Prop :=
    ∃ S, Mem S (pow A) ∧ ∃ R, Mem R (pow (prod hM A A)) ∧
      ∃ e : M, p = pair S R ∧ IsOrderIso α S R e
  let ψ : Fm := exIn (varT 0) fun S => exIn (varT 1) fun R => exF fun e =>
    andF (eqF (varT 2) (pairT (varT S) (varT R))) (isOrderIsoFm 3 S R e)
  obtain ⟨H, hH⟩ := repl_Fm hM ψ ![pow A, pow (prod hM A A)] W pairIso
    (fun p α => by
      simp only [ψ, pairIso, exIn, realize_exF, realize_andF, realize_eqF, realize_memF,
        realize_pairT,
        realize_isOrderIsoFm (show (3:ℕ) < 7 by omega) (show (4:ℕ) < 7 by omega)
          (show (5:ℕ) < 7 by omega) (show (6:ℕ) < 7 by omega),
        realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
        realize_varT_lt (show (4:ℕ) < 5 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
        realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (4:ℕ) < 7 by omega),
        realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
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
        snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact exists_congr fun S => and_congr_right fun _ => exists_congr fun R => and_congr_right fun _ =>
        exists_congr fun e => Iff.rfl)
    (fun p hp => by
      obtain ⟨S, R, hS, hR, rfl, hwo⟩ := (hW p).mp hp
      obtain ⟨α, e, hiso⟩ := wo_has_collapse hM hwo
      refine ⟨α, ⟨S, hS, R, hR, e, rfl, hiso⟩, fun α' ⟨S', _, R', _, e', he, hiso'⟩ => ?_⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM S R S' R').mp he
      exact ord_iso_unique hM hiso' hiso)
  have hH_ord_mem : ∀ α : M, Mem α H → IsOrd α := fun α hα => by
    obtain ⟨_, _, _, _, _, _, _, _, hiso⟩ := (hH α).mp hα; exact hiso.1
  have hH_trans : ∀ α β : M, Mem α H → Mem β α → Mem β H := fun α β hα hβα => by
    obtain ⟨p, hp, S, hS, R, hR, e, rfl, hiso⟩ := (hH α).mp hα
    obtain ⟨_, _, _, _, heq, hwo⟩ := (hW (pair S R)).mp hp
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp heq
    obtain ⟨P, f, hP, hf_iso⟩ := ord_iso_restrict hM hwo hiso hβα
    have hPS : Sub P S := fun z hz => ((hP z).mp hz).1
    have hP_pow : Mem P (pow A) := (ax_pow hM A P).mpr (sub_trans hPS ((ax_pow hM A S).mp hS))
    let RP := binInter hM R (prod hM P P)
    have hRP_pow : Mem RP (pow (prod hM A A)) := (ax_pow hM _ RP).mpr fun z hz => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (mem_prod_iff hM P P z).mp ((mem_binInter_iff hM _ _ z).mp hz).2
      exact (pair_mem_prod_iff hM A A u v).mpr ⟨(ax_pow hM A P).mp hP_pow u hu, (ax_pow hM A P).mp hP_pow v hv⟩
    exact (hH β).mpr ⟨pair P RP, (hW _).mpr ⟨P, RP, hP_pow, hRP_pow, rfl, strictWO_restrict hM hwo hPS⟩,
      P, hP_pow, RP, hRP_pow, f, rfl, hf_iso⟩
  have hH_isOrd : IsOrd H :=
    ⟨⟨fun y hy z hz => (ord_trichotomy_all hM (hH_ord_mem y hy) (hH_ord_mem z hz)).elim
        (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr),
      fun y hy hne => by
        have hex : ∃ w : M, Mem w y := by
          by_contra h; push Not at h; exact hne ((eq_emp_iff hM y).mpr h)
        obtain ⟨w₀, hw₀⟩ := hex
        let y' := binInter hM y w₀
        by_cases hy'e : y' = emp
        · exact ⟨w₀, hw₀, fun w hwy hww₀ => ax_emptyset hM w (hy'e ▸ (mem_binInter_iff hM y w₀ w).mpr ⟨hwy, hww₀⟩)⟩
        · obtain ⟨m, hm, hmin⟩ := ord_min hM (hH_ord_mem w₀ (hy w₀ hw₀))
            (fun z hz => ((mem_binInter_iff hM y w₀ z).mp hz).2) hy'e
          obtain ⟨hmy, hmw₀⟩ := (mem_binInter_iff hM y w₀ m).mp hm
          exact ⟨m, hmy, fun w hwy hwm => hmin w ((mem_binInter_iff hM y w₀ w).mpr
            ⟨hwy, ord_trans (hH_ord_mem w₀ (hy w₀ hw₀)) hmw₀ w hwm⟩) hwm⟩⟩,
     fun α hα β hβ => hH_trans α β hα hβ⟩
  refine ⟨H, hH_isOrd, ?_, ?_⟩
  · intro ⟨e, he_f, he_inj⟩
    obtain ⟨S, hS⟩ := ran_exists hM e H A he_f
    have hS_sub : Sub S A := fun y hy => by
      obtain ⟨a, ha, hya⟩ := (hS y).mp hy
      exact val_eq_of_app he_f ha hya ▸ val_mem_cod he_f ha
    have hS_pow : Mem S (pow A) := (ax_pow hM A S).mpr hS_sub
    obtain ⟨R, hR⟩ := sep_prod_exists hM S S
      (exIn (varT 0) fun a => exIn (varT 0) fun b =>
        andF (memF (varT a) (varT b))
          (andF (app (varT 1) (varT a) (varT 2)) (app (varT 1) (varT b) (varT 3))))
      ![H, e]
      (fun x y => ∃ a, Mem a H ∧ ∃ b, Mem b H ∧ Mem a b ∧ App e a x ∧ App e b y)
      (fun x y => by
        simp only [exIn, realize_exF, realize_andF, realize_memF, realize_app,
          realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
          realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
          realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
          realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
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
          snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rfl)
    have hR_pow : Mem R (pow (prod hM A A)) := (ax_pow hM _ R).mpr fun z hz => by
      obtain ⟨x, y, hx, hy, rfl, _⟩ := (hR z).mp hz
      exact (pair_mem_prod_iff hM A A x y).mpr ⟨hS_sub x hx, hS_sub y hy⟩
    let f := binInter hM e (prod hM H S)
    have hf_f : FuncOn f H S := fun a ha =>
      ⟨val e a, (hS _).mpr ⟨a, ha, app_val_of_funcOn he_f ha⟩,
       (mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn he_f ha,
         (pair_mem_prod_iff hM H S a _).mpr ⟨ha, (hS _).mpr ⟨a, ha, app_val_of_funcOn he_f ha⟩⟩⟩,
       fun y hy => (val_eq_of_app he_f ha ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩
    have hf_bij : BijOn_M f H S :=
      ⟨⟨hf_f, fun a ha b hb x hx h1 h2 => he_inj a ha b hb x (hS_sub x hx)
        ((mem_binInter_iff hM _ _ _).mp h1).1 ((mem_binInter_iff hM _ _ _).mp h2).1⟩,
       fun y hy => by
         obtain ⟨a, ha, hya⟩ := (hS y).mp hy
         exact ⟨a, ha, (mem_binInter_iff hM _ _ _).mpr
           ⟨hya, (pair_mem_prod_iff hM H S a y).mpr ⟨ha, hy⟩⟩⟩⟩
    have hf_val : ∀ a : M, Mem a H → val f a = val e a := fun a ha =>
      val_eq_of_app hf_f ha ((mem_binInter_iff hM _ _ _).mpr
        ⟨app_val_of_funcOn he_f ha, (pair_mem_prod_iff hM H S a _).mpr ⟨ha, (hS _).mpr ⟨a, ha, app_val_of_funcOn he_f ha⟩⟩⟩)
    have hR_iff : ∀ a b : M, Mem a H → Mem b H → (Mem a b ↔ Mem (pair (val f a) (val f b)) R) := by
      intro a b ha hb
      rw [hf_val a ha, hf_val b hb, hR]
      constructor
      · intro hab
        exact ⟨val e a, val e b, (hS _).mpr ⟨a, ha, app_val_of_funcOn he_f ha⟩,
          (hS _).mpr ⟨b, hb, app_val_of_funcOn he_f hb⟩, rfl,
          a, ha, b, hb, hab, app_val_of_funcOn he_f ha, app_val_of_funcOn he_f hb⟩
      · rintro ⟨_, _, _, _, heq, a', ha', b', hb', hab, h1, h2⟩
        obtain ⟨hx, hy⟩ := (ax_pair_inj hM _ _ _ _).mp heq
        have hae := he_inj a ha a' ha' (val e a) (val_mem_cod he_f ha) (app_val_of_funcOn he_f ha) (hx ▸ h1)
        have hbe := he_inj b hb b' hb' (val e b) (val_mem_cod he_f hb) (app_val_of_funcOn he_f hb) (hy ▸ h2)
        exact hae ▸ hbe ▸ hab
    have hwo : IsStrictWO hM S R :=
      ⟨fun z hz => by obtain ⟨x, y, hx, hy, rfl, _⟩ := (hR z).mp hz; exact (pair_mem_prod_iff hM S S x y).mpr ⟨hx, hy⟩,
       fun x y hx hy => by
         obtain ⟨a, ha, hxa⟩ := (hS x).mp hx
         obtain ⟨b, hb, hyb⟩ := (hS y).mp hy
         rw [← val_eq_of_app he_f ha hxa, ← val_eq_of_app he_f hb hyb]
         rcases ord_trichotomy hH_isOrd ha hb with rfl | h | h
         · exact Or.inl rfl
         · exact Or.inr (Or.inl (by have h' := (hR_iff a b ha hb).mp h; rwa [hf_val a ha, hf_val b hb] at h'))
         · exact Or.inr (Or.inr (by have h' := (hR_iff b a hb ha).mp h; rwa [hf_val b hb, hf_val a ha] at h')),
       fun T hTS hTne => by
         obtain ⟨U, hU⟩ := preimage_exists hM f H S T hf_f
         have hUne : U ≠ emp := by
           have hex : ∃ y : M, Mem y T := by
             by_contra h; push Not at h; exact hTne ((eq_emp_iff hM T).mpr h)
           obtain ⟨y, hy⟩ := hex
           obtain ⟨a, ha, hay⟩ := hf_bij.2 y (hTS y hy)
           exact fun h => ax_emptyset hM a (h ▸ (hU a).mpr ⟨ha, (val_eq_of_app hf_f ha hay).symm ▸ hy⟩)
         obtain ⟨m, hm, hmin⟩ := ord_min hM hH_isOrd (fun z hz => ((hU z).mp hz).1) hUne
         obtain ⟨hmH, hmT⟩ := (hU m).mp hm
         refine ⟨val f m, hmT, fun w hw hlt => ?_⟩
         obtain ⟨a, ha, haw⟩ := hf_bij.2 w (hTS w hw)
         have hwa : val f a = w := val_eq_of_app hf_f ha haw
         have ham : Mem a m := (hR_iff a m ha hmH).mpr (hwa.symm ▸ hlt)
         exact hmin a ((hU a).mpr ⟨ha, hwa.symm ▸ hw⟩) ham⟩
    exact not_mem_self hM H ((hH H).mpr ⟨pair S R, (hW _).mpr ⟨S, R, hS_pow, hR_pow, rfl, hwo⟩,
      S, hS_pow, R, hR_pow, f, rfl, hH_isOrd, hf_bij, hR_iff⟩)
  · intro α hα
    obtain ⟨_, _, S, hS, _, _, e, _, _, he_bij, _⟩ := (hH α).mp hα
    exact inj_trans he_bij.1 (injects_of_sub hM ((ax_pow hM A S).mp hS)).choose_spec hM

/-! ### Pairing on om and countability closure -/

theorem om_prod_self_inj_ZFC (hM : M ⊨ ZFC) : Injects (prod hM om om) om := by
  obtain ⟨ωO, hωO⟩ := hartogs_exists hM (prod hM om om)
  exact om_prod_self_inj hM ωO hωO

lemma one_M_eq_succ_emp (hM : M ⊨ ZFC) : (one_M : M) = succ hM emp :=
  ax_ext hM _ _ fun z => by
    rw [mem_one_iff hM, mem_succ_iff hM]
    exact ⟨Or.inr, fun h => h.elim (fun h' => (ax_emptyset hM z h').elim) id⟩

lemma countable_two (hM : M ⊨ ZFC) : Countable_M (two_M hM) :=
  injects_of_sub hM fun z hz => by
    rcases (mem_two_iff hM z).mp hz with rfl | rfl
    · exact om_zero hM
    · rw [one_M_eq_succ_emp hM]; exact om_succ_mem hM (om_zero hM)

lemma countable_prod (hM : M ⊨ ZFC) {A B : M} (hA : Countable_M A) (hB : Countable_M B) :
    Countable_M (prod hM A B) := by
  obtain ⟨fa, hfa_f, hfa_i⟩ := hA
  obtain ⟨fb, hfb_f, hfb_i⟩ := hB
  let φ : Fm := exF fun a => exF fun b => exF fun x => exF fun y =>
    andF (eqF (varT 2) (pairT (varT a) (varT b)))
      (andF (eqF (varT 3) (pairT (varT x) (varT y)))
        (andF (app (varT 0) (varT a) (varT x)) (app (varT 1) (varT b) (varT y))))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (prod hM A B) (prod hM om om) φ ![fa, fb]
    (fun p q => ∃ a b x y : M, p = pair a b ∧ q = pair x y ∧ App fa a x ∧ App fb b y)
    (fun p q => by
      simp [φ,
        show (0:ℕ) < 8 by omega, show (1:ℕ) < 8 by omega, show (2:ℕ) < 8 by omega,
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
        snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
        snoc_eq])
    (fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_prod_iff hM A B p).mp hp
      refine ⟨pair (val fa a) (val fb b),
        ⟨a, b, val fa a, val fb b, rfl, rfl, app_val_of_funcOn hfa_f ha, app_val_of_funcOn hfb_f hb⟩, ?_⟩
      rintro q ⟨a', b', x, y, hp', rfl, hx, hy⟩
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a b a' b').mp hp'
      rw [val_eq_of_app hfa_f ha hx, val_eq_of_app hfb_f hb hy])
    (fun p q hp ⟨a, b, x, y, hp', hq', hx, hy⟩ => by
      obtain ⟨a0, b0, ha, hb, rfl⟩ := (mem_prod_iff hM A B p).mp hp
      obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a0 b0 a b).mp hp'
      rw [hq']; exact (pair_mem_prod_iff hM om om x y).mpr
        ⟨val_eq_of_app hfa_f ha hx ▸ val_mem_cod hfa_f ha,
         val_eq_of_app hfb_f hb hy ▸ val_mem_cod hfb_f hb⟩)
  have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
  have hg_inj : InjOn_M g (prod hM A B) (prod hM om om) := ⟨hgf, fun p hp q hq z _ hpz hqz => by
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (mem_prod_iff hM A B p).mp hp
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (mem_prod_iff hM A B q).mp hq
    obtain ⟨a1', b1', x1, y1, he1, hq1, hx1, hy1⟩ := hgv (pair a1 b1) hp
    obtain ⟨a2', b2', x2, y2, he2, hq2, hx2, hy2⟩ := hgv (pair a2 b2) hq
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a1 b1 a1' b1').mp he1
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM a2 b2 a2' b2').mp he2
    have hzeq := hq1.symm.trans (((val_eq_of_app hgf hp hpz).trans (val_eq_of_app hgf hq hqz).symm).trans hq2)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM x1 y1 x2 y2).mp hzeq
    have haeq := hfa_i a1 ha1 a2 ha2 x1 (val_eq_of_app hfa_f ha1 hx1 ▸ val_mem_cod hfa_f ha1) hx1 hx2
    have hbeq := hfb_i b1 hb1 b2 hb2 y1 (val_eq_of_app hfb_f hb1 hy1 ▸ val_mem_cod hfb_f hb1) hy1 hy2
    rw [haeq, hbeq]⟩
  exact inj_trans hg_inj (om_prod_self_inj_ZFC hM).choose_spec hM

lemma countable_sum (hM : M ⊨ ZFC) {A B : M} (hA : Countable_M A) (hB : Countable_M B) :
    Countable_M (sum_M hM A B) := by
  obtain ⟨fa, hfa_f, hfa_i⟩ := hA
  obtain ⟨fb, hfb_f, hfb_i⟩ := hB
  let φ : Fm := exF fun t => exF fun a => exF fun x =>
    andF (eqF (varT 2) (pairT (varT t) (varT a)))
      (andF (eqF (varT 3) (pairT (varT t) (varT x)))
        (orF (andF (eqF (varT t) empT) (app (varT 0) (varT a) (varT x)))
             (andF (notF (eqF (varT t) empT)) (app (varT 1) (varT a) (varT x)))))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (sum_M hM A B) (prod hM (two_M hM) om) φ ![fa, fb]
    (fun p q => ∃ t a x : M, p = pair t a ∧ q = pair t x ∧
      ((t = emp ∧ App fa a x) ∨ (t ≠ emp ∧ App fb a x)))
    (fun p q => by
      simp [φ,
        show (0:ℕ) < 7 by omega, show (1:ℕ) < 7 by omega, show (2:ℕ) < 7 by omega,
        show (3:ℕ) < 7 by omega, show (4:ℕ) < 7 by omega, show (5:ℕ) < 7 by omega,
        show (6:ℕ) < 7 by omega,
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
        snoc_eq])
    (fun p hp => by
      rcases (mem_sum_iff hM A B p).mp hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨pair emp (val fa a), ⟨emp, a, val fa a, rfl, rfl, Or.inl ⟨rfl, app_val_of_funcOn hfa_f ha⟩⟩, ?_⟩
        rintro q ⟨t, a', x, he, rfl, ⟨_, hx⟩ | ⟨hne, _⟩⟩
        · obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM emp a t a').mp he; rw [val_eq_of_app hfa_f ha hx]
        · obtain ⟨rfl, _⟩ := (ax_pair_inj hM emp a t a').mp he; exact (hne rfl).elim
      · have h1ne : (one_M : M) ≠ emp := one_ne_emp hM
        refine ⟨pair one_M (val fb b), ⟨one_M, b, val fb b, rfl, rfl, Or.inr ⟨h1ne, app_val_of_funcOn hfb_f hb⟩⟩, ?_⟩
        rintro q ⟨t, a', x, he, rfl, ⟨he0, _⟩ | ⟨_, hx⟩⟩
        · obtain ⟨rfl, _⟩ := (ax_pair_inj hM _ b t a').mp he; exact (h1ne he0).elim
        · obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ b t a').mp he; rw [val_eq_of_app hfb_f hb hx])
    (fun p q hp ⟨t, a, x, hp', hq', hc⟩ => by
      rw [hq']
      rcases (mem_sum_iff hM A B p).mp hp with ⟨a0, ha, rfl⟩ | ⟨b0, hb, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM emp a0 t a).mp hp'
        rcases hc with ⟨_, hx⟩ | ⟨hne, _⟩
        · exact (pair_mem_prod_iff hM (two_M hM) om emp x).mpr
            ⟨(mem_two_iff hM emp).mpr (Or.inl rfl), val_eq_of_app hfa_f ha hx ▸ val_mem_cod hfa_f ha⟩
        · exact (hne rfl).elim
      · obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM one_M b0 t a).mp hp'
        rcases hc with ⟨he0, _⟩ | ⟨_, hx⟩
        · exact (one_ne_emp hM he0).elim
        · exact (pair_mem_prod_iff hM (two_M hM) om one_M x).mpr
            ⟨(mem_two_iff hM one_M).mpr (Or.inr rfl), val_eq_of_app hfb_f hb hx ▸ val_mem_cod hfb_f hb⟩)
  have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
  have hg_inj : InjOn_M g (sum_M hM A B) (prod hM (two_M hM) om) := ⟨hgf, fun p hp q hq z _ hpz hqz => by
    obtain ⟨t1, a1, x1, rfl, hq1, hc1⟩ := hgv p hp
    obtain ⟨t2, a2, x2, rfl, hq2, hc2⟩ := hgv q hq
    have hze := hq1.symm.trans (((val_eq_of_app hgf hp hpz).trans (val_eq_of_app hgf hq hqz).symm).trans hq2)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM t1 x1 t2 x2).mp hze
    rcases hc1 with ⟨rfl, hx1⟩ | ⟨hne1, hx1⟩ <;> rcases hc2 with ⟨ht2, hx2⟩ | ⟨hne2, hx2⟩
    · rcases (mem_sum_iff hM A B (pair emp a1)).mp hp with ⟨_, ha1, he1⟩ | ⟨_, _, he1⟩
      · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he1
        rcases (mem_sum_iff hM A B (pair emp a2)).mp hq with ⟨_, ha2, he2⟩ | ⟨_, _, he2⟩
        · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he2
          rw [hfa_i a1 ha1 a2 ha2 x1 (val_eq_of_app hfa_f ha1 hx1 ▸ val_mem_cod hfa_f ha1) hx1 hx2]
        · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he2).1.symm).elim
      · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp he1).1.symm).elim
    · exact (hne2 rfl).elim
    · exact (hne1 ht2).elim
    · rcases (mem_sum_iff hM A B (pair t1 a1)).mp hp with ⟨_, _, he1⟩ | ⟨_, hb1, he1⟩
      · exact (hne1 ((ax_pair_inj hM _ _ _ _).mp he1).1).elim
      · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he1
        rcases (mem_sum_iff hM A B (pair t1 a2)).mp hq with ⟨_, _, he2⟩ | ⟨_, hb2, he2⟩
        · exact (hne1 ((ax_pair_inj hM _ _ _ _).mp he2).1).elim
        · obtain ⟨_, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he2
          rw [hfb_i a1 hb1 a2 hb2 x1 (val_eq_of_app hfb_f hb1 hx1 ▸ val_mem_cod hfb_f hb1) hx1 hx2]⟩
  exact countable_of_inj hM ⟨g, hg_inj⟩ (countable_prod hM (countable_two hM) (countable_om hM))

lemma countable_binUnion (hM : M ⊨ ZFC) {A B : M} (hA : Countable_M A) (hB : Countable_M B) :
    Countable_M (binUnion hM A B) := by
  let φ : Fm := orF (andF (memF (varT 2) (varT 0)) (eqF (varT 3) (pairT empT (varT 2))))
    (andF (notF (memF (varT 2) (varT 0))) (eqF (varT 3) (pairT (varT 1) (varT 2))))
  obtain ⟨g, hg, hgv⟩ := mk_fun_of_graph hM (binUnion hM A B) (sum_M hM A B) φ ![A, one_M]
    (fun x q => (Mem x A ∧ q = pair emp x) ∨ (¬ Mem x A ∧ q = pair one_M x))
    (fun x q => by
      simp [φ, show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega), snoc_eq])
    (fun x _ => by
      by_cases hx : Mem x A
      · exact ⟨pair emp x, Or.inl ⟨hx, rfl⟩, fun q h => h.elim And.right fun ⟨hn, _⟩ => (hn hx).elim⟩
      · exact ⟨pair one_M x, Or.inr ⟨hx, rfl⟩, fun q h => h.elim (fun ⟨ha, _⟩ => (hx ha).elim) And.right⟩)
    (fun x q hx h => by
      rcases h with ⟨ha, rfl⟩ | ⟨hna, rfl⟩
      · exact (mem_sum_iff hM A B _).mpr (Or.inl ⟨x, ha, rfl⟩)
      · exact (mem_sum_iff hM A B _).mpr (Or.inr ⟨x, ((mem_binUnion_iff hM A B x).mp hx).resolve_left hna, rfl⟩))
  have hgf := ((mem_funSpace_iff hM _ _ g).mp hg).2
  have hg_inj : InjOn_M g (binUnion hM A B) (sum_M hM A B) := ⟨hgf, fun x hx y hy z _ hxz hyz => by
    have h1 := hgv x hx; have h2 := hgv y hy
    have hz1 := val_eq_of_app hgf hx hxz; have hz2 := val_eq_of_app hgf hy hyz
    rcases h1 with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> rcases h2 with ⟨_, hq2⟩ | ⟨_, hq2⟩
    · exact ((ax_pair_inj hM _ _ _ _).mp (hq1.symm.trans (hz1.trans (hz2.symm.trans hq2)))).2
    · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp (hq1.symm.trans (hz1.trans (hz2.symm.trans hq2)))).1.symm).elim
    · exact (one_ne_emp hM ((ax_pair_inj hM _ _ _ _).mp (hq1.symm.trans (hz1.trans (hz2.symm.trans hq2)))).1).elim
    · exact ((ax_pair_inj hM _ _ _ _).mp (hq1.symm.trans (hz1.trans (hz2.symm.trans hq2)))).2⟩
  exact countable_of_inj hM ⟨g, hg_inj⟩ (countable_sum hM hA hB)

/-- Countable union of countable sets indexed by a countable set I. -/
theorem countable_iUnion (hM : M ⊨ ZFC) {I F f U : M}
    (hI : Countable_M I) (hf : FuncOn f I F)
    (hU : ∀ z : M, Mem z U ↔ ∃ i : M, Mem i I ∧ Mem z (val f i))
    (hc : ∀ i : M, Mem i I → Countable_M (val f i)) :
    Countable_M U := by
  obtain ⟨gi, hgi_f, hgi_i⟩ := hI
  let allInj := pow (prod hM U om)
  obtain ⟨ch, hch, hch_spec⟩ := choice_fn hM allInj
  have hch_f := ((mem_funSpace_iff hM _ _ ch).mp hch).2
  let isInjFm : Fm := allF fun g => iffF (memF (varT g) (varT 3))
    (andF (memF (varT g) (varT 1)) (exF fun y => andF (app (varT 0) (varT 2) (varT y))
      (andF (functionOn (varT g) (varT y) omT)
        (allIn (varT y) fun a => allIn (varT y) fun b => allIn omT fun k =>
          impF (andF (app (varT g) (varT a) (varT k)) (app (varT g) (varT b) (varT k)))
            (eqF (varT a) (varT b))))))
  let isInjSet (i S : M) : Prop :=
    ∀ g : M, Mem g S ↔ Mem g allInj ∧ ∃ y : M, App f i y ∧ InjOn_M g y om
  have hS_real : ∀ i S : M, (isInjFm 4).Realize Empty.elim (Fin.snoc (Fin.snoc ![f, allInj] i) S) ↔
      isInjSet i S := by
    intro i S
    unfold isInjFm isInjSet functionOn allIn exIn InjOn_M FuncOn
    simp only [realize_allF, realize_iffF, realize_memF, realize_andF, realize_exF,
      realize_impF, realize_eqF, realize_app, realize_omT,
      realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
      realize_varT_lt (show (3:ℕ) < 5 by omega), realize_varT_lt (show (4:ℕ) < 5 by omega),
      realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (2:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
      realize_varT_lt (show (6:ℕ) < 7 by omega),
      realize_varT_lt (show (4:ℕ) < 8 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
      realize_varT_lt (show (6:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 8 by omega),
      realize_varT_lt (show (4:ℕ) < 9 by omega), realize_varT_lt (show (5:ℕ) < 9 by omega),
      realize_varT_lt (show (6:ℕ) < 9 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
      realize_varT_lt (show (8:ℕ) < 9 by omega),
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
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
      snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    refine forall_congr' fun g => iff_congr Iff.rfl (and_congr_right fun _ => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun b => imp_congr_right fun _ =>
      forall_congr' fun k => imp_congr_right fun _ =>
      ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩)
  have hS_ex : ∀ i : M, Mem i I → ∃! S : M, isInjSet i S := fun i hi => by
    obtain ⟨S, hS⟩ := sep_Fm hM
      (exF fun y => andF (app (varT 0) (varT 1) (varT y))
        (andF (functionOn (varT 2) (varT y) omT)
          (allIn (varT y) fun a => allIn (varT y) fun b => allIn omT fun k =>
            impF (andF (app (varT 2) (varT a) (varT k)) (app (varT 2) (varT b) (varT k)))
              (eqF (varT a) (varT b)))))
      ![f, i] allInj (fun g => ∃ y : M, App f i y ∧ InjOn_M g y om)
      (fun g => by
        unfold functionOn allIn exIn InjOn_M FuncOn
        simp only [realize_exF, realize_andF, realize_app, realize_allF, realize_impF,
          realize_memF, realize_eqF, realize_omT,
          realize_varT_lt (show (0:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 4 by omega),
          realize_varT_lt (show (2:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 4 by omega),
          realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
          realize_varT_lt (show (4:ℕ) < 5 by omega),
          realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
          realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
          realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
          realize_varT_lt (show (4:ℕ) < 7 by omega), realize_varT_lt (show (5:ℕ) < 7 by omega),
          realize_varT_lt (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
          snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
          snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
          snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
          snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
          snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        exact exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun b => imp_congr_right fun _ =>
          forall_congr' fun k => imp_congr_right fun _ =>
          ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩)
    exact ⟨S, hS, fun S' hS' => ax_ext hM S' S fun g => (hS' g).trans (hS g).symm⟩
  obtain ⟨Sfam, hSfam, hSfam_v⟩ := mk_fun_of_graph hM I (pow allInj) isInjFm ![f, allInj]
    isInjSet hS_real hS_ex
    (fun _ S _ hS => (ax_pow hM allInj S).mpr fun g hg => ((hS g).mp hg).1)
  have hSfam_f := ((mem_funSpace_iff hM _ _ Sfam).mp hSfam).2
  -- Define chosen injection e_i := val ch (val Sfam i) for each i ∈ I.
  have he_spec : ∀ i : M, Mem i I → InjOn_M (val ch (val Sfam i)) (val f i) om := fun i hi => by
    have hSi_mem : Mem (val Sfam i) (pow allInj) := val_mem_cod hSfam_f hi
    have hSi_ne : val Sfam i ≠ emp := by
      obtain ⟨e, he_f, he_inj⟩ := hc i hi
      let e' := binInter hM e (prod hM (val f i) om)
      have he'_sub : Mem e' allInj := (ax_pow hM _ e').mpr fun z hz => by
        obtain ⟨a, k, ha, hk, rfl⟩ := (mem_prod_iff hM (val f i) om z).mp ((mem_binInter_iff hM _ _ z).mp hz).2
        exact (pair_mem_prod_iff hM U om a k).mpr ⟨(hU a).mpr ⟨i, hi, ha⟩, hk⟩
      have he'_inj : InjOn_M e' (val f i) om :=
        ⟨fun a ha => ⟨val e a, val_mem_cod he_f ha,
           (mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn he_f ha,
             (pair_mem_prod_iff hM _ om a _).mpr ⟨ha, val_mem_cod he_f ha⟩⟩,
           fun y hy => (val_eq_of_app he_f ha ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩,
         fun a ha b hb k hk h1 h2 => he_inj a ha b hb k hk
           ((mem_binInter_iff hM _ _ _).mp h1).1 ((mem_binInter_iff hM _ _ _).mp h2).1⟩
      exact fun h => ax_emptyset hM e' (h ▸ (hSfam_v i hi e').mpr
        ⟨he'_sub, val f i, app_val_of_funcOn hf hi, he'_inj⟩)
    obtain ⟨_, y, hay, hinj⟩ := (hSfam_v i hi _).mp (hch_spec _ hSi_mem hSi_ne)
    rwa [← val_eq_of_app hf hi hay] at hinj
  -- Build explicit formula lemma for hasIdx: ∃ i ∈ I, App gi i m ∧ ∃ y, App f i y ∧ Mem x y.
  let hasIdxFm (xi mi : ℕ) : Fm :=
    exIn (varT 0) fun i => andF (app (varT 2) (varT i) (varT mi))
      (exF fun y => andF (app (varT 1) (varT i) (varT y)) (memF (varT xi) (varT y)))
  have hreal_idx : ∀ (k : ℕ) (xi mi : ℕ) (hxi : xi < k) (hmi : mi < k)
      (h0 : 0 < k) (h1 : 1 < k) (h2 : 2 < k) (xs : Fin k → M),
      (hasIdxFm xi mi k).Realize Empty.elim xs ↔
      ∃ i : M, Mem i (xs ⟨0, h0⟩) ∧ App (xs ⟨2, h2⟩) i (xs ⟨mi, hmi⟩) ∧
        ∃ y : M, App (xs ⟨1, h1⟩) i y ∧ Mem (xs ⟨xi, hxi⟩) y := by
    intro k xi mi hxi hmi h0 h1 h2 xs
    unfold hasIdxFm exIn
    simp only [realize_exF, realize_andF, realize_memF, realize_app,
      realize_varT_lt h0, realize_varT_lt h1, realize_varT_lt h2,
      realize_varT_lt hxi, realize_varT_lt hmi,
      realize_varT_lt (show 0 < k + 1 by omega), realize_varT_lt (show 1 < k + 1 by omega),
      realize_varT_lt (show 2 < k + 1 by omega), realize_varT_lt (show xi < k + 1 by omega),
      realize_varT_lt (show mi < k + 1 by omega), realize_varT_lt (show k < k + 1 by omega),
      realize_varT_lt (show 1 < k + 2 by omega), realize_varT_lt (show xi < k + 2 by omega),
      realize_varT_lt (show k < k + 2 by omega), realize_varT_lt (show k + 1 < k + 2 by omega),
      snoc_lt _ _ (show 0 < k + 1 by omega) h0, snoc_lt _ _ (show 1 < k + 1 by omega) h1,
      snoc_lt _ _ (show 2 < k + 1 by omega) h2, snoc_lt _ _ (show xi < k + 1 by omega) hxi,
      snoc_lt _ _ (show mi < k + 1 by omega) hmi,
      snoc_lt _ _ (show 1 < k + 2 by omega) (show 1 < k + 1 by omega),
      snoc_lt _ _ (show xi < k + 2 by omega) (show xi < k + 1 by omega),
      snoc_lt _ _ (show k < k + 2 by omega) (show k < k + 1 by omega), snoc_eq]
  let hasIdx (x m : M) : Prop := ∃ i : M, Mem i I ∧ App gi i m ∧ ∃ y : M, App f i y ∧ Mem x y
  let isMinIdx (x m : M) : Prop := Mem m om ∧ hasIdx x m ∧ ∀ m' : M, Mem m' m → ¬ hasIdx x m'
  let φ : Fm := exIn omT fun m => andF (hasIdxFm 5 m)
    (andF (allIn (varT m) fun m' => notF (hasIdxFm 5 m'))
      (exIn (varT 0) fun i => andF (app (varT 2) (varT i) (varT m))
        (exF fun si => andF (app (varT 3) (varT i) (varT si))
          (exF fun ei => andF (app (varT 4) (varT si) (varT ei))
            (exIn omT fun k => andF (app (varT ei) (varT 5) (varT k))
              (eqF (varT 6) (pairT (varT m) (varT k))))))))
  obtain ⟨h, hh, hhv⟩ := mk_fun_of_graph hM U (prod hM om om) φ ![I, f, gi, Sfam, ch]
    (fun x q => ∃ m : M, isMinIdx x m ∧ ∃ i : M, Mem i I ∧ App gi i m ∧
      ∃ k : M, Mem k om ∧ App (val ch (val Sfam i)) x k ∧ q = pair m k)
    (fun x q => by
      simp only [φ, isMinIdx, exIn, allIn, realize_exF, realize_andF, realize_allF,
        realize_impF, realize_notF, realize_memF, realize_eqF, realize_omT, realize_app, realize_pairT,
        hreal_idx 8 5 7 (by omega) (by omega) (by omega) (by omega) (by omega),
        hreal_idx 9 5 8 (by omega) (by omega) (by omega) (by omega) (by omega),
        realize_varT_lt (show (0:ℕ) < 12 by omega), realize_varT_lt (show (2:ℕ) < 12 by omega),
        realize_varT_lt (show (3:ℕ) < 12 by omega), realize_varT_lt (show (4:ℕ) < 12 by omega),
        realize_varT_lt (show (5:ℕ) < 12 by omega), realize_varT_lt (show (6:ℕ) < 12 by omega),
        realize_varT_lt (show (7:ℕ) < 12 by omega), realize_varT_lt (show (8:ℕ) < 12 by omega),
        realize_varT_lt (show (9:ℕ) < 12 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
        realize_varT_lt (show (11:ℕ) < 12 by omega),
        realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
        realize_varT_lt (show (8:ℕ) < 9 by omega),
        realize_varT_lt (show (0:ℕ) < 9 by omega), realize_varT_lt (show (2:ℕ) < 9 by omega),
        realize_varT_lt (show (7:ℕ) < 10 by omega), realize_varT_lt (show (3:ℕ) < 10 by omega),
        realize_varT_lt (show (8:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 10 by omega),
        realize_varT_lt (show (4:ℕ) < 11 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
        realize_varT_lt (show (10:ℕ) < 11 by omega),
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
        snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
        snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
        snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
        snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
        snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
        snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
        snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
        snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
        snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
        snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
        snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
        snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
        snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
        snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
        snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
        snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
        snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
        snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
        snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
        snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
        snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
        snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
        snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
        snoc_lt _ _ (show (4:ℕ) < 12 by omega) (show (4:ℕ) < 11 by omega),
        snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
        snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
        snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
        snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
        snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
        snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
        snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hps0 : ![I, f, gi, Sfam, ch] ⟨0, by omega⟩ = I := rfl
      have hps1 : ![I, f, gi, Sfam, ch] ⟨1, by omega⟩ = f := rfl
      have hps2 : ![I, f, gi, Sfam, ch] ⟨2, by omega⟩ = gi := rfl
      have hps3 : ![I, f, gi, Sfam, ch] ⟨3, by omega⟩ = Sfam := rfl
      have hps4 : ![I, f, gi, Sfam, ch] ⟨4, by omega⟩ = ch := rfl
      simp only [hps0, hps1, hps2, hps3, hps4]
      refine exists_congr fun m => ?_
      constructor
      · rintro ⟨hm, h1, h2, i, hi, him, si, hsi, ei, hei, k, hk, hkx, hq⟩
        have hSi_dom : Mem (val Sfam i) (sdiff hM (pow allInj) (sing hM emp)) := by
          have hSi_mem := val_mem_cod hSfam_f hi
          have hSi_ne : val Sfam i ≠ emp := by
            obtain ⟨e, he_f, he_inj⟩ := hc i hi
            let e' := binInter hM e (prod hM (val f i) om)
            have he'_sub : Mem e' allInj := (ax_pow hM _ e').mpr fun z hz => by
              obtain ⟨a, k', ha, hk', rfl⟩ := (mem_prod_iff hM (val f i) om z).mp ((mem_binInter_iff hM _ _ z).mp hz).2
              exact (pair_mem_prod_iff hM U om a k').mpr ⟨(hU a).mpr ⟨i, hi, ha⟩, hk'⟩
            have he'_inj : InjOn_M e' (val f i) om :=
              ⟨fun a ha => ⟨val e a, val_mem_cod he_f ha,
                 (mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn he_f ha,
                   (pair_mem_prod_iff hM _ om a _).mpr ⟨ha, val_mem_cod he_f ha⟩⟩,
                 fun y hy => (val_eq_of_app he_f ha ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩,
               fun a ha b hb k' hk' h1' h2' => he_inj a ha b hb k' hk'
                 ((mem_binInter_iff hM _ _ _).mp h1').1 ((mem_binInter_iff hM _ _ _).mp h2').1⟩
            exact fun h => ax_emptyset hM e' (h ▸ (hSfam_v i hi e').mpr
              ⟨he'_sub, val f i, app_val_of_funcOn hf hi, he'_inj⟩)
          exact (mem_sdiff_iff hM (pow allInj) (sing hM emp) _).mpr ⟨hSi_mem, by rwa [mem_sing_iff]⟩
        have hsie : si = val Sfam i := (val_eq_of_app hSfam_f hi hsi).symm
        have heie : ei = val ch (val Sfam i) := (val_eq_of_app hch_f hSi_dom (hsie ▸ hei)).symm
        exact ⟨⟨hm, h1, h2⟩, i, hi, him, k, hk, heie ▸ hkx, hq⟩
      · rintro ⟨⟨hm, h1, h2⟩, i, hi, him, k, hk, hkx, hq⟩
        have hSi_dom : Mem (val Sfam i) (sdiff hM (pow allInj) (sing hM emp)) := by
          have hSi_mem := val_mem_cod hSfam_f hi
          have hSi_ne : val Sfam i ≠ emp := by
            obtain ⟨e, he_f, he_inj⟩ := hc i hi
            let e' := binInter hM e (prod hM (val f i) om)
            have he'_sub : Mem e' allInj := (ax_pow hM _ e').mpr fun z hz => by
              obtain ⟨a, k', ha, hk', rfl⟩ := (mem_prod_iff hM (val f i) om z).mp ((mem_binInter_iff hM _ _ z).mp hz).2
              exact (pair_mem_prod_iff hM U om a k').mpr ⟨(hU a).mpr ⟨i, hi, ha⟩, hk'⟩
            have he'_inj : InjOn_M e' (val f i) om :=
              ⟨fun a ha => ⟨val e a, val_mem_cod he_f ha,
                 (mem_binInter_iff hM _ _ _).mpr ⟨app_val_of_funcOn he_f ha,
                   (pair_mem_prod_iff hM _ om a _).mpr ⟨ha, val_mem_cod he_f ha⟩⟩,
                 fun y hy => (val_eq_of_app he_f ha ((mem_binInter_iff hM _ _ _).mp hy).1).symm⟩,
               fun a ha b hb k' hk' h1' h2' => he_inj a ha b hb k' hk'
                 ((mem_binInter_iff hM _ _ _).mp h1').1 ((mem_binInter_iff hM _ _ _).mp h2').1⟩
            exact fun h => ax_emptyset hM e' (h ▸ (hSfam_v i hi e').mpr
              ⟨he'_sub, val f i, app_val_of_funcOn hf hi, he'_inj⟩)
          exact (mem_sdiff_iff hM (pow allInj) (sing hM emp) _).mpr ⟨hSi_mem, by rwa [mem_sing_iff]⟩
        exact ⟨hm, h1, h2, i, hi, him, val Sfam i, app_val_of_funcOn hSfam_f hi,
          val ch (val Sfam i), app_val_of_funcOn hch_f hSi_dom, k, hk, hkx, hq⟩)
    (fun x hx => by
      obtain ⟨Mset, hMset⟩ := sep_Fm hM (hasIdxFm 3 4) ![I, f, gi, x] om (hasIdx x)
        (fun m => by
          rw [hreal_idx 5 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)]
          simp [snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
            snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
            snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
            snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
            snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
            snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
            snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
            snoc_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]; rfl)
      have hMne : Mset ≠ emp := by
        obtain ⟨i, hi, hxi⟩ := (hU x).mp hx
        exact fun h => ax_emptyset hM (val gi i) (h ▸ (hMset _).mpr
          ⟨val_mem_cod hgi_f hi, i, hi, app_val_of_funcOn hgi_f hi, val f i, app_val_of_funcOn hf hi, hxi⟩)
      obtain ⟨m, hm, hm_min⟩ := ord_min hM (om_isOrd hM) (fun z hz => ((hMset z).mp hz).1) hMne
      obtain ⟨hm_om, i, hi, him, y, hiy, hxy⟩ := (hMset m).mp hm
      have hmin : isMinIdx x m := ⟨hm_om, ⟨i, hi, him, y, hiy, hxy⟩,
        fun m' hm' h' => hm_min m' ((hMset m').mpr ⟨ord_trans (om_isOrd hM) hm_om m' hm', h'⟩) hm'⟩
      have hx_fi : Mem x (val f i) := (val_eq_of_app hf hi hiy) ▸ hxy
      let ei := val ch (val Sfam i)
      have hei := (he_spec i hi).1
      refine ⟨pair m (val ei x), ⟨m, hmin, i, hi, him, val ei x, val_mem_cod hei hx_fi,
        app_val_of_funcOn hei hx_fi, rfl⟩, ?_⟩
      rintro q ⟨m', hm', i', hi', him', k, _, hkx, rfl⟩
      have hmeq : m' = m := by
        rcases ord_trichotomy (om_isOrd hM) hm'.1 hm_om with h1 | h1 | h1
        · exact h1
        · exact (hmin.2.2 m' h1 hm'.2.1).elim
        · exact (hm'.2.2 m h1 hmin.2.1).elim
      subst hmeq
      have hieq : i' = i := hgi_i i' hi' i hi m' hm'.1 him' him
      subst hieq
      rw [val_eq_of_app hei hx_fi hkx])
    (fun _ q _ ⟨m, hm, _, _, _, k, hk, _, hq⟩ => hq ▸ (pair_mem_prod_iff hM om om m k).mpr ⟨hm.1, hk⟩)
  have hhf := ((mem_funSpace_iff hM _ _ h).mp hh).2
  have hh_inj : InjOn_M h U (prod hM om om) := ⟨hhf, fun x1 hx1 x2 hx2 z _ h1 h2 => by
    obtain ⟨m1, hm1, i1, hi1, him1, k1, hk1, hkx1, hq1⟩ := hhv x1 hx1
    obtain ⟨m2, hm2, i2, hi2, him2, k2, hk2, hkx2, hq2⟩ := hhv x2 hx2
    have hze := hq1.symm.trans (((val_eq_of_app hhf hx1 h1).trans (val_eq_of_app hhf hx2 h2).symm).trans hq2)
    obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM m1 k1 m2 k2).mp hze
    have hieq := hgi_i i1 hi1 i2 hi2 m1 hm1.1 him1 him2
    subst hieq
    have hx1_fi : Mem x1 (val f i1) := by
      obtain ⟨j, hj, hjm, y, hjy, hx1y⟩ := hm1.2.1
      have hje := hgi_i j hj i1 hi1 m1 hm1.1 hjm him1
      subst hje; exact val_eq_of_app hf hj hjy ▸ hx1y
    have hx2_fi : Mem x2 (val f i1) := by
      obtain ⟨j, hj, hjm, y, hjy, hx2y⟩ := hm2.2.1
      have hje := hgi_i j hj i1 hi1 m1 hm2.1 hjm him2
      subst hje; exact val_eq_of_app hf hj hjy ▸ hx2y
    exact (he_spec i1 hi1).2 x1 hx1_fi x2 hx2_fi k1 hk1 hkx1 hkx2⟩
  exact countable_of_inj hM ⟨h, hh_inj⟩ (om_prod_self_inj_ZFC hM)

end Hartogs

end Erdos1170V2

