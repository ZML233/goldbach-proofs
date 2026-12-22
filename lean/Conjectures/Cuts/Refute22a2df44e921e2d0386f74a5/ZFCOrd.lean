import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.ZFCSet

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Ordinals, omega induction, transfinite recursion, Mostowski collapse,
and omega arithmetic inside an arbitrary model M of ZFC.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Ordinals
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

lemma ord_trichotomy {a : M} (ha : IsOrd a) {y z : M} (hy : Mem y a) (hz : Mem z a) :
    y = z ∨ Mem y z ∨ Mem z y := by
  rcases ha.1.1 y hy z hz with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma ord_min (hM : M ⊨ ZFC) {a y : M} (ha : IsOrd a) (hy : Sub y a) (hne : y ≠ emp) :
    ∃ z : M, Mem z y ∧ ∀ w : M, Mem w y → ¬ Mem w z :=
  ha.1.2 y hy hne

lemma ord_trans {a : M} (ha : IsOrd a) {y : M} (hy : Mem y a) : Sub y a :=
  ha.2 y hy

end Ordinals

section OrdinalsM
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

lemma ord_mem_trans_M (hM : M ⊨ ZFC) {a x y z : M}
    (ha : IsOrd a) (hx : Mem x a) (hy : Mem y a) (hz : Mem z a)
    (hxy : Mem x y) (hyz : Mem y z) : Mem x z := by
  rcases ord_trichotomy ha hx hz with rfl | hxz | hzx
  · exact (not_mem_two_cycle hM x y ⟨hxy, hyz⟩).elim
  · exact hxz
  · -- {x, y, z} ⊆ a violates regularity/ord_min!
    let sx := sing hM x
    let sy := sing hM y
    let sz := sing hM z
    let s := binUnion hM (binUnion hM sx sy) sz
    have hs : ∀ w : M, Mem w s ↔ w = x ∨ w = y ∨ w = z := fun w => by
      simp only [s, sx, sy, sz, mem_binUnion_iff, mem_sing_iff, or_assoc]
    have hsub : Sub s a := fun w hw => by
      rcases (hs w).mp hw with rfl | rfl | rfl <;> assumption
    have hne : s ≠ emp := fun h => ax_emptyset hM x (h ▸ (hs x).mpr (Or.inl rfl))
    obtain ⟨m, hm, hmin⟩ := ord_min hM ha hsub hne
    rcases (hs m).mp hm with rfl | rfl | rfl
    · exact (hmin z ((hs z).mpr (Or.inr (Or.inr rfl))) hzx).elim
    · exact (hmin x ((hs x).mpr (Or.inl rfl)) hxy).elim
    · exact (hmin y ((hs y).mpr (Or.inr (Or.inl rfl))) hyz).elim

lemma ord_mem_isOrd (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : Mem b a) : IsOrd b := by
  have hba : Sub b a := ord_trans ha hb
  refine ⟨⟨fun y hy z hz => ha.1.1 y (hba y hy) z (hba z hz),
    fun y hy hne => ord_min hM ha (sub_trans hy hba) hne⟩, fun y hy z hz => ?_⟩
  have hya : Mem y a := hba y hy
  have hza : Mem z a := ord_trans ha hya z hz
  rcases ord_trichotomy ha hza hb with hzb_eq | hzb | hbz
  · exact (not_mem_two_cycle hM z y ⟨hz, hzb_eq ▸ hy⟩).elim
  · exact hzb
  · let s := binUnion hM (binUnion hM (sing hM z) (sing hM y)) (sing hM b)
    have hs : ∀ w : M, Mem w s ↔ w = z ∨ w = y ∨ w = b := fun w => by
      simp only [s, mem_binUnion_iff, mem_sing_iff, or_assoc]
    have hsub : Sub s a := fun w hw => by
      rcases (hs w).mp hw with rfl | rfl | rfl
      · exact hza
      · exact hya
      · exact hb
    have hne : s ≠ emp := fun h => ax_emptyset hM z (h ▸ (hs z).mpr (Or.inl rfl))
    obtain ⟨m, hm, hmin⟩ := ord_min hM ha hsub hne
    rcases (hs m).mp hm with rfl | rfl | rfl
    · exact (hmin b ((hs b).mpr (Or.inr (Or.inr rfl))) hbz).elim
    · exact (hmin z ((hs z).mpr (Or.inl rfl)) hz).elim
    · exact (hmin y ((hs y).mpr (Or.inr (Or.inl rfl))) hy).elim

lemma ord_emp (hM : M ⊨ ZFC) : IsOrd (emp : M) :=
  ⟨⟨fun y hy => (ax_emptyset hM y hy).elim,
    fun y hy hne => (hne ((eq_emp_iff hM y).mpr fun z hz => ax_emptyset hM z (hy z hz))).elim⟩,
   fun y hy => (ax_emptyset hM y hy).elim⟩

lemma ord_mem_trans_gen (hM : M ⊨ ZFC) {a b c : M} (hc : IsOrd c)
    (hab : Mem a b) (hbc : Mem b c) : Mem a c :=
  ord_trans hc hbc a hab

lemma ord_succ (hM : M ⊨ ZFC) {a : M} (ha : IsOrd a) : IsOrd (succ hM a) := by
  have hmem : ∀ w : M, Mem w (succ hM a) ↔ Mem w a ∨ w = a := mem_succ_iff hM a
  refine ⟨⟨fun y hy z hz => ?_, fun y hy hne => ?_⟩, fun y hy z hz => ?_⟩
  · rcases (hmem y).mp hy with hy' | rfl <;> rcases (hmem z).mp hz with hz' | rfl
    · exact ha.1.1 y hy' z hz'
    · exact Or.inl (Or.inr hy')
    · exact Or.inr hz'
    · exact Or.inl (Or.inl rfl)
  · by_cases hya : Sub y a
    · exact ord_min hM ha hya hne
    · have ha_mem : Mem a y := by
        by_contra hna
        exact hya fun w hw => ((hmem w).mp (hy w hw)).resolve_right fun h => hna (h ▸ hw)
      let y' := binInter hM y a
      by_cases hy'e : y' = emp
      · refine ⟨a, ha_mem, fun w hw hwa => ?_⟩
        have : Mem w y' := (mem_binInter_iff hM y a w).mpr ⟨hw, hwa⟩
        exact ax_emptyset hM w (hy'e ▸ this)
      · obtain ⟨z, hz, hmin⟩ := ord_min hM ha (fun w hw => ((mem_binInter_iff hM y a w).mp hw).2) hy'e
        obtain ⟨hzy, hza⟩ := (mem_binInter_iff hM y a z).mp hz
        refine ⟨z, hzy, fun w hwy hwz => ?_⟩
        have hwa : Mem w a := ord_trans ha hza w hwz
        exact hmin w ((mem_binInter_iff hM y a w).mpr ⟨hwy, hwa⟩) hwz
  · rcases (hmem y).mp hy with hy' | rfl
    · exact (hmem z).mpr (Or.inl (ord_trans ha hy' z hz))
    · exact (hmem z).mpr (Or.inl hz)

lemma ord_mem_of_proper_sub (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b)
    (hsub : Sub a b) (hne : a ≠ b) : Mem a b := by
  let d := sdiff hM b a
  have hd_ne : d ≠ emp := fun h => hne (sub_antisymm hM hsub fun z hz => by
    by_contra hza
    exact ax_emptyset hM z (h ▸ (mem_sdiff_iff hM b a z).mpr ⟨hz, hza⟩))
  obtain ⟨m, hm, hmin⟩ := ord_min hM hb (fun z hz => ((mem_sdiff_iff hM b a z).mp hz).1) hd_ne
  obtain ⟨hmb, hnma⟩ := (mem_sdiff_iff hM b a m).mp hm
  have hma : a = m := by
    apply ax_ext hM
    intro z
    constructor
    · intro hza
      rcases ord_trichotomy hb (hsub z hza) hmb with rfl | hzm | hmz
      · exact (hnma hza).elim
      · exact hzm
      · exact (hnma (ord_trans ha hza m hmz)).elim
    · intro hzm
      by_contra hza
      exact hmin z ((mem_sdiff_iff hM b a z).mpr ⟨ord_trans hb hmb z hzm, hza⟩) hzm
  exact hma ▸ hmb

lemma ord_trichotomy_all (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b) :
    a = b ∨ Mem a b ∨ Mem b a := by
  let c := binInter hM a b
  have hc_sub_a : Sub c a := fun z hz => ((mem_binInter_iff hM a b z).mp hz).1
  have hc_sub_b : Sub c b := fun z hz => ((mem_binInter_iff hM a b z).mp hz).2
  have hc : IsOrd c := by
    refine ⟨⟨fun y hy z hz => ha.1.1 y (hc_sub_a y hy) z (hc_sub_a z hz),
      fun y hy hne => ord_min hM ha (sub_trans hy hc_sub_a) hne⟩, fun y hy z hz => ?_⟩
    obtain ⟨hya, hyb⟩ := (mem_binInter_iff hM a b y).mp hy
    exact (mem_binInter_iff hM a b z).mpr ⟨ord_trans ha hya z hz, ord_trans hb hyb z hz⟩
  by_cases hca : c = a
  · by_cases hcb : c = b
    · exact Or.inl (hca.symm.trans hcb)
    · exact Or.inr (Or.inl (ord_mem_of_proper_sub hM ha hb (hca ▸ hc_sub_b) (hca ▸ hcb)))
  · by_cases hcb : c = b
    · exact Or.inr (Or.inr (ord_mem_of_proper_sub hM hb ha (hcb ▸ hc_sub_a) (hcb ▸ hca)))
    · have h1 : Mem c a := ord_mem_of_proper_sub hM hc ha hc_sub_a hca
      have h2 : Mem c b := ord_mem_of_proper_sub hM hc hb hc_sub_b hcb
      exact (not_mem_self hM c ((mem_binInter_iff hM a b c).mpr ⟨h1, h2⟩)).elim

lemma ord_sub_iff (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b) :
    Sub a b ↔ a = b ∨ Mem a b := by
  constructor
  · intro h
    by_cases he : a = b
    · exact Or.inl he
    · exact Or.inr (ord_mem_of_proper_sub hM ha hb h he)
  · rintro (rfl | h)
    · exact sub_refl a
    · exact ord_trans hb h

lemma ord_union (hM : M ⊨ ZFC) {S : M} (hS : ∀ a : M, Mem a S → IsOrd a) :
    IsOrd (union S) := by
  refine ⟨⟨fun y hy z hz => ?_, fun y hy hne => ?_⟩, fun y hy z hz => ?_⟩
  · obtain ⟨a, haS, hya⟩ := (ax_union hM S y).mp hy
    obtain ⟨b, hbS, hzb⟩ := (ax_union hM S z).mp hz
    rcases ord_trichotomy_all hM (ord_mem_isOrd hM (hS a haS) hya) (ord_mem_isOrd hM (hS b hbS) hzb) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · have hex : ∃ w : M, Mem w y := by
      by_contra h; push Not at h; exact hne ((eq_emp_iff hM y).mpr h)
    obtain ⟨w₀, hw₀y⟩ := hex
    obtain ⟨a₀, ha₀S, hw₀a₀⟩ := (ax_union hM S w₀).mp (hy w₀ hw₀y)
    let y' := binInter hM y a₀
    by_cases hy'e : y' = emp
    · refine ⟨w₀, hw₀y, fun w hwy hww₀ => ?_⟩
      have hwa₀ : Mem w a₀ := ord_trans (hS a₀ ha₀S) hw₀a₀ w hww₀
      exact ax_emptyset hM w (hy'e ▸ (mem_binInter_iff hM y a₀ w).mpr ⟨hwy, hwa₀⟩)
    · obtain ⟨m, hm, hmin⟩ := ord_min hM (hS a₀ ha₀S)
        (fun z hz => ((mem_binInter_iff hM y a₀ z).mp hz).2) hy'e
      obtain ⟨hmy, hma₀⟩ := (mem_binInter_iff hM y a₀ m).mp hm
      refine ⟨m, hmy, fun w hwy hwm => ?_⟩
      have hwa₀ : Mem w a₀ := ord_trans (hS a₀ ha₀S) hma₀ w hwm
      exact hmin w ((mem_binInter_iff hM y a₀ w).mpr ⟨hwy, hwa₀⟩) hwm
  · obtain ⟨a, haS, hya⟩ := (ax_union hM S y).mp hy
    exact (ax_union hM S z).mpr ⟨a, haS, ord_trans (hS a haS) hya z hz⟩

lemma ord_max (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b) :
    (Sub a b ∧ binUnion hM a b = b) ∨ (Sub b a ∧ binUnion hM a b = a) := by
  rcases ord_trichotomy_all hM ha hb with rfl | hab | hba
  · exact Or.inl ⟨sub_refl a, ax_ext hM _ _ fun z => by rw [mem_binUnion_iff]; tauto⟩
  · have hsub := ord_trans hb hab
    exact Or.inl ⟨hsub, ax_ext hM _ _ fun z => by rw [mem_binUnion_iff]; exact ⟨fun h => h.elim (hsub z) id, Or.inr⟩⟩
  · have hsub := ord_trans ha hba
    exact Or.inr ⟨hsub, ax_ext hM _ _ fun z => by rw [mem_binUnion_iff]; exact ⟨fun h => h.elim id (hsub z), Or.inl⟩⟩

lemma ord_mem_le_of_not_mem (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b)
    (h : ¬ Mem b a) : a = b ∨ Mem a b :=
  (ord_trichotomy_all hM ha hb).imp_right fun h' => h'.resolve_right h

/-! ### Natural numbers (om) -/

lemma om_isOrd (hM : M ⊨ ZFC) : IsOrd (om : M) := (ax_infinity hM).1.2
lemma om_zero (hM : M ⊨ ZFC) : Mem (emp : M) om := (ax_infinity hM).1.1.1

lemma om_succ_mem (hM : M ⊨ ZFC) {n : M} (hn : Mem n om) : Mem (succ hM n) om := by
  obtain ⟨y, hy, hny⟩ := (ax_infinity hM).1.1.2 n hn
  have hsn : Sub (succ hM n) y := fun z hz => by
    rcases (mem_succ_iff hM n z).mp hz with h | rfl
    · exact ord_trans (ord_mem_isOrd hM (om_isOrd hM) hy) hny z h
    · exact hny
  rcases (ord_sub_iff hM (ord_succ hM (ord_mem_isOrd hM (om_isOrd hM) hn))
      (ord_mem_isOrd hM (om_isOrd hM) hy)).mp hsn with he | hlt
  · exact he ▸ hy
  · exact ord_trans (om_isOrd hM) hy _ hlt

lemma om_induct (hM : M ⊨ ZFC) {n : ℕ} (φ : Fm) (ps : Fin n → M) (Q : M → Prop)
    (hQ : ∀ k : M, (φ (n + 1)).Realize Empty.elim (Fin.snoc ps k) ↔ Q k)
    (h0 : Q emp)
    (hs : ∀ k : M, Mem k om → Q k → Q (succ hM k)) :
    ∀ k : M, Mem k om → Q k := by
  by_contra hbad
  push Not at hbad
  obtain ⟨S, hS⟩ := sep_Fm hM (notF φ) ps om (fun k => ¬ Q k)
    (fun k => by simp [hQ k])
  have hSne : S ≠ emp := by
    obtain ⟨k, hk, hnk⟩ := hbad
    exact fun h => ax_emptyset hM k (h ▸ (hS k).mpr ⟨hk, hnk⟩)
  obtain ⟨m, hmS, hmin⟩ := ord_min hM (om_isOrd hM) (fun z hz => ((hS z).mp hz).1) hSne
  obtain ⟨hmO, hmNQ⟩ := (hS m).mp hmS
  -- Show ∀ k ∈ m, Q k, and check m = emp ∨ m = succ p
  have hprev : ∀ k : M, Mem k m → Q k := fun k hkm => by
    by_contra hnk
    exact hmin k ((hS k).mpr ⟨ord_trans (om_isOrd hM) hmO k hkm, hnk⟩) hkm
  by_cases hme : m = emp
  · exact hmNQ (hme ▸ h0)
  · -- m is a nonzero element of om; show m has a predecessor!
    have hsub_om : Sub om m := by
      have hm_ord := ord_mem_isOrd hM (om_isOrd hM) hmO
      have h0m : Mem emp m := by
        rcases ord_trichotomy_all hM (ord_emp hM) hm_ord with he | hlt | hgt
        · exact (hme he.symm).elim
        · exact hlt
        · exact (ax_emptyset hM m hgt).elim
      -- Build the ordinal A = {x ∈ om | ¬ ∃ y ∈ m, x = y}?? No, prove om_zero_or_succ first!
      exfalso
      -- Collect set of predecessors: by ax_infinity minimality on m itself!
      have hcl : ∀ x : M, Mem x m → ∃ y : M, Mem y m ∧ Mem x y := fun x hxm => by
        by_contra hno; push Not at hno
        have hxm_eq : m = succ hM x := by
          apply ax_ext hM; intro z; rw [mem_succ_iff]
          constructor
          · intro hzm
            rcases ord_trichotomy hm_ord hzm hxm with rfl | hlt | hgt
            · exact Or.inr rfl
            · exact Or.inl hlt
            · exact (hno z hzm hgt).elim
          · rintro (hzx | rfl)
            · exact ord_trans hm_ord hxm z hzx
            · exact hxm
        exact hmNQ (hxm_eq ▸ hs x (ord_trans (om_isOrd hM) hmO x hxm) (hprev x hxm))
      have hsub := (ax_infinity hM).2 m hm_ord ⟨h0m, hcl⟩
      exact not_mem_self hM m (hsub m hmO)
    exact not_mem_self hM m (hsub_om m hmO)

lemma om_zero_or_succ (hM : M ⊨ ZFC) {k : M} (hk : Mem k om) :
    k = emp ∨ ∃ p : M, Mem p om ∧ k = succ hM p := by
  let φ : Fm := orF (eqF (varT 0) empT)
    (exIn omT fun p => allF fun z => iffF (memF (varT z) (varT 0))
      (orF (memF (varT z) (varT p)) (eqF (varT z) (varT p))))
  refine om_induct hM φ Fin.elim0
    (fun k => k = emp ∨ ∃ p : M, Mem p om ∧ k = succ hM p) ?_ (Or.inl rfl)
    (fun k hk _ => Or.inr ⟨k, hk, rfl⟩) k hk
  intro x
  simp only [φ, exIn, realize_orF, realize_eqF, realize_empT, realize_exF, realize_andF,
    realize_memF, realize_omT, realize_allF, realize_iffF,
    realize_varT_lt (show (0:ℕ) < 1 by omega),
    realize_varT_lt (show (0:ℕ) < 2 by omega),
    realize_varT_lt (show (1:ℕ) < 2 by omega),
    realize_varT_lt (show (0:ℕ) < 3 by omega),
    realize_varT_lt (show (1:ℕ) < 3 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
    snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
    snoc_eq]
  refine or_congr Iff.rfl (exists_congr fun p => and_congr_right fun _ => ?_)
  exact ⟨fun h => ax_ext hM x (succ hM p) fun z => (h z).trans (mem_succ_iff hM p z).symm,
    fun he z => by rw [he]; exact mem_succ_iff hM p z⟩

lemma succ_inj (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b)
    (h : succ hM a = succ hM b) : a = b := by
  rcases ord_trichotomy_all hM ha hb with rfl | hab | hba
  · rfl
  · have h1 : Mem b (succ hM b) := (mem_succ_iff hM b b).mpr (Or.inr rfl)
    rw [← h] at h1
    rcases (mem_succ_iff hM a b).mp h1 with h2 | h2
    · exact (not_mem_two_cycle hM a b ⟨hab, h2⟩).elim
    · exact (not_mem_self hM a (h2 ▸ hab)).elim
  · have h1 : Mem a (succ hM a) := (mem_succ_iff hM a a).mpr (Or.inr rfl)
    rw [h] at h1
    rcases (mem_succ_iff hM b a).mp h1 with h2 | h2
    · exact (not_mem_two_cycle hM b a ⟨hba, h2⟩).elim
    · exact (not_mem_self hM b (h2 ▸ hba)).elim

lemma succ_ne_emp (hM : M ⊨ ZFC) (a : M) : succ hM a ≠ emp := fun h =>
  ax_emptyset hM a (h ▸ (mem_succ_iff hM a a).mpr (Or.inr rfl))

lemma mem_succ_ord_iff (hM : M ⊨ ZFC) {a b : M} (ha : IsOrd a) (hb : IsOrd b) :
    Mem (succ hM a) (succ hM b) ↔ Mem a b := by
  constructor
  · intro h
    rcases (mem_succ_iff hM b (succ hM a)).mp h with h1 | h1
    · exact ord_trans hb h1 a ((mem_succ_iff hM a a).mpr (Or.inr rfl))
    · rw [← h1]; exact (mem_succ_iff hM a a).mpr (Or.inr rfl)
  · intro hab
    rcases ord_trichotomy_all hM (ord_succ hM ha) hb with he | hlt | hgt
    · exact (mem_succ_iff hM b (succ hM a)).mpr (Or.inr he)
    · exact (mem_succ_iff hM b (succ hM a)).mpr (Or.inl hlt)
    · rcases (mem_succ_iff hM a b).mp hgt with h1 | h1
      · exact (not_mem_two_cycle hM a b ⟨hab, h1⟩).elim
      · exact (not_mem_self hM a (h1 ▸ hab)).elim

/-! ### Transfinite Recursion for any L-definable step functional G(ps, t, prev, y) -/

/-- Remap all bound variables of a BoundedFormula via σ : Fin k → Term (Empty ⊕ Fin m). -/
def substBound : ∀ {k m : ℕ}, (Fin k → L.Term (Empty ⊕ Fin m)) →
    L.BoundedFormula Empty k → L.BoundedFormula Empty m
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ =>
    .equal (t₁.subst (Sum.elim (fun e => e.elim) σ))
           (t₂.subst (Sum.elim (fun e => e.elim) σ))
  | _, _, σ, .rel R ts =>
    .rel R (fun i => (ts i).subst (Sum.elim (fun e => e.elim) σ))
  | _, _, σ, .imp f₁ f₂ => (substBound σ f₁).imp (substBound σ f₂)
  | _, m, σ, .all f =>
    (substBound (Fin.snoc (α := fun _ => L.Term (Empty ⊕ Fin (m + 1)))
      (fun i => (σ i).relabel (Sum.map id Fin.castSucc))
      (.var (Sum.inr (Fin.last m)))) f).all

lemma realize_substBound {k m : ℕ} (σ : Fin k → L.Term (Empty ⊕ Fin m))
    (φ : L.BoundedFormula Empty k) (xs : Fin m → M) :
    (substBound σ φ).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i => (σ i).realize (Sum.elim Empty.elim xs)) := by
  induction φ generalizing m with
  | falsum => simp [substBound, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    have h : ∀ t : L.Term (Empty ⊕ Fin _),
        (t.subst (Sum.elim (fun e => e.elim) σ)).realize (Sum.elim Empty.elim xs) =
        t.realize (Sum.elim Empty.elim fun i => (σ i).realize (Sum.elim Empty.elim xs)) := by
      intro t; rw [Term.realize_subst]
      congr 1; funext x; cases x with | inl e => exact e.elim | inr i => rfl
    change _ = _ ↔ _ = _
    simp only [h t₁, h t₂]
  | rel R ts =>
    simp only [substBound, BoundedFormula.realize_rel]
    refine Iff.of_eq (congrArg (Structure.RelMap R) (funext fun j => ?_))
    rw [Term.realize_subst]
    congr 1; funext x; cases x with | inl e => exact e.elim | inr i => rfl
  | imp f₁ f₂ ih₁ ih₂ =>
    simp only [substBound, BoundedFormula.realize_imp, ih₁, ih₂]
  | all f ih =>
    simp only [substBound, BoundedFormula.realize_all]
    refine forall_congr' fun a => (ih _ (Fin.snoc xs a)).trans (Iff.of_eq (congrArg (f.Realize Empty.elim) ?_))
    funext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last, Fin.snoc_last]; simp [Term.realize_var]
    · intro j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Term.realize_relabel]
      congr 1; funext x; cases x with
      | inl e => exact e.elim
      | inr r => simp [Fin.snoc_castSucc]

private noncomputable def isAttemptFm (n : ℕ) (φG : L.BoundedFormula Empty (n + 3)) :
    L.BoundedFormula Empty (n + 2) :=
  let isPairFun : L.BoundedFormula Empty (n + 2) :=
    (allIn (varT (n + 1)) fun z =>
      exIn (varT n) fun s => exF fun y =>
        eqF (varT z) (pairT (varT s) (varT y))) (n + 2) ⊓
    (allIn (varT n) fun s => exF fun y =>
      andF (app (varT (n + 1)) (varT s) (varT y))
        (allF fun y' => impF (app (varT (n + 1)) (varT s) (varT y')) (eqF (varT y') (varT y)))) (n + 2)
  let stepOk : L.BoundedFormula Empty (n + 2) :=
    (allIn (varT n) fun s => allF fun y =>
      impF (app (varT (n + 1)) (varT s) (varT y))
        (exF fun q => andF
          (allF fun z => iffF (memF (varT z) (varT q))
            (andF (memF (varT z) (varT (n + 1)))
              (exIn (varT s) fun t => exF fun w => eqF (varT z) (pairT (varT t) (varT w)))))
          (fun k =>
            if hk : n + 5 = k then
              hk ▸ substBound (fun j : Fin (n + 3) =>
                .var (Sum.inr (
                  if j.1 < n then ⟨j.1, show j.1 < n + 5 by omega⟩
                  else if j.1 = n then ⟨n + 2, show n + 2 < n + 5 by omega⟩
                  else if j.1 = n + 1 then ⟨n + 4, show n + 4 < n + 5 by omega⟩
                  else ⟨n + 3, show n + 3 < n + 5 by omega⟩))) φG
            else ⊥))) (n + 2)
  isPairFun ⊓ stepOk

def IsAttempt (hM : M ⊨ ZFC) (G : M → M → M → Prop) (d p : M) : Prop :=
  (∀ z : M, Mem z p → ∃ s y : M, Mem s d ∧ z = pair s y) ∧
  (∀ s : M, Mem s d → ∃! y : M, App p s y) ∧
  (∀ s y : M, Mem s d → App p s y →
    ∃ q : M, (∀ z : M, Mem z q ↔ Mem z p ∧ ∃ t w : M, Mem t s ∧ z = pair t w) ∧ G s q y)

lemma isAttemptFm_realize (hM : M ⊨ ZFC) {n : ℕ} (φG : L.BoundedFormula Empty (n + 3))
    (ps : Fin n → M) (G : M → M → M → Prop)
    (hG : ∀ t prev y : M, φG.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ps t) prev) y) ↔ G t prev y)
    (d p : M) :
    (isAttemptFm n φG).Realize Empty.elim (Fin.snoc (Fin.snoc ps d) p) ↔
      IsAttempt hM G d p := by
  unfold isAttemptFm IsAttempt
  simp only [BoundedFormula.realize_inf, allIn, exIn,
    realize_allF, realize_exF, realize_impF, realize_andF, realize_iffF,
    realize_memF, realize_eqF, realize_pairT, realize_app,
    realize_varT_lt (show n < n + 2 by omega),
    realize_varT_lt (show n + 1 < n + 2 by omega),
    realize_varT_lt (show n < n + 3 by omega),
    realize_varT_lt (show n + 1 < n + 3 by omega),
    realize_varT_lt (show n + 2 < n + 3 by omega),
    realize_varT_lt (show n < n + 4 by omega),
    realize_varT_lt (show n + 1 < n + 4 by omega),
    realize_varT_lt (show n + 2 < n + 4 by omega),
    realize_varT_lt (show n + 3 < n + 4 by omega),
    realize_varT_lt (show n + 1 < n + 5 by omega),
    realize_varT_lt (show n + 2 < n + 5 by omega),
    realize_varT_lt (show n + 3 < n + 5 by omega),
    realize_varT_lt (show n + 4 < n + 5 by omega),
    realize_varT_lt (show n + 1 < n + 6 by omega),
    realize_varT_lt (show n + 2 < n + 6 by omega),
    realize_varT_lt (show n + 4 < n + 6 by omega),
    realize_varT_lt (show n + 5 < n + 6 by omega),
    realize_varT_lt (show n + 2 < n + 7 by omega),
    realize_varT_lt (show n + 5 < n + 7 by omega),
    realize_varT_lt (show n + 5 < n + 8 by omega),
    realize_varT_lt (show n + 6 < n + 7 by omega),
    realize_varT_lt (show n + 6 < n + 8 by omega),
    realize_varT_lt (show n + 7 < n + 8 by omega),
    snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega),
    snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
    snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega),
    snoc_lt _ _ (show n < n + 4 by omega) (show n < n + 3 by omega),
    snoc_lt _ _ (show n + 1 < n + 4 by omega) (show n + 1 < n + 3 by omega),
    snoc_lt _ _ (show n + 2 < n + 4 by omega) (show n + 2 < n + 3 by omega),
    snoc_lt _ _ (show n + 1 < n + 5 by omega) (show n + 1 < n + 4 by omega),
    snoc_lt _ _ (show n + 2 < n + 5 by omega) (show n + 2 < n + 4 by omega),
    snoc_lt _ _ (show n + 3 < n + 5 by omega) (show n + 3 < n + 4 by omega),
    snoc_lt _ _ (show n + 1 < n + 6 by omega) (show n + 1 < n + 5 by omega),
    snoc_lt _ _ (show n + 2 < n + 6 by omega) (show n + 2 < n + 5 by omega),
    snoc_lt _ _ (show n + 4 < n + 6 by omega) (show n + 4 < n + 5 by omega),
    snoc_lt _ _ (show n + 2 < n + 7 by omega) (show n + 2 < n + 6 by omega),
    snoc_lt _ _ (show n + 5 < n + 7 by omega) (show n + 5 < n + 6 by omega),
    snoc_lt _ _ (show n + 5 < n + 8 by omega) (show n + 5 < n + 7 by omega),
    snoc_lt _ _ (show n + 6 < n + 8 by omega) (show n + 6 < n + 7 by omega),
    snoc_eq]
  have hcomp : ∀ (s y q : M),
      (fun j : Fin (n + 3) =>
        (Term.var (Sum.inr (
          if j.1 < n then ⟨j.1, show j.1 < n + 5 by omega⟩
          else if j.1 = n then ⟨n + 2, show n + 2 < n + 5 by omega⟩
          else if j.1 = n + 1 then ⟨n + 4, show n + 4 < n + 5 by omega⟩
          else ⟨n + 3, show n + 3 < n + 5 by omega⟩)) : L.Term (Empty ⊕ Fin (n + 5))).realize
          (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps d) p) s) y) q))) =
      Fin.snoc (Fin.snoc (Fin.snoc ps s) q) y := by
    intro s y q; funext j; simp only [Term.realize_var, Sum.elim_inr]
    by_cases hj : j.1 < n
    · simp only [hj, ↓reduceIte]
      have hl : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps d) p) s) y) q
          ⟨j.1, show j.1 < n + 5 by omega⟩ = ps ⟨j.1, hj⟩ := by
        rw [snoc_lt _ _ (show j.1 < n + 5 by omega) (show j.1 < n + 4 by omega),
            snoc_lt _ _ (show j.1 < n + 4 by omega) (show j.1 < n + 3 by omega),
            snoc_lt _ _ (show j.1 < n + 3 by omega) (show j.1 < n + 2 by omega),
            snoc_lt _ _ (show j.1 < n + 2 by omega) (show j.1 < n + 1 by omega),
            snoc_lt _ _ (show j.1 < n + 1 by omega) hj]
      have hr : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps s) q) y ⟨j.1, j.2⟩ = ps ⟨j.1, hj⟩ := by
        rw [snoc_lt _ _ (show j.1 < n + 3 by omega) (show j.1 < n + 2 by omega),
            snoc_lt _ _ (show j.1 < n + 2 by omega) (show j.1 < n + 1 by omega),
            snoc_lt _ _ (show j.1 < n + 1 by omega) hj]
      exact hl.trans hr.symm
    · by_cases h0 : j.1 = n
      · simp only [hj, h0, lt_self_iff_false, ↓reduceIte]
        have hl : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps d) p) s) y) q
            ⟨n + 2, show n + 2 < n + 5 by omega⟩ = s := by
          rw [snoc_lt _ _ (show n + 2 < n + 5 by omega) (show n + 2 < n + 4 by omega),
              snoc_lt _ _ (show n + 2 < n + 4 by omega) (show n + 2 < n + 3 by omega), snoc_eq]
        have hr : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps s) q) y ⟨j.1, j.2⟩ = s := by
          rw [show (⟨j.1, j.2⟩ : Fin (n + 3)) = ⟨n, show n < n + 3 by omega⟩ from Fin.ext h0,
              snoc_lt _ _ (show n < n + 3 by omega) (show n < n + 2 by omega),
              snoc_lt _ _ (show n < n + 2 by omega) (show n < n + 1 by omega), snoc_eq]
        exact hl.trans hr.symm
      · by_cases h1' : j.1 = n + 1
        · simp only [hj, h0, h1', show ¬(n + 1 < n) by omega, show n + 1 ≠ n by omega, ↓reduceIte]
          have hl : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps d) p) s) y) q
              ⟨n + 4, show n + 4 < n + 5 by omega⟩ = q := snoc_eq _ _ _
          have hr : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps s) q) y ⟨j.1, j.2⟩ = q := by
            rw [show (⟨j.1, j.2⟩ : Fin (n + 3)) = ⟨n + 1, show n + 1 < n + 3 by omega⟩ from Fin.ext h1',
                snoc_lt _ _ (show n + 1 < n + 3 by omega) (show n + 1 < n + 2 by omega), snoc_eq]
          exact hl.trans hr.symm
        · have h2' : j.1 = n + 2 := by omega
          simp only [hj, h0, h1', h2', show ¬(n + 2 < n) by omega, show n + 2 ≠ n by omega,
            show n + 2 ≠ n + 1 by omega, ↓reduceIte]
          have hl : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps d) p) s) y) q
              ⟨n + 3, show n + 3 < n + 5 by omega⟩ = y := by
            rw [snoc_lt _ _ (show n + 3 < n + 5 by omega) (show n + 3 < n + 4 by omega), snoc_eq]
          have hr : Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc ps s) q) y ⟨j.1, j.2⟩ = y := by
            rw [show (⟨j.1, j.2⟩ : Fin (n + 3)) = ⟨n + 2, show n + 2 < n + 3 by omega⟩ from Fin.ext h2', snoc_eq]
          exact hl.trans hr.symm
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro z hz; obtain ⟨s, hs, y, hy⟩ := h1 z hz; exact ⟨s, y, hs, hy⟩
  · intro s hs; obtain ⟨y, hy, hu⟩ := h2 s hs; exact ⟨y, hy, hu⟩
  · intro s y hs hsy
    obtain ⟨q, hq, hG'⟩ := h3 s hs y hsy
    simp only [dif_pos trivial] at hG'
    rw [realize_substBound, hcomp s y q] at hG'
    exact ⟨q, fun z => (hq z).trans (and_congr_right fun _ => by
      constructor
      · rintro ⟨t, ht, w, hw⟩; exact ⟨t, w, ht, hw⟩
      · rintro ⟨t, w, ht, hw⟩; exact ⟨t, ht, w, hw⟩),
      (hG s q y).mp hG'⟩
  · intro z hz; obtain ⟨s, y, hs, hy⟩ := h1 z hz; exact ⟨s, hs, y, hy⟩
  · intro s hs; obtain ⟨y, hy, hu⟩ := h2 s hs; exact ⟨y, hy, hu⟩
  · intro s hs y hsy
    obtain ⟨q, hq, hG'⟩ := h3 s y hs hsy
    refine ⟨q, fun z => (hq z).trans (and_congr_right fun _ => by
      constructor
      · rintro ⟨t, w, ht, hw⟩; exact ⟨t, ht, w, hw⟩
      · rintro ⟨t, ht, w, hw⟩; exact ⟨t, w, ht, hw⟩), ?_⟩
    simp only [dif_pos trivial]
    rw [realize_substBound, hcomp s y q]
    exact (hG s q y).mpr hG'

/-- Helper: restrict a function graph p to s using sep_Fm. -/
lemma restrict_graph_exists (hM : M ⊨ ZFC) (p s : M) :
    ∃ q : M, ∀ z : M, Mem z q ↔ Mem z p ∧ ∃ t w : M, Mem t s ∧ z = pair t w :=
  sep_Fm hM (exIn (varT 0) fun t => exF fun w => eqF (varT 1) (pairT (varT t) (varT w))) ![s] p
    (fun z => ∃ t w : M, Mem t s ∧ z = pair t w)
    (fun z => by
      simp [exIn,
        show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
        snoc_eq])

lemma attempt_unique (hM : M ⊨ ZFC) {δ : M} (hδ : IsOrd δ) (G : M → M → M → Prop)
    (hGfun : ∀ t prev y₁ y₂ : M, Mem t δ → (∀ s : M, Mem s t → ∃! w : M, App prev s w) →
      G t prev y₁ → G t prev y₂ → y₁ = y₂)
    {d₁ d₂ p₁ p₂ : M} (hd₁ : IsOrd d₁) (hd₂ : IsOrd d₂) (hsub₁ : Sub d₁ δ) (hsub₂ : Sub d₂ δ)
    (h1 : IsAttempt hM G d₁ p₁) (h2 : IsAttempt hM G d₂ p₂) :
    ∀ s : M, Mem s d₁ → Mem s d₂ → ∀ y : M, App p₁ s y ↔ App p₂ s y := by
  have hdisagree : ¬ ∃ s : M, Mem s d₁ ∧ Mem s d₂ ∧ val p₁ s ≠ val p₂ s := by
    rintro ⟨s₀, hs₀₁, hs₀₂, hne⟩
    let d := binInter hM d₁ d₂
    have hdd₁ : Sub d d₁ := fun z hz => ((mem_binInter_iff hM d₁ d₂ z).mp hz).1
    have hdd₂ : Sub d d₂ := fun z hz => ((mem_binInter_iff hM d₁ d₂ z).mp hz).2
    -- S = {s ∈ d | ∃ y, App p₁ s y ∧ ¬ App p₂ s y}
    obtain ⟨S, hS⟩ := sep_Fm hM
      (exF fun y => andF (app (varT 0) (varT 2) (varT y)) (notF (app (varT 1) (varT 2) (varT y))))
      ![p₁, p₂] d
      (fun s => ∃ y : M, App p₁ s y ∧ ¬ App p₂ s y)
      (fun s => by
        simp [show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
          show (3:ℕ) < 4 by omega,
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega)])
    have hSne : S ≠ emp := by
      obtain ⟨y₁, hy₁, hu₁⟩ := h1.2.1 s₀ hs₀₁
      obtain ⟨y₂, hy₂, hu₂⟩ := h2.2.1 s₀ hs₀₂
      have hv1 : val p₁ s₀ = y₁ := hu₁ _ (app_val p₁ s₀ ⟨y₁, hy₁⟩)
      have hv2 : val p₂ s₀ = y₂ := hu₂ _ (app_val p₂ s₀ ⟨y₂, hy₂⟩)
      have hna : ¬ App p₂ s₀ y₁ := fun h => hne (by rw [hv1, hv2]; exact hu₂ y₁ h)
      exact fun h => ax_emptyset hM s₀ (h ▸ (hS s₀).mpr ⟨(mem_binInter_iff hM d₁ d₂ s₀).mpr ⟨hs₀₁, hs₀₂⟩, y₁, hy₁, hna⟩)
    obtain ⟨m, hmS, hmin⟩ := ord_min hM hδ (fun z hz => hsub₁ z (hdd₁ z ((hS z).mp hz).1)) hSne
    obtain ⟨hmd, y₁, hm1, hm2n⟩ := (hS m).mp hmS
    obtain ⟨hmd₁, hmd₂⟩ := (mem_binInter_iff hM d₁ d₂ m).mp hmd
    obtain ⟨y₂, hm2, hu₂⟩ := h2.2.1 m hmd₂
    obtain ⟨q₁, hq₁, hG₁⟩ := h1.2.2 m y₁ hmd₁ hm1
    obtain ⟨q₂, hq₂, hG₂⟩ := h2.2.2 m y₂ hmd₂ hm2
    have hq_eq : q₁ = q₂ := by
      apply ax_ext hM; intro z; rw [hq₁, hq₂]
      constructor
      · rintro ⟨hz1, t, w, htm, rfl⟩
        have htd₁ := ord_trans hd₁ hmd₁ t htm
        have htd₂ := ord_trans hd₂ hmd₂ t htm
        have htnS : ¬ Mem t S := fun htS => hmin t htS htm
        have htw : App p₂ t w := by
          by_contra hnw
          exact htnS ((hS t).mpr ⟨(mem_binInter_iff hM d₁ d₂ t).mpr ⟨htd₁, htd₂⟩, w, hz1, hnw⟩)
        exact ⟨htw, t, w, htm, rfl⟩
      · rintro ⟨hz2, t, w, htm, rfl⟩
        have htd₁ := ord_trans hd₁ hmd₁ t htm
        have htd₂ := ord_trans hd₂ hmd₂ t htm
        obtain ⟨w', hw', hu'⟩ := h1.2.1 t htd₁
        have htnS : ¬ Mem t S := fun htS => hmin t htS htm
        have htw' : App p₂ t w' := by
          by_contra hnw
          exact htnS ((hS t).mpr ⟨(mem_binInter_iff hM d₁ d₂ t).mpr ⟨htd₁, htd₂⟩, w', hw', hnw⟩)
        have hwe : w' = w := (h2.2.1 t htd₂).unique htw' hz2
        exact ⟨hwe ▸ hw', t, w, htm, rfl⟩
    have hq₁_fun : ∀ t : M, Mem t m → ∃! w : M, App q₁ t w := fun t htm => by
      obtain ⟨w, hw, hu⟩ := h1.2.1 t (ord_trans hd₁ hmd₁ t htm)
      refine ⟨w, (hq₁ (pair t w)).mpr ⟨hw, t, w, htm, rfl⟩, fun w' hw' => ?_⟩
      exact hu w' ((hq₁ (pair t w')).mp hw').1
    have hy_eq : y₁ = y₂ := hGfun m q₁ y₁ y₂ (hsub₁ m hmd₁) hq₁_fun hG₁ (hq_eq ▸ hG₂)
    exact hm2n (hy_eq ▸ hm2)
  intro s hs₁ hs₂ y
  have hveq : val p₁ s = val p₂ s := by
    by_contra hne; exact hdisagree ⟨s, hs₁, hs₂, hne⟩
  obtain ⟨y₁, hy₁, hu₁⟩ := h1.2.1 s hs₁
  obtain ⟨y₂, hy₂, hu₂⟩ := h2.2.1 s hs₂
  have hv1 : val p₁ s = y₁ := hu₁ _ (app_val p₁ s ⟨y₁, hy₁⟩)
  have hv2 : val p₂ s = y₂ := hu₂ _ (app_val p₂ s ⟨y₂, hy₂⟩)
  have hye : y₁ = y₂ := hv1.symm.trans (hveq.trans hv2)
  exact ⟨fun h => by rw [hu₁ y h, hye]; exact hy₂, fun h => by rw [hu₂ y h, ← hye]; exact hy₁⟩

lemma attempt_eq (hM : M ⊨ ZFC) {δ : M} (hδ : IsOrd δ) (G : M → M → M → Prop)
    (hGfun : ∀ t prev y₁ y₂ : M, Mem t δ → (∀ s : M, Mem s t → ∃! w : M, App prev s w) →
      G t prev y₁ → G t prev y₂ → y₁ = y₂)
    {d p₁ p₂ : M} (hd : IsOrd d) (hsub : Sub d δ)
    (h1 : IsAttempt hM G d p₁) (h2 : IsAttempt hM G d p₂) : p₁ = p₂ := by
  apply ax_ext hM; intro z; constructor
  · intro hz
    obtain ⟨s, y, hs, rfl⟩ := h1.1 z hz
    exact (attempt_unique hM hδ G hGfun hd hd hsub hsub h1 h2 s hs hs y).mp hz
  · intro hz
    obtain ⟨s, y, hs, rfl⟩ := h2.1 z hz
    exact (attempt_unique hM hδ G hGfun hd hd hsub hsub h1 h2 s hs hs y).mpr hz

/-- Full transfinite recursion on an ordinal δ for any L-definable step relation G(ps, t, prev, y). -/
theorem transfiniteRec_exists (hM : M ⊨ ZFC) {n : ℕ} (δ : M) (hδ : IsOrd δ)
    (φG : L.BoundedFormula Empty (n + 3)) (ps : Fin n → M) (G : M → M → M → Prop)
    (hG : ∀ t prev y : M, φG.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ps t) prev) y) ↔ G t prev y)
    (hGtot : ∀ t prev : M, Mem t δ → (∀ s : M, Mem s t → ∃! w : M, App prev s w) → ∃! y : M, G t prev y) :
    ∃ f : M, IsAttempt hM G δ f := by
  have hGfun : ∀ t prev y₁ y₂ : M, Mem t δ → (∀ s : M, Mem s t → ∃! w : M, App prev s w) →
      G t prev y₁ → G t prev y₂ → y₁ = y₂ :=
    fun t prev y₁ y₂ ht hp h1 h2 => (hGtot t prev ht hp).unique h1 h2
  have h_exists_on : ∀ d : M, IsOrd d → Sub d δ → ∃ p : M, IsAttempt hM G d p := by
    intro d₀ hd₀ hsub₀
    by_contra hno
    -- S = {d ∈ succ δ | ¬ ∃ p, IsAttempt G d p}
    obtain ⟨S, hS⟩ := sep_Fm hM (notF (fun k =>
        if hk : n + 1 = k then (hk ▸ (isAttemptFm n φG).ex) else ⊥))
      ps (succ hM δ) (fun d => ¬ ∃ p : M, IsAttempt hM G d p)
      (fun d => by
        rw [realize_notF, dif_pos rfl, BoundedFormula.realize_ex]
        exact not_congr (exists_congr fun p => isAttemptFm_realize hM φG ps G hG d p))
    have hd₀_mem : Mem d₀ (succ hM δ) :=
      (ord_sub_iff hM hd₀ hδ).mp hsub₀ |>.elim
        (fun he => (mem_succ_iff hM δ d₀).mpr (Or.inr he))
        (fun hl => (mem_succ_iff hM δ d₀).mpr (Or.inl hl))
    have hSne : S ≠ emp := fun h => ax_emptyset hM d₀ (h ▸ (hS d₀).mpr ⟨hd₀_mem, hno⟩)
    obtain ⟨m, hmS, hmin⟩ := ord_min hM (ord_succ hM hδ) (fun z hz => ((hS z).mp hz).1) hSne
    obtain ⟨hm_sd, hm_no⟩ := (hS m).mp hmS
    have hm_ord : IsOrd m := ord_mem_isOrd hM (ord_succ hM hδ) hm_sd
    have hm_sub : Sub m δ := by
      rcases (mem_succ_iff hM δ m).mp hm_sd with h | hmeq
      · exact ord_trans hδ h
      · exact hmeq ▸ sub_refl δ
    have hlt_ex : ∀ s : M, Mem s m → ∃! p : M, IsAttempt hM G s p := fun s hsm => by
      have hs_ord := ord_mem_isOrd hM hm_ord hsm
      have hs_sub := sub_trans (ord_trans hm_ord hsm) hm_sub
      have hns : ¬ Mem s S := fun h => hmin s h hsm
      have hex : ∃ p : M, IsAttempt hM G s p := by
        by_contra h
        exact hns ((hS s).mpr ⟨(mem_succ_iff hM δ s).mpr (Or.inl (hm_sub s hsm)), h⟩)
      obtain ⟨p, hp⟩ := hex
      exact ⟨p, hp, fun p' hp' => attempt_eq hM hδ G hGfun hs_ord hs_sub hp' hp⟩
    by_cases hlim : ∀ s : M, Mem s m → Mem (succ hM s) m
    · -- Limit case (includes m = emp!): collect all unique p_s for s ∈ m and take union!
      obtain ⟨Ps, hPs⟩ := repl_exists hM (isAttemptFm n φG) ps m fun s hs => by
        obtain ⟨p, hp, hu⟩ := hlt_ex s hs
        exact ⟨p, (isAttemptFm_realize hM φG ps G hG s p).mpr hp,
          fun p' hp' => hu p' ((isAttemptFm_realize hM φG ps G hG s p').mp hp')⟩
      have hPs_iff : ∀ p : M, Mem p Ps ↔ ∃ s : M, Mem s m ∧ IsAttempt hM G s p := fun p =>
        (hPs p).trans (exists_congr fun s => and_congr_right fun _ => isAttemptFm_realize hM φG ps G hG s p)
      let f := union Ps
      have hf : IsAttempt hM G m f := by
        refine ⟨?_, ?_, ?_⟩
        · intro z hz
          obtain ⟨p, hp, hzp⟩ := (ax_union hM Ps z).mp hz
          obtain ⟨s, hsm, hsp⟩ := (hPs_iff p).mp hp
          obtain ⟨t, y, hts, rfl⟩ := hsp.1 z hzp
          exact ⟨t, y, ord_trans hm_ord hsm t hts, rfl⟩
        · intro s hsm
          have hss : Mem (succ hM s) m := hlim s hsm
          obtain ⟨p, hp, _⟩ := hlt_ex (succ hM s) hss
          have hs_in : Mem s (succ hM s) := (mem_succ_iff hM s s).mpr (Or.inr rfl)
          obtain ⟨y, hsy, _⟩ := hp.2.1 s hs_in
          refine ⟨y, (ax_union hM Ps (pair s y)).mpr ⟨p, (hPs_iff p).mpr ⟨succ hM s, hss, hp⟩, hsy⟩,
            fun y' hy' => ?_⟩
          obtain ⟨p', hp', hsy'⟩ := (ax_union hM Ps (pair s y')).mp hy'
          obtain ⟨s', hs'm, hs'p⟩ := (hPs_iff p').mp hp'
          have hss' : Mem s s' := by
            obtain ⟨t, w, hts', he⟩ := hs'p.1 (pair s y') hsy'
            exact ((ax_pair_inj hM s y' t w).mp he).1 ▸ hts'
          have hiff := attempt_unique hM hδ G hGfun
            (ord_mem_isOrd hM hm_ord hs'm) (ord_mem_isOrd hM hm_ord hss)
            (sub_trans (ord_trans hm_ord hs'm) hm_sub)
            (sub_trans (ord_trans hm_ord hss) hm_sub)
            hs'p hp s hss' hs_in y'
          exact (hp.2.1 s hs_in).unique (hiff.mp hsy') hsy
        · intro s y hsm hsy
          obtain ⟨p, hp, hsy_p⟩ := (ax_union hM Ps (pair s y)).mp hsy
          obtain ⟨s', hs'm, hs'p⟩ := (hPs_iff p).mp hp
          have hss' : Mem s s' := by
            obtain ⟨t, w, hts', he⟩ := hs'p.1 (pair s y) hsy_p
            exact ((ax_pair_inj hM s y t w).mp he).1 ▸ hts'
          obtain ⟨q, hq, hGq⟩ := hs'p.2.2 s y hss' hsy_p
          refine ⟨q, fun z => ?_, hGq⟩
          rw [hq]; constructor
          · rintro ⟨hzp, htw⟩
            exact ⟨(ax_union hM Ps z).mpr ⟨p, hp, hzp⟩, htw⟩
          · rintro ⟨hzf, t, w, hts, rfl⟩
            obtain ⟨p', hp', htw'⟩ := (ax_union hM Ps (pair t w)).mp hzf
            obtain ⟨s'', hs''m, hs''p⟩ := (hPs_iff p').mp hp'
            have hts'' : Mem t s'' := by
              obtain ⟨a, b, ha, he⟩ := hs''p.1 (pair t w) htw'
              exact ((ax_pair_inj hM t w a b).mp he).1 ▸ ha
            have hts' : Mem t s' := ord_trans (ord_mem_isOrd hM hm_ord hs'm) hss' t hts
            have hiff := attempt_unique hM hδ G hGfun
              (ord_mem_isOrd hM hm_ord hs''m) (ord_mem_isOrd hM hm_ord hs'm)
              (sub_trans (ord_trans hm_ord hs''m) hm_sub)
              (sub_trans (ord_trans hm_ord hs'm) hm_sub)
              hs''p hs'p t hts'' hts' w
            exact ⟨hiff.mp htw', t, w, hts, rfl⟩
      exact hm_no ⟨f, hf⟩
    · -- Successor case: m = succ s
      push Not at hlim
      obtain ⟨s, hsm, hns⟩ := hlim
      have hs_ord := ord_mem_isOrd hM hm_ord hsm
      have hm_eq : m = succ hM s := by
        apply ax_ext hM; intro z; rw [mem_succ_iff]; constructor
        · intro hzm
          rcases ord_trichotomy_all hM (ord_mem_isOrd hM hm_ord hzm) (ord_succ hM hs_ord) with he | hlt | hgt
          · exact (hns (he ▸ hzm)).elim
          · exact (mem_succ_iff hM s z).mp hlt
          · exact (hns (ord_trans hm_ord hzm _ hgt)).elim
        · rintro (hzs | rfl)
          · exact ord_trans hm_ord hsm z hzs
          · exact hsm
      obtain ⟨p, hp, _⟩ := hlt_ex s hsm
      obtain ⟨y, hGy, hGu⟩ := hGtot s p (hm_sub s hsm) hp.2.1
      let f := binUnion hM p (sing hM (pair s y))
      have hf : IsAttempt hM G m f := by
        rw [hm_eq]; refine ⟨?_, ?_, ?_⟩
        · intro z hz
          rcases (mem_binUnion_iff hM p (sing hM (pair s y)) z).mp hz with hzp | hzs
          · obtain ⟨t, w, hts, rfl⟩ := hp.1 z hzp
            exact ⟨t, w, (mem_succ_iff hM s t).mpr (Or.inl hts), rfl⟩
          · rw [mem_sing_iff] at hzs
            exact ⟨s, y, (mem_succ_iff hM s s).mpr (Or.inr rfl), hzs⟩
        · intro t ht
          rcases (mem_succ_iff hM s t).mp ht with hts | hts_eq
          · obtain ⟨w, hw, hu⟩ := hp.2.1 t hts
            refine ⟨w, (mem_binUnion_iff hM p (sing hM (pair s y)) (pair t w)).mpr (Or.inl hw),
              fun w' hw' => ?_⟩
            rcases (mem_binUnion_iff hM p (sing hM (pair s y)) (pair t w')).mp hw' with h1 | h2
            · exact hu w' h1
            · rw [mem_sing_iff] at h2
              exact (not_mem_self hM s (((ax_pair_inj hM t w' s y).mp h2).1 ▸ hts)).elim
          · subst hts_eq
            refine ⟨y, (mem_binUnion_iff hM p (sing hM (pair t y)) (pair t y)).mpr
              (Or.inr ((mem_sing_iff hM _ _).mpr rfl)), fun w' hw' => ?_⟩
            rcases (mem_binUnion_iff hM p (sing hM (pair t y)) (pair t w')).mp hw' with h1 | h2
            · obtain ⟨u, w, hut, he⟩ := hp.1 (pair t w') h1
              exact (not_mem_self hM t (((ax_pair_inj hM t w' u w).mp he).1 ▸ hut)).elim
            · rw [mem_sing_iff] at h2
              exact ((ax_pair_inj hM t w' t y).mp h2).2
        · intro t w ht htw
          rcases (mem_succ_iff hM s t).mp ht with hts | hts_eq
          · rcases (mem_binUnion_iff hM p (sing hM (pair s y)) (pair t w)).mp htw with h1 | h2
            · obtain ⟨q, hq, hGq⟩ := hp.2.2 t w hts h1
              refine ⟨q, fun z => ?_, hGq⟩
              rw [hq]; constructor
              · rintro ⟨hzp, htr⟩
                exact ⟨(mem_binUnion_iff hM p (sing hM (pair s y)) z).mpr (Or.inl hzp), htr⟩
              · rintro ⟨hzf, u, v, hut, rfl⟩
                rcases (mem_binUnion_iff hM p (sing hM (pair s y)) (pair u v)).mp hzf with hp1 | hp2
                · exact ⟨hp1, u, v, hut, rfl⟩
                · rw [mem_sing_iff] at hp2
                  have hus : u = s := ((ax_pair_inj hM u v s y).mp hp2).1
                  have hst : Mem s t := hus ▸ hut
                  exact (not_mem_two_cycle hM s t ⟨hst, hts⟩).elim
            · rw [mem_sing_iff] at h2
              exact (not_mem_self hM s (((ax_pair_inj hM t w s y).mp h2).1 ▸ hts)).elim
          · subst hts_eq
            rcases (mem_binUnion_iff hM p (sing hM (pair t y)) (pair t w)).mp htw with h1 | h2
            · obtain ⟨u, v, hut, he⟩ := hp.1 (pair t w) h1
              exact (not_mem_self hM t (((ax_pair_inj hM t w u v).mp he).1 ▸ hut)).elim
            · rw [mem_sing_iff] at h2
              have hwy : w = y := ((ax_pair_inj hM t w t y).mp h2).2
              refine ⟨p, fun z => ?_, hwy ▸ hGy⟩
              constructor
              · intro hzp
                obtain ⟨u, v, hut, rfl⟩ := hp.1 z hzp
                exact ⟨(mem_binUnion_iff hM p (sing hM (pair t y)) _).mpr (Or.inl hzp), u, v, hut, rfl⟩
              · rintro ⟨hzf, u, v, hut, rfl⟩
                rcases (mem_binUnion_iff hM p (sing hM (pair t y)) (pair u v)).mp hzf with hp1 | hp2
                · exact hp1
                · rw [mem_sing_iff] at hp2
                  exact (not_mem_self hM t (((ax_pair_inj hM u v t y).mp hp2).1 ▸ hut)).elim
      exact hm_no ⟨f, hf⟩
  exact h_exists_on δ hδ (sub_refl δ)

/-- Helper: extract FuncOn from IsAttempt whenever values lie in cod. -/
lemma funcOn_of_attempt {hM : M ⊨ ZFC} {G : M → M → M → Prop} {δ f cod : M}
    (hf : IsAttempt hM G δ f) (hcod : ∀ t y : M, Mem t δ → App f t y → Mem y cod) :
    FuncOn f δ cod := fun t ht => by
  obtain ⟨y, hy, hu⟩ := hf.2.1 t ht
  exact ⟨y, hcod t y ht hy, hy, hu⟩

lemma mem_funSpace_of_attempt {hM : M ⊨ ZFC} {G : M → M → M → Prop} {δ f cod : M}
    (hf : IsAttempt hM G δ f) (hcod : ∀ t y : M, Mem t δ → App f t y → Mem y cod) :
    Mem f (funSpace hM δ cod) :=
  (mem_funSpace_iff hM δ cod f).mpr ⟨fun z hz => by
    obtain ⟨t, y, ht, rfl⟩ := hf.1 z hz
    exact (pair_mem_prod_iff hM δ cod t y).mpr ⟨ht, hcod t y ht hz⟩,
    funcOn_of_attempt hf hcod⟩

/-- Simple recursion on om with base a₀ ∈ X and step function s ∈ funSpace X X. -/
theorem natRec_exists (hM : M ⊨ ZFC) (X a₀ s : M) (ha₀ : Mem a₀ X)
    (hs : FuncOn s X X) :
    ∃ f : M, Mem f (funSpace hM om X) ∧ val f emp = a₀ ∧
      ∀ k : M, Mem k om → val f (succ hM k) = val s (val f k) := by
  let φ : L.BoundedFormula Empty 6 :=
    (orF
      (andF (eqF (varT 3) empT) (eqF (varT 5) (varT 0)))
      (orF
        (andF (notF (eqF (varT 3) empT))
          (exIn (varT 3) fun k => andF
            (allF fun z => iffF (memF (varT z) (varT 3))
              (orF (memF (varT z) (varT k)) (eqF (varT z) (varT k))))
            (exIn (varT 2) fun x => andF (app (varT 4) (varT k) (varT x)) (app (varT 1) (varT x) (varT 5)))))
        (andF (notF (eqF (varT 3) empT))
          (andF (eqF (varT 5) (varT 0))
            (notF (exIn (varT 3) fun k => andF
              (allF fun z => iffF (memF (varT z) (varT 3))
                (orF (memF (varT z) (varT k)) (eqF (varT z) (varT k))))
              (exIn (varT 2) fun x => app (varT 4) (varT k) (varT x)))))))) 6
  let G : M → M → M → Prop := fun t prev y =>
    (t = emp ∧ y = a₀) ∨
    (t ≠ emp ∧ ∃ k : M, Mem k t ∧ t = succ hM k ∧ ∃ x : M, Mem x X ∧ App prev k x ∧ App s x y) ∨
    (t ≠ emp ∧ y = a₀ ∧ ¬ ∃ k : M, Mem k t ∧ t = succ hM k ∧ ∃ x : M, Mem x X ∧ App prev k x)
  have hG : ∀ t prev y : M,
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![a₀, s, X] t) prev) y) ↔ G t prev y := by
    intro t prev y
    simp only [φ, G, exIn, realize_orF, realize_andF, realize_notF, realize_eqF,
      realize_empT, realize_exF, realize_allF, realize_iffF, realize_memF, realize_app,
      realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
      realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (3:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
      realize_varT_lt (show (1:ℕ) < 8 by omega), realize_varT_lt (show (2:ℕ) < 8 by omega),
      realize_varT_lt (show (3:ℕ) < 8 by omega), realize_varT_lt (show (4:ℕ) < 8 by omega),
      realize_varT_lt (show (5:ℕ) < 8 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
      realize_varT_lt (show (7:ℕ) < 8 by omega),
      realize_varT_lt (show (1:ℕ) < 9 by omega), realize_varT_lt (show (4:ℕ) < 9 by omega),
      realize_varT_lt (show (5:ℕ) < 9 by omega), realize_varT_lt (show (6:ℕ) < 9 by omega),
      realize_varT_lt (show (7:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 9 by omega),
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
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
      snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
      snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
      snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
      snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
      snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
      snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
      snoc_eq]
    have h0 : (![a₀, s, X] : Fin 3 → M) ⟨0, by omega⟩ = a₀ := rfl
    have h1 : (![a₀, s, X] : Fin 3 → M) ⟨1, by omega⟩ = s := rfl
    have h2 : (![a₀, s, X] : Fin 3 → M) ⟨2, by omega⟩ = X := rfl
    simp only [h0, h1, h2]
    refine or_congr Iff.rfl (or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr_right fun _ => not_congr ?_))
    · refine exists_congr fun k => and_congr_right fun _ => and_congr ?_ Iff.rfl
      exact ⟨fun h => ax_ext hM t (succ hM k) fun z => (h z).trans (mem_succ_iff hM k z).symm,
        fun he z => by rw [he]; exact mem_succ_iff hM k z⟩
    · refine exists_congr fun k => and_congr_right fun _ => and_congr ?_ Iff.rfl
      exact ⟨fun h => ax_ext hM t (succ hM k) fun z => (h z).trans (mem_succ_iff hM k z).symm,
        fun he z => by rw [he]; exact mem_succ_iff hM k z⟩
  have hGtot : ∀ t prev : M, Mem t om → (∀ r : M, Mem r t → ∃! w : M, App prev r w) →
      ∃! y : M, G t prev y := by
    intro t prev ht hpf
    by_cases hte : t = emp
    · refine ⟨a₀, Or.inl ⟨hte, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨_, rfl⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ <;> [rfl; exact (hne hte).elim; exact (hne hte).elim]
    · by_cases hex : ∃ k : M, Mem k t ∧ t = succ hM k ∧ ∃ x : M, Mem x X ∧ App prev k x
      · obtain ⟨k, hkt, hts, x, hxX, hkx⟩ := hex
        obtain ⟨y, _, hsy, hsu⟩ := hs x hxX
        refine ⟨y, Or.inr (Or.inl ⟨hte, k, hkt, hts, x, hxX, hkx, hsy⟩), fun y' hy' => ?_⟩
        rcases hy' with ⟨he, _⟩ | ⟨_, k', hk't, hts', x', hx'X, hk'x', hsy'⟩ | ⟨_, _, hno⟩
        · exact (hte he).elim
        · have hke : k' = k := succ_inj hM (ord_mem_isOrd hM (om_isOrd hM) (ord_trans (om_isOrd hM) ht k' hk't))
            (ord_mem_isOrd hM (om_isOrd hM) (ord_trans (om_isOrd hM) ht k hkt)) (hts'.symm.trans hts)
          rw [hke] at hk't hk'x'
          have hxe : x' = x := (hpf k hkt).unique hk'x' hkx
          exact hsu y' (hxe ▸ hsy')
        · exact (hno ⟨k, hkt, hts, x, hxX, hkx⟩).elim
      · refine ⟨a₀, Or.inr (Or.inr ⟨hte, rfl, hex⟩), fun y' hy' => ?_⟩
        rcases hy' with ⟨he, _⟩ | ⟨_, k, hkt, hts, x, hxX, hkx, _⟩ | ⟨_, rfl, _⟩
        · exact (hte he).elim
        · exact (hex ⟨k, hkt, hts, x, hxX, hkx⟩).elim
        · rfl
  obtain ⟨f, hf⟩ := transfiniteRec_exists hM om (om_isOrd hM) φ ![a₀, s, X] G hG hGtot
  have hcod : ∀ t y : M, Mem t om → App f t y → Mem y X := by
    let ψ : Fm := allF fun y => impF (app (varT 0) (varT 2) (varT y)) (memF (varT y) (varT 1))
    refine fun t y ht hy => om_induct hM ψ ![f, X] (fun t => ∀ y : M, App f t y → Mem y X) ?_ ?_ ?_ t ht y hy
    · intro k; simp [ψ,
        show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
        show (3:ℕ) < 4 by omega,
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
        snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
        snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
        snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega)]
    · intro y hy
      obtain ⟨q, _, hG0⟩ := hf.2.2 emp y (om_zero hM) hy
      rcases hG0 with ⟨_, rfl⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
      · exact ha₀
      · exact (hne rfl).elim
      · exact (hne rfl).elim
    · intro k hk ih y hy
      have hsk := om_succ_mem hM hk
      obtain ⟨q, hq, hGs⟩ := hf.2.2 (succ hM k) y hsk hy
      rcases hGs with ⟨he, _⟩ | ⟨_, k', hk's, hss', x, hxX, hkx, hsy⟩ | ⟨_, rfl, hno⟩
      · exact (succ_ne_emp hM k he).elim
      · exact (val_eq_of_app hs hxX hsy) ▸ val_mem_cod hs hxX
      · exact ha₀
  have hf_mem := mem_funSpace_of_attempt hf hcod
  have hff := ((mem_funSpace_iff hM om X f).mp hf_mem).2
  refine ⟨f, hf_mem, ?_, ?_⟩
  · obtain ⟨q, _, hG0⟩ := hf.2.2 emp (val f emp) (om_zero hM) (app_val_of_funcOn hff (om_zero hM))
    rcases hG0 with ⟨_, he⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ <;> [exact he; exact (hne rfl).elim; exact (hne rfl).elim]
  · intro k hk
    have hsk := om_succ_mem hM hk
    have hfk_mem : Mem (val f k) X := val_mem_cod hff hk
    obtain ⟨q, hq, hGs⟩ := hf.2.2 (succ hM k) (val f (succ hM k)) hsk (app_val_of_funcOn hff hsk)
    have hkin : Mem k (succ hM k) := (mem_succ_iff hM k k).mpr (Or.inr rfl)
    have hq_k : App q k (val f k) := (hq (pair k (val f k))).mpr
      ⟨app_val_of_funcOn hff hk, k, val f k, hkin, rfl⟩
    rcases hGs with ⟨he, _⟩ | ⟨_, k', hk's, hss', x, hxX, hkx, hsy⟩ | ⟨_, _, hno⟩
    · exact (succ_ne_emp hM k he).elim
    · have hke : k' = k := succ_inj hM (ord_mem_isOrd hM (om_isOrd hM) (ord_trans (om_isOrd hM) hsk k' hk's))
        (ord_mem_isOrd hM (om_isOrd hM) hk) hss'.symm
      rw [hke] at hk's hkx
      have hfq : App f k x := ((hq (pair k x)).mp hkx).1
      have hxe : x = val f k := val_eq_of_app hff hk hfq |>.symm
      exact (val_eq_of_app hs hfk_mem (hxe ▸ hsy)).symm
    · exact (hno ⟨k, hkin, rfl, val f k, hfk_mem, hq_k⟩).elim

/-- Mostowski collapse: given any set A, strict well-order R on A, and ωA = hartogs A,
    produces an ordinal α ∈ ωA and an order-isomorphism e : α ≃ (A, R). -/
theorem mostowski_collapse (hM : M ⊨ ZFC) (A R ωA : M) (hωA : IsHartogs A ωA)
    (hR_sub : Sub R (prod hM A A))
    (hR_trich : ∀ x y : M, Mem x A → Mem y A → x = y ∨ Mem (pair x y) R ∨ Mem (pair y x) R)
    (hR_wf : ∀ S : M, Sub S A → S ≠ emp →
      ∃ m : M, Mem m S ∧ ∀ w : M, Mem w S → ¬ Mem (pair w m) R) :
    ∃ α e : M, Mem α ωA ∧ IsOrd α ∧ BijOn_M e α A ∧
      ∀ i j : M, Mem i α → Mem j α → (Mem i j ↔ Mem (pair (val e i) (val e j)) R) := by
  -- G(t, prev, y) := (y ∈ A ∧ (∀ w, (∃ s ∈ t, pair s w ∈ prev) → w ≠ y) ∧
  --                   ∀ w ∈ A, (∀ u, (∃ s ∈ t, pair s u ∈ prev) → u ≠ w) → ¬ Mem (pair w y) R)
  --                  ∨ (¬ (∃ w ∈ A, ∀ u, (∃ s ∈ t, pair s u ∈ prev) → u ≠ w) ∧ y = A)
  let inRan : Fm := exIn (varT 2) fun s => app (varT 3) (varT s) (varT 5) -- not used directly; write cleanly
  let _ := inRan
  -- params: 0=A, 1=R; inputs: 2=t, 3=prev, 4=y
  let notInRan (v : ℕ) : Fm := notF (exIn (varT 2) fun s => app (varT 3) (varT s) (varT v))
  let φ : L.BoundedFormula Empty 5 :=
    (orF
      (andF (memF (varT 4) (varT 0))
        (andF (notInRan 4)
          (allIn (varT 0) fun w => impF (notInRan w) (notF (memF (pairT (varT w) (varT 4)) (varT 1))))))
      (andF (notF (exIn (varT 0) fun w => notInRan w)) (eqF (varT 4) (varT 0)))) 5
  let G : M → M → M → Prop := fun t prev y =>
    (Mem y A ∧ (¬ ∃ s : M, Mem s t ∧ App prev s y) ∧
      ∀ w : M, Mem w A → (¬ ∃ s : M, Mem s t ∧ App prev s w) → ¬ Mem (pair w y) R) ∨
    ((¬ ∃ w : M, Mem w A ∧ ¬ ∃ s : M, Mem s t ∧ App prev s w) ∧ y = A)
  have hG : ∀ t prev y : M,
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![A, R] t) prev) y) ↔ G t prev y := by
    intro t prev y
    simp only [φ, G, notInRan, exIn, allIn, realize_orF, realize_andF, realize_notF,
      realize_memF, realize_eqF, realize_allF, realize_impF, realize_exF, realize_pairT,
      realize_app,
      realize_varT_lt (show (0:ℕ) < 5 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
      realize_varT_lt (show (2:ℕ) < 5 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
      realize_varT_lt (show (4:ℕ) < 5 by omega),
      realize_varT_lt (show (0:ℕ) < 6 by omega), realize_varT_lt (show (1:ℕ) < 6 by omega),
      realize_varT_lt (show (2:ℕ) < 6 by omega), realize_varT_lt (show (3:ℕ) < 6 by omega),
      realize_varT_lt (show (4:ℕ) < 6 by omega), realize_varT_lt (show (5:ℕ) < 6 by omega),
      realize_varT_lt (show (2:ℕ) < 7 by omega), realize_varT_lt (show (3:ℕ) < 7 by omega),
      realize_varT_lt (show (5:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 7 by omega),
      snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
      snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
      snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
      snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
      snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
      snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
      snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
      snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
      snoc_lt _ _ (show (0:ℕ) < 6 by omega) (show (0:ℕ) < 5 by omega),
      snoc_lt _ _ (show (1:ℕ) < 6 by omega) (show (1:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 6 by omega) (show (2:ℕ) < 5 by omega),
      snoc_lt _ _ (show (3:ℕ) < 6 by omega) (show (3:ℕ) < 5 by omega),
      snoc_lt _ _ (show (4:ℕ) < 6 by omega) (show (4:ℕ) < 5 by omega),
      snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
      snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
      snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
      snoc_eq]
    have h0 : (![A, R] : Fin 2 → M) ⟨0, by omega⟩ = A := rfl
    have h1 : (![A, R] : Fin 2 → M) ⟨1, by omega⟩ = R := rfl
    simp only [h0, h1]
  have hGtot : ∀ t prev : M, Mem t ωA → (∀ r : M, Mem r t → ∃! w : M, App prev r w) →
      ∃! y : M, G t prev y := by
    intro t prev _ _
    obtain ⟨S, hS⟩ := sep_Fm hM (notF (exIn (varT 0) fun s => app (varT 1) (varT s) (varT 2)))
      ![t, prev] A (fun w => ¬ ∃ s : M, Mem s t ∧ App prev s w)
      (fun w => by
        simp [exIn,
          show (0:ℕ) < 4 by omega, show (1:ℕ) < 4 by omega, show (2:ℕ) < 4 by omega,
          show (3:ℕ) < 4 by omega,
          snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
          snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
          snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
          snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
          snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega)])
    by_cases hSe : S = emp
    · have hno : ¬ ∃ w : M, Mem w A ∧ ¬ ∃ s : M, Mem s t ∧ App prev s w := by
        rintro ⟨w, hw⟩; exact ax_emptyset hM w (hSe ▸ (hS w).mpr hw)
      refine ⟨A, Or.inr ⟨hno, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨hyA, hyn, _⟩ | ⟨_, rfl⟩
      · exact (hno ⟨y, hyA, hyn⟩).elim
      · rfl
    · obtain ⟨m, hmS, hmin⟩ := hR_wf S (fun w hw => ((hS w).mp hw).1) hSe
      obtain ⟨hmA, hmn⟩ := (hS m).mp hmS
      refine ⟨m, Or.inl ⟨hmA, hmn, fun w hwA hwn => hmin w ((hS w).mpr ⟨hwA, hwn⟩)⟩, fun y hy => ?_⟩
      rcases hy with ⟨hyA, hyn, hymin⟩ | ⟨hno, _⟩
      · rcases hR_trich y m hyA hmA with rfl | hym | hmy
        · rfl
        · exact (hmin y ((hS y).mpr ⟨hyA, hyn⟩) hym).elim
        · exact (hymin m hmA hmn hmy).elim
      · exact (hno ⟨m, hmA, hmn⟩).elim
  obtain ⟨f, hf⟩ := transfiniteRec_exists hM ωA hωA.1 φ ![A, R] G hG hGtot
  -- Must hit A at some α ∈ ωA, otherwise f injects ωA into A!
  have hhit : ∃ α : M, Mem α ωA ∧ App f α A := by
    by_contra hno; push Not at hno
    have hcod : ∀ t y : M, Mem t ωA → App f t y → Mem y A := fun t y ht hy => by
      obtain ⟨q, _, hGt⟩ := hf.2.2 t y ht hy
      rcases hGt with ⟨hyA, _⟩ | ⟨_, rfl⟩
      · exact hyA
      · exact (hno t ht hy).elim
    have hf_mem := mem_funSpace_of_attempt hf hcod
    have hff := ((mem_funSpace_iff hM ωA A f).mp hf_mem).2
    refine hωA.2.1 ⟨f, hff, fun i hi j hj x _ hix hjx => ?_⟩
    rcases ord_trichotomy hωA.1 hi hj with rfl | hij | hji
    · rfl
    · obtain ⟨q, hq, hGj⟩ := hf.2.2 j x hj hjx
      rcases hGj with ⟨_, hjn, _⟩ | ⟨_, rfl⟩
      · exact (hjn ⟨i, hij, (hq (pair i x)).mpr ⟨hix, i, x, hij, rfl⟩⟩).elim
      · exact (hno j hj hjx).elim
    · obtain ⟨q, hq, hGi⟩ := hf.2.2 i x hi hix
      rcases hGi with ⟨_, hin, _⟩ | ⟨_, rfl⟩
      · exact (hin ⟨j, hji, (hq (pair j x)).mpr ⟨hjx, j, x, hji, rfl⟩⟩).elim
      · exact (hno i hi hix).elim
  obtain ⟨T, hT⟩ := sep_Fm hM (app (varT 0) (varT 2) (varT 1)) ![f, A] ωA (fun t => App f t A)
    (fun t => by
      simp [show (0:ℕ) < 3 by omega, show (1:ℕ) < 3 by omega, show (2:ℕ) < 3 by omega,
        snoc_lt _ _ (show (0:ℕ) < 2 by omega) (show (0:ℕ) < 1 by omega),
        snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
        snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega)])
  have hTne : T ≠ emp := by
    obtain ⟨α₀, hα₀, hA₀⟩ := hhit
    exact fun h => ax_emptyset hM α₀ (h ▸ (hT α₀).mpr ⟨hα₀, hA₀⟩)
  obtain ⟨α, hαT, hαmin⟩ := ord_min hM hωA.1 (fun z hz => ((hT z).mp hz).1) hTne
  obtain ⟨hαω, hαA⟩ := (hT α).mp hαT
  have hα_ord := ord_mem_isOrd hM hωA.1 hαω
  have hcod : ∀ t y : M, Mem t α → App f t y → Mem y A := fun t y ht hy => by
    have htω := ord_trans hωA.1 hαω t ht
    obtain ⟨q, _, hGt⟩ := hf.2.2 t y htω hy
    rcases hGt with ⟨hyA, _⟩ | ⟨_, rfl⟩
    · exact hyA
    · exact (hαmin t ((hT t).mpr ⟨htω, hy⟩) ht).elim
  obtain ⟨qα, hqα, hGα⟩ := hf.2.2 α A hαω hαA
  have hsurj : ∀ w : M, Mem w A → ∃ s : M, Mem s α ∧ App f s w := fun w hwA => by
    rcases hGα with ⟨hAA, _, _⟩ | ⟨hno, _⟩
    · exact (not_mem_self hM A hAA).elim
    · by_contra hn; push Not at hn
      exact hno ⟨w, hwA, fun ⟨s, hs, hsw⟩ => hn s hs ((hqα (pair s w)).mp hsw).1⟩
  have he_iff : ∀ t y : M, Mem t α → (App qα t y ↔ App f t y) := fun t y ht => by
    unfold App; rw [hqα]; exact ⟨And.left, fun h => ⟨h, t, y, ht, rfl⟩⟩
  have hqα_sub : Sub qα (prod hM α A) := fun z hz => by
    obtain ⟨hfz, t, w, htα, rfl⟩ := (hqα z).mp hz
    exact (pair_mem_prod_iff hM α A t w).mpr ⟨htα, hcod t w htα hfz⟩
  have hqα_fun : FuncOn qα α A := fun t ht => by
    obtain ⟨y, hy, hu⟩ := hf.2.1 t (ord_trans hωA.1 hαω t ht)
    exact ⟨y, hcod t y ht hy, (he_iff t y ht).mpr hy, fun y' hy' => hu y' ((he_iff t y' ht).mp hy')⟩
  have hqα_inj : InjOn_M qα α A := ⟨hqα_fun, fun i hi j hj x _ hix hjx => by
    have hix' := (he_iff i x hi).mp hix
    have hjx' := (he_iff j x hj).mp hjx
    rcases ord_trichotomy hα_ord hi hj with rfl | hij | hji
    · rfl
    · obtain ⟨q, hq, hGj⟩ := hf.2.2 j x (ord_trans hωA.1 hαω j hj) hjx'
      rcases hGj with ⟨_, hjn, _⟩ | ⟨_, hxjA⟩
      · exact (hjn ⟨i, hij, (hq (pair i x)).mpr ⟨hix', i, x, hij, rfl⟩⟩).elim
      · exact (not_mem_self hM A (hxjA ▸ hcod j x hj hjx')).elim
    · obtain ⟨q, hq, hGi⟩ := hf.2.2 i x (ord_trans hωA.1 hαω i hi) hix'
      rcases hGi with ⟨_, hin, _⟩ | ⟨_, hxiA⟩
      · exact (hin ⟨j, hji, (hq (pair j x)).mpr ⟨hjx', j, x, hji, rfl⟩⟩).elim
      · exact (not_mem_self hM A (hxiA ▸ hcod i x hi hix')).elim⟩
  have hqα_bij : BijOn_M qα α A := ⟨hqα_inj, fun w hwA => by
    obtain ⟨s, hs, hsw⟩ := hsurj w hwA
    exact ⟨s, hs, (he_iff s w hs).mpr hsw⟩⟩
  have hmono : ∀ i j : M, Mem i α → Mem j α → Mem i j → Mem (pair (val qα i) (val qα j)) R := by
    intro i j hi hj hij
    set xi := val qα i
    set xj := val qα j
    have hxiA := val_mem_cod hqα_fun hi
    have hxjA := val_mem_cod hqα_fun hj
    have hfi : App f i xi := (he_iff i xi hi).mp (app_val_of_funcOn hqα_fun hi)
    have hfj : App f j xj := (he_iff j xj hj).mp (app_val_of_funcOn hqα_fun hj)
    obtain ⟨qi, hqi, hGi⟩ := hf.2.2 i xi (ord_trans hωA.1 hαω i hi) hfi
    obtain ⟨qj, hqj, hGj⟩ := hf.2.2 j xj (ord_trans hωA.1 hαω j hj) hfj
    have hxi_ne_xj : xi ≠ xj := fun he => by
      have := hqα_inj.2 i hi j hj xi hxiA (app_val_of_funcOn hqα_fun hi)
        (he ▸ app_val_of_funcOn hqα_fun hj)
      exact not_mem_self hM i (this ▸ hij)
    rcases hR_trich xi xj hxiA hxjA with he | hlt | hgt
    · exact (hxi_ne_xj he).elim
    · exact hlt
    · rcases hGi with ⟨_, _, himin⟩ | ⟨_, hxiA_eq⟩
      · have hxj_nin : ¬ ∃ s : M, Mem s i ∧ App qi s xj := by
          rintro ⟨s, hsi, hsxj⟩
          have hsα := ord_trans hα_ord hi s hsi
          have hfs := hqα_inj.2 s hsα j hj xj hxjA
            ((he_iff s xj hsα).mpr ((hqi (pair s xj)).mp hsxj).1)
            (app_val_of_funcOn hqα_fun hj)
          exact not_mem_two_cycle hM s i ⟨hsi, hfs ▸ hij⟩
        exact (himin xj hxjA hxj_nin hgt).elim
      · exact (not_mem_self hM A (hxiA_eq ▸ hxiA)).elim
  refine ⟨α, qα, hαω, hα_ord, hqα_bij, fun i j hi hj => ⟨hmono i j hi hj, fun hR => ?_⟩⟩
  rcases ord_trichotomy hα_ord hi hj with rfl | hij | hji
  · obtain ⟨m, hm, hmin⟩ := hR_wf (sing hM (val qα i))
      (fun w hw => by rw [mem_sing_iff] at hw; exact hw ▸ val_mem_cod hqα_fun hi)
      (fun h => ax_emptyset hM _ (h ▸ (mem_sing_iff hM _ _).mpr rfl))
    rw [mem_sing_iff] at hm; subst hm
    exact (hmin _ ((mem_sing_iff hM _ _).mpr rfl) hR).elim
  · exact hij
  · have hrev := hmono j i hj hi hji
    let s := upair hM (val qα i) (val qα j)
    have hs_sub : Sub s A := fun w hw => by
      rcases (mem_upair_iff hM _ _ w).mp hw with rfl | rfl
      · exact val_mem_cod hqα_fun hi
      · exact val_mem_cod hqα_fun hj
    have hs_ne : s ≠ emp := fun h => ax_emptyset hM (val qα i) (h ▸ (mem_upair_iff hM _ _ (val qα i)).mpr (Or.inl rfl))
    obtain ⟨m, hm, hmin⟩ := hR_wf s hs_sub hs_ne
    rcases (mem_upair_iff hM _ _ m).mp hm with rfl | rfl
    · exact (hmin _ ((mem_upair_iff hM _ _ _).mpr (Or.inr rfl)) hrev).elim
    · exact (hmin _ ((mem_upair_iff hM _ _ _).mpr (Or.inl rfl)) hR).elim

end OrdinalsM

end Erdos1170V2
