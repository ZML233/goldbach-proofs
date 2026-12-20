import Mathlib
open scoped Polynomial
open Polynomial

private noncomputable def rootPoly {n : ℕ} (r : Fin (n+1) → ℝ) : ℝ[X] :=
  ∏ j : Fin (n+1), (X - Polynomial.C (r j))

private theorem derivative_roots_interlace (n : ℕ) (r : Fin (n+1) → ℝ) (hr : Antitone r) :
    ∃ s : Fin n → ℝ,
      (∀ i, r i.succ ≤ s i ∧ s i ≤ r i.castSucc) ∧
      (∀ i, r i.succ < r i.castSucc → r i.succ < s i ∧ s i < r i.castSucc) ∧
      (∀ i, r i.castSucc = r i.succ → s i = r i.castSucc) ∧
      (rootPoly r).derivative =
        Polynomial.C ((n:ℝ)+1) * ∏ i : Fin n, (X - Polynomial.C (s i)) := by
  classical
  have hPmonic : (rootPoly r).Monic := by
    rw [rootPoly]
    exact Polynomial.monic_prod_X_sub_C r Finset.univ
  have hPdeg : (rootPoly r).natDegree = n + 1 := by
    rw [rootPoly]
    simp
  have hProots : (rootPoly r).roots = (Finset.univ : Finset (Fin (n+1))).val.map r := by
    rw [rootPoly, Finset.prod_eq_multiset_prod]
    have hmap : (Finset.univ : Finset (Fin (n+1))).val.map (fun j => X - Polynomial.C (r j))
        = ((Finset.univ : Finset (Fin (n+1))).val.map r).map (fun a => X - Polynomial.C a) := by
      rw [Multiset.map_map]
      rfl
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  have hcount_r : ∀ x : ℝ,
      ((Finset.univ : Finset (Fin (n+1))).val.map r).count x
        = ((Finset.univ.filter (fun j : Fin (n+1) => x = r j)).card) := by
    intro x
    rw [Multiset.count_map]
    rfl
  have hrm : ∀ x : ℝ, (rootPoly r).rootMultiplicity x
      = ((Finset.univ : Finset (Fin (n+1))).val.map r).count x := by
    intro x
    rw [← Polynomial.count_roots, hProots]
  have hP'ne : (rootPoly r).derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero, hPdeg]
    omega
  have hP'deg : (rootPoly r).derivative.natDegree = n := by
    rw [Polynomial.natDegree_derivative, hPdeg]
    omega
  have hP'lead : (rootPoly r).derivative.leadingCoeff = (n:ℝ)+1 := by
    rw [Polynomial.leadingCoeff_derivative, hPmonic.leadingCoeff, hPdeg]
    push_cast
    ring
  have hrm_deriv : ∀ x : ℝ,
      (rootPoly r).rootMultiplicity x - 1 ≤ (rootPoly r).derivative.rootMultiplicity x :=
    fun x => Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity (rootPoly r) x
  have h_ex : ∀ i : Fin n, ∃ z : ℝ,
      r i.succ ≤ z ∧ z ≤ r i.castSucc ∧ (rootPoly r).derivative.IsRoot z ∧
      (r i.succ < r i.castSucc → r i.succ < z ∧ z < r i.castSucc) ∧
      (r i.castSucc = r i.succ → z = r i.castSucc) := by
    intro i
    have hle : r i.succ ≤ r i.castSucc := hr (Fin.castSucc_le_succ i)
    by_cases h : r i.succ < r i.castSucc
    · have hPtop : (rootPoly r).eval (r i.castSucc) = 0 := by
        rw [rootPoly, Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
        simp
      have hPbot : (rootPoly r).eval (r i.succ) = 0 := by
        rw [rootPoly, Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i.succ)
        simp
      obtain ⟨z, hzI, hzder⟩ := exists_deriv_eq_zero h ((rootPoly r).continuous.continuousOn) (hPbot.trans hPtop.symm)
      have hzroot : (rootPoly r).derivative.IsRoot z := by
        rw [Polynomial.IsRoot, ← Polynomial.deriv]
        exact hzder
      exact ⟨z, le_of_lt hzI.1, le_of_lt hzI.2, hzroot, fun _ => hzI,
        fun heq => absurd h (by rw [heq]; exact lt_irrefl _)⟩
    · have heq : r i.succ = r i.castSucc := le_antisymm hle (le_of_not_gt h)
      have hne : i.castSucc ≠ i.succ := by
        intro hh
        have hv := congrArg Fin.val hh
        simp at hv
      have hsub : ({i.castSucc, i.succ} : Finset (Fin (n+1))) ⊆
          Finset.univ.filter (fun j : Fin (n+1) => r i.castSucc = r j) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with rfl | rfl
        · rfl
        · exact heq.symm
      have hcard2 : ({i.castSucc, i.succ} : Finset (Fin (n+1))).card = 2 := by
        rw [Finset.card_insert_of_notMem]
        · simp
        · simp [hne]
      have hge2 : 2 ≤ ((Finset.univ.filter (fun j : Fin (n+1) => r i.castSucc = r j)).card) := by
        rw [← hcard2]
        exact Finset.card_le_card hsub
      have hcnt2 : 2 ≤ ((Finset.univ : Finset (Fin (n+1))).val.map r).count (r i.castSucc) := by
        rw [hcount_r]
        exact hge2
      have hrm2 : 2 ≤ (rootPoly r).rootMultiplicity (r i.castSucc) := by
        rw [hrm]
        exact hcnt2
      have hderivmult := hrm_deriv (r i.castSucc)
      have hroot : (rootPoly r).derivative.IsRoot (r i.castSucc) := by
        rw [← Polynomial.rootMultiplicity_pos hP'ne]
        omega
      exact ⟨r i.castSucc, le_of_eq heq, le_rfl, hroot,
        fun hst => absurd hst (not_lt_of_ge (le_of_eq heq.symm)), fun _ => rfl⟩
  choose s hs_le0 hs_ge0 hs_root hs_strict hs_eq using h_ex
  have hs_le : ∀ i, r i.succ ≤ s i ∧ s i ≤ r i.castSucc := fun i => ⟨hs_le0 i, hs_ge0 i⟩
  let m : Multiset ℝ := (Finset.univ : Finset (Fin n)).val.map s
  have hmcount : ∀ x : ℝ, m.count x =
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => x = s i)).card := by
    intro x
    rw [show m = (Finset.univ : Finset (Fin n)).val.map s from rfl, Multiset.count_map]
    rfl
  have hm_le : m ≤ (rootPoly r).derivative.roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Polynomial.count_roots]
    by_cases hx : ∃ j : Fin (n+1), x = r j
    · obtain ⟨j, hxj⟩ := hx
      let A : Finset (Fin (n+1)) := Finset.univ.filter (fun k : Fin (n+1) => x = r k)
      let Pset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x = s i)
      let E : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => r i.castSucc = x ∧ r i.succ = x)
      have hPset_eq_E : Pset = E := by
        apply Finset.ext
        intro i
        constructor
        · intro hi
          rw [Finset.mem_filter] at hi
          obtain ⟨_, hsi⟩ := hi
          have hnstrict : ¬ r i.succ < r i.castSucc := by
            intro hst
            have hlt := hs_strict i hst
            rcases Fin.succ_le_or_le_castSucc j i with hji | hji
            · have hrle : r j ≤ r i.succ := hr hji
              linarith [hxj, hsi, hlt.1, hlt.2, hrle]
            · have hrle : r i.castSucc ≤ r j := hr hji
              linarith [hxj, hsi, hlt.1, hlt.2, hrle]
          have heq : r i.succ = r i.castSucc := le_antisymm (hr (Fin.castSucc_le_succ i)) (le_of_not_gt hnstrict)
          have hcs : r i.castSucc = x := (hs_eq i heq.symm).symm.trans hsi.symm
          have hsucc : r i.succ = x := heq.trans hcs
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hcs, hsucc⟩
        · intro hi
          rw [Finset.mem_filter] at hi
          obtain ⟨_, hcs, hsucc⟩ := hi
          have heq : r i.castSucc = r i.succ := hcs.trans hsucc.symm
          have hs := hs_eq i heq
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hs, hcs]
      have hAne : A.Nonempty := ⟨j, by simp [A, hxj]⟩
      let jmax := A.max' hAne
      have hjmax_mem : jmax ∈ A := Finset.max'_mem A hAne
      have hjmax_max : ∀ a ∈ A, a ≤ jmax := fun a ha => Finset.le_max' A a ha
      have himg_sub : E.image Fin.castSucc ⊆ A.erase jmax := by
        intro a ha
        rw [Finset.mem_image] at ha
        obtain ⟨i, hiE, rfl⟩ := ha
        rw [Finset.mem_erase]
        have hiE' := (Finset.mem_filter.mp hiE).2
        obtain ⟨hcs, hsucc⟩ := hiE'
        constructor
        · intro hEq
          have hsucc_mem : i.succ ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hsucc.symm
          have hle : i.succ ≤ jmax := hjmax_max _ hsucc_mem
          have hlt : i.castSucc < i.succ := (Fin.castSucc_lt_succ_iff).mpr (le_refl i)
          rw [← hEq] at hle
          exact (not_lt_of_ge hle) hlt
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcs.symm
      have hcardimg : (E.image Fin.castSucc).card = E.card :=
        Finset.card_image_of_injective E (Fin.castSucc_injective n)
      have hcardE_le : E.card ≤ (A.erase jmax).card := by
        rw [← hcardimg]
        exact Finset.card_le_card himg_sub
      have hApos : 0 < A.card := Finset.card_pos.mpr hAne
      have hE_le : E.card ≤ A.card - 1 := by
        have hh := hcardE_le
        rw [Finset.card_erase_of_mem hjmax_mem] at hh
        omega
      have hmcount_x : m.count x = E.card := by
        rw [hmcount x]
        change Pset.card = E.card
        rw [hPset_eq_E]
      have hcntA : A.card = ((Finset.univ : Finset (Fin (n+1))).val.map r).count x := (hcount_r x).symm
      calc m.count x = E.card := hmcount_x
        _ ≤ A.card - 1 := hE_le
        _ = (rootPoly r).rootMultiplicity x - 1 := by rw [hcntA, hrm x]
        _ ≤ (rootPoly r).derivative.rootMultiplicity x := hrm_deriv x
    · have hxnot : ∀ j : Fin (n+1), ¬ x = r j := fun j h => hx ⟨j, h⟩
      let Pset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x = s i)
      have hPset_le_one : Pset.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        by_contra hij
        have hsi : x = s i := (Finset.mem_filter.mp hi).2
        have hsj : x = s j := (Finset.mem_filter.mp hj).2
        have hstrict_i : r i.succ < r i.castSucc := by
          by_contra hnt
          have heq : r i.succ = r i.castSucc := le_antisymm (hr (Fin.castSucc_le_succ i)) (le_of_not_gt hnt)
          have hsi_r : s i = r i.castSucc := hs_eq i heq.symm
          exact hxnot i.castSucc (hsi.trans hsi_r)
        have hstrict_j : r j.succ < r j.castSucc := by
          by_contra hnt
          have heq : r j.succ = r j.castSucc := le_antisymm (hr (Fin.castSucc_le_succ j)) (le_of_not_gt hnt)
          have hsj_r : s j = r j.castSucc := hs_eq j heq.symm
          exact hxnot j.castSucc (hsj.trans hsj_r)
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hval : i.val < j.val := Fin.lt_def.mp hlt
          have hle : i.succ ≤ j.castSucc := by
            apply Fin.le_def.mpr
            simp only [Fin.val_succ, Fin.val_castSucc]
            omega
          have hrle : r j.castSucc ≤ r i.succ := hr hle
          have h1 : s j < r j.castSucc := (hs_strict j hstrict_j).2
          have h2 : r i.succ < s i := (hs_strict i hstrict_i).1
          have hlt_s : s j < s i := lt_of_lt_of_le h1 (le_trans hrle (le_of_lt h2))
          have hsi_eq : s i = s j := hsi.symm.trans hsj
          linarith
        · have hval : j.val < i.val := Fin.lt_def.mp hlt
          have hle : j.succ ≤ i.castSucc := by
            apply Fin.le_def.mpr
            simp only [Fin.val_succ, Fin.val_castSucc]
            omega
          have hrle : r i.castSucc ≤ r j.succ := hr hle
          have h1 : s i < r i.castSucc := (hs_strict i hstrict_i).2
          have h2 : r j.succ < s j := (hs_strict j hstrict_j).1
          have hlt_s : s i < s j := lt_of_lt_of_le h1 (le_trans hrle (le_of_lt h2))
          have hsi_eq : s i = s j := hsi.symm.trans hsj
          linarith
      have hcount_le_one : m.count x ≤ 1 := by
        rw [hmcount x]
        change Pset.card ≤ 1
        exact hPset_le_one
      have hm_pos_root : 0 < m.count x → (rootPoly r).derivative.IsRoot x := by
        intro hpos
        have hmem : x ∈ m := Multiset.count_pos.mp hpos
        rw [show m = (Finset.univ : Finset (Fin n)).val.map s from rfl, Multiset.mem_map] at hmem
        obtain ⟨i, hi, hsi⟩ := hmem
        have hstrict : r i.succ < r i.castSucc := by
          by_contra hnt
          have heq : r i.succ = r i.castSucc := le_antisymm (hr (Fin.castSucc_le_succ i)) (le_of_not_gt hnt)
          have hsi_r : s i = r i.castSucc := hs_eq i heq.symm
          exact hxnot i.castSucc (hsi.symm.trans hsi_r)
        have hroot_s : (rootPoly r).derivative.IsRoot (s i) := hs_root i
        rw [← hsi]
        exact hroot_s
      by_cases hpos : 0 < m.count x
      · have hroot := hm_pos_root hpos
        have hmult : 0 < (rootPoly r).derivative.rootMultiplicity x :=
          (Polynomial.rootMultiplicity_pos hP'ne).mpr hroot
        omega
      · have hzero : m.count x = 0 := Nat.eq_zero_of_not_pos hpos
        rw [hzero]
        exact Nat.zero_le _
  have hcardm : m.card = n := by simp [m]
  have hroots_le : (rootPoly r).derivative.roots.card ≤ n := by
    have hh := Polynomial.card_roots' (rootPoly r).derivative
    rw [hP'deg] at hh
    exact hh
  have hmeq : m = (rootPoly r).derivative.roots :=
    Multiset.eq_of_le_of_card_le hm_le (by omega)
  have hroots_card_eq : (rootPoly r).derivative.roots.card = (rootPoly r).derivative.natDegree := by
    rw [hP'deg, ← hmeq]
    exact hcardm
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := (rootPoly r).derivative) (by rw [hroots_card_eq])
  have hprod_m : (m.map (fun a : ℝ => X - Polynomial.C a)).prod
      = ∏ i : Fin n, (X - Polynomial.C (s i)) := by
    rw [show m = (Finset.univ : Finset (Fin n)).val.map s from rfl, Multiset.map_map]
    rw [← Finset.prod_eq_multiset_prod]
    simp [Function.comp_def]
  rw [hP'lead, ← hmeq, hprod_m] at hfac
  exact ⟨s, hs_le, hs_strict, hs_eq, hfac.symm⟩

private lemma erase_identity {n : ℕ} (p : Fin (n+1) → ℝ) (q : Fin n → ℝ)
    (hderiv : Polynomial.derivative (∏ j : Fin (n+1), (X + Polynomial.C (p j)))
      = Polynomial.C ((n:ℝ)+1) * ∏ i : Fin n, (X + Polynomial.C (q i))) :
    ∀ z : ℝ, (∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (1 + p j * (z - 1)))
      = ((n:ℝ)+1) * ∏ i : Fin n, (1 + q i * (z - 1)) := by
  classical
  intro z
  by_cases hz : z - 1 = 0
  · have hz1 : z = 1 := by linarith
    subst z
    simp
  · set t : ℝ := z - 1 with htdef
    have ht : t ≠ 0 := hz
    set x : ℝ := t⁻¹ with hxdef
    have htx : t * x = 1 := mul_inv_cancel₀ ht
    have heval : (Polynomial.derivative (∏ j : Fin (n+1), (X + Polynomial.C (p j)))).eval x
        = ∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (x + p j) := by
      rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      simp
    have heval2 : ((n:ℝ)+1) * ∏ i : Fin n, (x + q i)
        = ∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (x + p j) := by
      rw [← heval, hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp
    have hterm : ∀ i : Fin (n+1),
        t ^ n * ∏ j ∈ Finset.univ.erase i, (x + p j)
          = ∏ j ∈ Finset.univ.erase i, (1 + p j * t) := by
      intro i
      have hcard : (Finset.univ.erase i).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      have h1 : ∏ j ∈ Finset.univ.erase i, (t * (x + p j))
          = t ^ (Finset.univ.erase i).card * ∏ j ∈ Finset.univ.erase i, (x + p j) := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const]
      have h2 : ∀ j ∈ Finset.univ.erase i, t * (x + p j) = 1 + p j * t := by
        intro j _
        calc t * (x + p j) = t * x + p j * t := by ring
          _ = 1 + p j * t := by rw [htx]
      have hcard' : t ^ n = t ^ (Finset.univ.erase i).card := by rw [hcard]
      rw [hcard', ← h1]
      exact Finset.prod_congr rfl h2
    have hprodq : t ^ n * ∏ i : Fin n, (x + q i) = ∏ i : Fin n, (1 + q i * t) := by
      have h1 : ∏ i : Fin n, (t * (x + q i))
          = t ^ (Finset.univ : Finset (Fin n)).card * ∏ i : Fin n, (x + q i) := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const]
      have h2 : ∀ i : Fin n, t * (x + q i) = 1 + q i * t := by
        intro i
        calc t * (x + q i) = t * x + q i * t := by ring
          _ = 1 + q i * t := by rw [htx]
      have hcardn : (Finset.univ : Finset (Fin n)).card = n := by simp
      have htn : t ^ n = t ^ (Finset.univ : Finset (Fin n)).card := by rw [hcardn]
      rw [htn, ← h1]
      exact Finset.prod_congr rfl (fun i _ => h2 i)
    have hLHS : (∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (1 + p j * t))
        = ((n:ℝ)+1) * ∏ i : Fin n, (1 + q i * t) := by
      calc (∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (1 + p j * t))
          = ∑ i : Fin (n+1), t ^ n * ∏ j ∈ Finset.univ.erase i, (x + p j) := by
              apply Finset.sum_congr rfl
              intro i _
              exact (hterm i).symm
        _ = t ^ n * ∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (x + p j) := by
              rw [Finset.mul_sum]
        _ = t ^ n * (((n:ℝ)+1) * ∏ i : Fin n, (x + q i)) := by
              rw [heval2]
        _ = ((n:ℝ)+1) * (t ^ n * ∏ i : Fin n, (x + q i)) := by ring
        _ = ((n:ℝ)+1) * ∏ i : Fin n, (1 + q i * t) := by
              rw [hprodq]
    exact hLHS

theorem Conjectures.Goldbach.Hpz78mErase : (by
  classical
  exact
    ∀ (n : ℕ) (p : Fin (n+1) → ℝ),
      Monotone p → (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      ∃ q : Fin n → ℝ,
        (∀ i, p i.castSucc ≤ q i ∧ q i ≤ p i.succ) ∧
        ∀ z : ℝ, (∑ i : Fin (n+1), ∏ j ∈ Finset.univ.erase i, (1 + p j*(z-1))) =
          ((n:ℝ)+1) * ∏ i, (1 + q i*(z-1))) := by
  classical
  intro n p hp hbound
  let r : Fin (n+1) → ℝ := fun i => -p i
  have hr : Antitone r := by
    intro i j hij
    exact neg_le_neg (hp hij)
  obtain ⟨s, hs_le, hs_strict, hs_eq, hderiv⟩ := derivative_roots_interlace n r hr
  let q : Fin n → ℝ := fun i => -s i
  have hroot_plus : rootPoly r = ∏ j : Fin (n+1), (X + Polynomial.C (p j)) := by
    rw [rootPoly]
    apply Finset.prod_congr rfl
    intro j _
    simp [r]
  have hderiv_q : Polynomial.derivative (∏ j : Fin (n+1), (X + Polynomial.C (p j)))
      = Polynomial.C ((n:ℝ)+1) * ∏ i : Fin n, (X + Polynomial.C (q i)) := by
    rw [← hroot_plus, hderiv]
    have hprodq : (∏ i : Fin n, (X - Polynomial.C (s i)))
        = ∏ i : Fin n, (X + Polynomial.C (q i)) := by
      apply Finset.prod_congr rfl
      intro i _
      have hqi : q i = -s i := rfl
      rw [hqi, Polynomial.C_neg]
      ring
    rw [hprodq]
  refine ⟨q, ?_, erase_identity p q hderiv_q⟩
  intro i
  have h := hs_le i
  dsimp only [q, r] at h ⊢
  constructor <;> linarith [h.1, h.2]
