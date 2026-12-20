import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

namespace Hps18mKernelRunsAux

open Classical Polynomial

private lemma kernel_symm {S : Finset ℚ} {d : ℕ} {w : ℚ → ℚ} {K : ℚ → Polynomial ℚ}
    (hdeg : ∀ t, (K t).natDegree ≤ d)
    (hrep : ∀ t : ℚ, ∀ p : Polynomial ℚ, p.natDegree ≤ d →
      (∑ z ∈ S, w z * (K t).eval z * p.eval z) = p.eval t)
    (s t : ℚ) : (K s).eval t = (K t).eval s := by
  rw [← hrep t (K s) (hdeg s), ← hrep s (K t) (hdeg t)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc, mul_comm ((K t).eval z) ((K s).eval z), ← mul_assoc]

private lemma diag_poly_spec {S : Finset ℚ} {d : ℕ} {w : ℚ → ℚ} {K : ℚ → Polynomial ℚ}
    (hdeg : ∀ t, (K t).natDegree ≤ d)
    (hrep : ∀ t : ℚ, ∀ p : Polynomial ℚ, p.natDegree ≤ d →
      (∑ z ∈ S, w z * (K t).eval z * p.eval z) = p.eval t) :
    let P : Polynomial ℚ := ∑ z ∈ S, Polynomial.C (w z) * (K z) ^ 2
    P.natDegree ≤ 2 * d ∧ ∀ t : ℚ, P.eval t = (K t).eval t := by
  intro P
  constructor
  · refine le_trans (Polynomial.natDegree_sum_le S (fun z => Polynomial.C (w z) * (K z) ^ 2)) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun z _ => ?_⟩
    dsimp only [Function.comp_apply]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (w z)) (q := (K z) ^ 2)
    have h2 : (Polynomial.C (w z)).natDegree = 0 := Polynomial.natDegree_C (w z)
    have h3 : ((K z) ^ 2).natDegree ≤ 2 * (K z).natDegree := Polynomial.natDegree_pow_le
    have h4 := hdeg z
    omega
  · intro t
    dsimp only [P]
    change (Polynomial.evalRingHom t) (∑ z ∈ S, Polynomial.C (w z) * (K z) ^ 2) = (K t).eval t
    rw [map_sum]
    rw [← hrep t (K t) (hdeg t)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, sq]
    rw [kernel_symm hdeg hrep z t, mul_assoc]

private lemma build_runs :
    ∀ k (T U : Finset ℚ), T.card = k → U ⊆ T →
      ∃ runs : List (ℚ × ℚ),
        (∀ j ∈ runs, j.1 ∈ U ∧ j.2 ∈ U ∧ j.1 ≤ j.2) ∧
        (∀ t ∈ T, t ∈ U ↔ ∃ j ∈ runs, j.1 ≤ t ∧ t ≤ j.2) ∧
        (∀ i (hi : i + 1 < runs.length),
          ∃ m ∈ T, m ∉ U ∧ (runs[i]'(Nat.lt_of_succ_lt hi)).2 < m ∧ m < (runs[i + 1]'hi).1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T U hTk hUT
    by_cases hUne : U.Nonempty
    · let a : ℚ := U.min' hUne
      have haU : a ∈ U := Finset.min'_mem U hUne
      have ha_min : ∀ x ∈ U, a ≤ x := fun x hx => Finset.min'_le U x hx
      let Gaps : Finset ℚ := (T \ U).filter (fun x => a < x)
      by_cases hGne : Gaps.Nonempty
      · let m : ℚ := Gaps.min' hGne
        have hmG : m ∈ Gaps := Finset.min'_mem Gaps hGne
        have hm_min : ∀ x ∈ Gaps, m ≤ x := fun x hx => Finset.min'_le Gaps x hx
        have hmT : m ∈ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmG).1).1
        have hmNU : m ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmG).1).2
        have ham : a < m := (Finset.mem_filter.mp hmG).2
        let U₁ : Finset ℚ := U.filter (fun x => x < m)
        have hU₁ne : U₁.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haU, ham⟩⟩
        let b : ℚ := U₁.max' hU₁ne
        have hbU₁ : b ∈ U₁ := Finset.max'_mem U₁ hU₁ne
        have hbU : b ∈ U := (Finset.mem_filter.mp hbU₁).1
        have hbm : b < m := (Finset.mem_filter.mp hbU₁).2
        have hab : a ≤ b := ha_min b hbU
        have hb_max : ∀ x ∈ U, x < m → x ≤ b := fun x hx hxm =>
          Finset.le_max' U₁ x (Finset.mem_filter.mpr ⟨hx, hxm⟩)
        let T' : Finset ℚ := T.filter (fun x => m < x)
        let U' : Finset ℚ := U.filter (fun x => m < x)
        have hU'T' : U' ⊆ T' := Finset.filter_subset_filter _ hUT
        have hT'_lt : T'.card < k := by
          rw [← hTk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
          intro heq
          have hmT' : m ∈ T' := heq ▸ hmT
          exact lt_irrefl m (Finset.mem_filter.mp hmT').2
        obtain ⟨runs', h1', h2', h3'⟩ := ih T'.card hT'_lt T' U' rfl hU'T'
        refine ⟨(a, b) :: runs', ?_, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact ⟨haU, hbU, hab⟩
          · rcases h1' j hj' with ⟨hj1, hj2, hjle⟩
            exact ⟨(Finset.mem_filter.mp hj1).1, (Finset.mem_filter.mp hj2).1, hjle⟩
        · intro t htT
          rcases lt_trichotomy t m with htm | rfl | hmt
          · constructor
            · intro htU
              exact ⟨(a, b), List.mem_cons_self, ha_min t htU, hb_max t htU htm⟩
            · rintro ⟨j, hj, hj1, hj2⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · by_cases hta : t = a
                · rw [hta]; exact haU
                · have hat : a < t := lt_of_le_of_ne hj1 (Ne.symm hta)
                  by_contra htNU
                  have htG : t ∈ Gaps :=
                    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨htT, htNU⟩, hat⟩
                  have hmt' := hm_min t htG
                  exact not_lt_of_ge hmt' htm
              · have hm_lt_j1 : m < j.1 := (Finset.mem_filter.mp (h1' j hj').1).2
                exact absurd (lt_trans hm_lt_j1 (lt_of_le_of_lt hj1 htm)) (lt_irrefl m)
          · constructor
            · intro hmU; exact absurd hmU hmNU
            · rintro ⟨j, hj, hj1, hj2⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact False.elim (not_lt_of_ge hj2 hbm)
              · have hm_lt_j1 : m < j.1 := (Finset.mem_filter.mp (h1' j hj').1).2
                exact False.elim (not_lt_of_ge hj1 hm_lt_j1)
          · have htT' : t ∈ T' := Finset.mem_filter.mpr ⟨htT, hmt⟩
            constructor
            · intro htU
              have htU' : t ∈ U' := Finset.mem_filter.mpr ⟨htU, hmt⟩
              rcases (h2' t htT').mp htU' with ⟨j, hj', hj1, hj2⟩
              exact ⟨j, List.mem_cons_of_mem _ hj', hj1, hj2⟩
            · rintro ⟨j, hj, hj1, hj2⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact absurd (lt_trans hbm hmt) (not_lt_of_ge hj2)
              · exact (Finset.mem_filter.mp ((h2' t htT').mpr ⟨j, hj', hj1, hj2⟩)).1
        · intro i hi
          cases i with
          | zero =>
            have h0lt : 0 < runs'.length := Nat.succ_lt_succ_iff.mp hi
            have hmem0 : runs'[0]'h0lt ∈ runs' := List.getElem_mem h0lt
            have hm_lt : m < (runs'[0]'h0lt).1 := (Finset.mem_filter.mp (h1' _ hmem0).1).2
            exact ⟨m, hmT, hmNU, hbm, hm_lt⟩
          | succ i =>
            have hi' : i + 1 < runs'.length := Nat.succ_lt_succ_iff.mp hi
            rcases h3' i hi' with ⟨m', hm'T', hm'NU', h1, h2⟩
            have hm'T : m' ∈ T := (Finset.mem_filter.mp hm'T').1
            have hm'gt : m < m' := (Finset.mem_filter.mp hm'T').2
            have hm'NU : m' ∉ U := fun hm'U => hm'NU' (Finset.mem_filter.mpr ⟨hm'U, hm'gt⟩)
            exact ⟨m', hm'T, hm'NU, h1, h2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hGne
        let b : ℚ := U.max' hUne
        have hbU : b ∈ U := Finset.max'_mem U hUne
        have hab : a ≤ b := ha_min b hbU
        refine ⟨[(a, b)], ?_, ?_, ?_⟩
        · intro j hj
          rcases List.mem_singleton.mp hj with rfl
          exact ⟨haU, hbU, hab⟩
        · intro t htT
          constructor
          · intro htU
            exact ⟨(a, b), List.mem_singleton.mpr rfl, ha_min t htU, Finset.le_max' U t htU⟩
          · rintro ⟨j, hj, hj1, _⟩
            rcases List.mem_singleton.mp hj with rfl
            by_cases hta : t = a
            · rw [hta]; exact haU
            · have hat : a < t := lt_of_le_of_ne hj1 (Ne.symm hta)
              by_contra htNU
              have htG : t ∈ Gaps :=
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨htT, htNU⟩, hat⟩
              rw [hGne] at htG
              exact Finset.notMem_empty t htG
        · intro i hi
          simp only [List.length_singleton] at hi
          omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      refine ⟨[], ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro t _; simp
      · intro i hi; simp at hi

private lemma runs_mono {runs : List (ℚ × ℚ)}
    (hle : ∀ j ∈ runs, j.1 ≤ j.2)
    (hsep : ∀ i (hi : i + 1 < runs.length),
      (runs[i]'(Nat.lt_of_succ_lt hi)).2 < (runs[i + 1]'hi).1) :
    ∀ i j (hi : i < runs.length) (hj : j < runs.length), i < j →
      (runs[i]'hi).2 < (runs[j]'hj).1 := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h
      exact hsep i hj
    · have hij' : i < j := by omega
      have h1 := ih (Nat.lt_of_succ_lt hj) hij'
      have h2 := hle (runs[j]'(Nat.lt_of_succ_lt hj)) (List.getElem_mem _)
      have h3 := hsep j hj
      exact lt_trans (lt_of_lt_of_le h1 h2) h3

private lemma exists_root_pos_neg {Q : Polynomial ℝ} {x y : ℝ}
    (hxy : x < y) (hx : 0 < Q.eval x) (hy : Q.eval y < 0) :
    ∃ r : ℝ, x < r ∧ r < y ∧ Q.eval r = 0 := by
  have hcont : ContinuousOn (fun t => Q.eval t) (Set.Icc x y) := Q.continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (Q.eval y) (Q.eval x) := ⟨le_of_lt hy, le_of_lt hx⟩
  obtain ⟨r, hrIcc, hreq⟩ := intermediate_value_Icc' (le_of_lt hxy) hcont hmem
  have hxr : x < r := by
    refine lt_of_le_of_ne hrIcc.1 ?_
    intro heq
    rw [← heq] at hreq
    exact ne_of_gt hx hreq
  have hry : r < y := by
    refine lt_of_le_of_ne hrIcc.2 ?_
    intro heq
    rw [heq] at hreq
    exact ne_of_lt hy hreq
  exact ⟨r, hxr, hry, hreq⟩

private lemma exists_root_neg_pos {Q : Polynomial ℝ} {x y : ℝ}
    (hxy : x < y) (hx : Q.eval x < 0) (hy : 0 < Q.eval y) :
    ∃ r : ℝ, x < r ∧ r < y ∧ Q.eval r = 0 := by
  have hcont : ContinuousOn (fun t => Q.eval t) (Set.Icc x y) := Q.continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (Q.eval x) (Q.eval y) := ⟨le_of_lt hx, le_of_lt hy⟩
  obtain ⟨r, hrIcc, hreq⟩ := intermediate_value_Icc (le_of_lt hxy) hcont hmem
  have hxr : x < r := by
    refine lt_of_le_of_ne hrIcc.1 ?_
    intro heq
    rw [← heq] at hreq
    exact ne_of_lt hx hreq
  have hry : r < y := by
    refine lt_of_le_of_ne hrIcc.2 ?_
    intro heq
    rw [heq] at hreq
    exact ne_of_gt hy hreq
  exact ⟨r, hxr, hry, hreq⟩

private lemma runs_length_le {P : Polynomial ℚ} {d : ℕ} (hPdeg : P.natDegree ≤ 2 * d)
    {T : Finset ℚ} {b : ℚ} (runs : List (ℚ × ℚ))
    (h1 : ∀ j ∈ runs, j.1 ∈ T.filter (fun t => 1 < b * P.eval t) ∧
      j.2 ∈ T.filter (fun t => 1 < b * P.eval t) ∧ j.1 ≤ j.2)
    (h3 : ∀ i (hi : i + 1 < runs.length),
      ∃ m ∈ T, m ∉ T.filter (fun t => 1 < b * P.eval t) ∧
        (runs[i]'(Nat.lt_of_succ_lt hi)).2 < m ∧ m < (runs[i + 1]'hi).1) :
    runs.length ≤ d + 1 := by
  set U := T.filter (fun t => 1 < b * P.eval t)
  by_cases hr : runs.length ≤ 1
  · omega
  · have hr2 : 2 ≤ runs.length := by omega
    have h0lt : 0 < runs.length := by omega
    have hUne : U.Nonempty := ⟨(runs[0]'h0lt).1, (h1 _ (List.getElem_mem h0lt)).1⟩
    obtain ⟨u₀, hu₀U, hu₀min⟩ := Finset.exists_min_image U (fun t => b * P.eval t) hUne
    have hu₀gt : 1 < b * P.eval u₀ := (Finset.mem_filter.mp hu₀U).2
    let c : ℚ := (1 + b * P.eval u₀) / 2
    have hc1 : 1 < c := by dsimp only [c]; linarith
    have hcu₀ : c < b * P.eval u₀ := by dsimp only [c]; linarith
    let Qq : Polynomial ℚ := Polynomial.C b * P - Polynomial.C c
    let Q : Polynomial ℝ := Qq.map (Rat.castHom ℝ)
    have hQeval : ∀ q : ℚ, Q.eval (q : ℝ) = ((b * P.eval q - c : ℚ) : ℝ) := by
      intro q
      have hmap : Q.eval (Rat.castHom ℝ q) = Rat.castHom ℝ (Qq.eval q) :=
        Polynomial.eval_map_apply (Rat.castHom ℝ) q
      simpa [Qq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hmap
    have hQpos : ∀ t ∈ U, 0 < Q.eval (t : ℝ) := by
      intro t htU
      rw [hQeval t]
      have hle := hu₀min t htU
      have hpos : (0 : ℚ) < b * P.eval t - c := by linarith
      exact_mod_cast hpos
    have hQneg : ∀ t ∈ T, t ∉ U → Q.eval (t : ℝ) < 0 := by
      intro t htT htNU
      rw [hQeval t]
      have hle : b * P.eval t ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact htNU (Finset.mem_filter.mpr ⟨htT, hgt⟩)
      have hneg : b * P.eval t - c < (0 : ℚ) := by linarith
      exact_mod_cast hneg
    have hQne : Q ≠ 0 := by
      intro h0
      have hpos := hQpos u₀ hu₀U
      rw [h0, Polynomial.eval_zero] at hpos
      exact lt_irrefl 0 hpos
    have hQdeg : Q.natDegree ≤ 2 * d := by
      have h1' : Q.natDegree ≤ Qq.natDegree := Polynomial.natDegree_map_le
      have h2' : Qq.natDegree ≤ max (Polynomial.C b * P).natDegree (Polynomial.C c).natDegree :=
        Polynomial.natDegree_sub_le _ _
      have h3' : (Polynomial.C b * P).natDegree ≤ (Polynomial.C b).natDegree + P.natDegree :=
        Polynomial.natDegree_mul_le
      have h4' : (Polynomial.C b).natDegree = 0 := Polynomial.natDegree_C b
      have h5' : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
      omega
    have hpair : ∀ k : Fin (runs.length - 1),
        ∃ r₁ r₂ : ℝ,
          ((runs[k.1]'(by omega)).2 : ℝ) < r₁ ∧ r₁ < r₂ ∧
          r₂ < ((runs[k.1 + 1]'(by omega)).1 : ℝ) ∧
          Q.eval r₁ = 0 ∧ Q.eval r₂ = 0 := by
      intro k
      have hk1 : k.1 + 1 < runs.length := by omega
      have hk0 : k.1 < runs.length := Nat.lt_of_succ_lt hk1
      rcases h3 k.1 hk1 with ⟨m, hmT, hmNU, hlt1, hlt2⟩
      have hxU : (runs[k.1]'hk0).2 ∈ U := (h1 _ (List.getElem_mem hk0)).2.1
      have hyU : (runs[k.1 + 1]'hk1).1 ∈ U := (h1 _ (List.getElem_mem hk1)).1
      obtain ⟨r₁, hr₁x, hr₁m, hr₁0⟩ :=
        exists_root_pos_neg (by exact_mod_cast hlt1) (hQpos _ hxU) (hQneg m hmT hmNU)
      obtain ⟨r₂, hr₂m, hr₂y, hr₂0⟩ :=
        exists_root_neg_pos (by exact_mod_cast hlt2) (hQneg m hmT hmNU) (hQpos _ hyU)
      exact ⟨r₁, r₂, hr₁x, lt_trans hr₁m hr₂m, hr₂y, hr₁0, hr₂0⟩
    let rootOf : Fin (runs.length - 1) × Bool → ℝ := fun p =>
      if p.2 then (Classical.choose_spec (hpair p.1)).choose else Classical.choose (hpair p.1)
    have hroot_spec : ∀ k : Fin (runs.length - 1),
        ((runs[k.1]'(by omega)).2 : ℝ) < rootOf (k, false) ∧
        rootOf (k, false) < rootOf (k, true) ∧
        rootOf (k, true) < ((runs[k.1 + 1]'(by omega)).1 : ℝ) ∧
        Q.eval (rootOf (k, false)) = 0 ∧ Q.eval (rootOf (k, true)) = 0 := by
      intro k
      dsimp only [rootOf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Classical.choose_spec (Classical.choose_spec (hpair k))
    have hsep_runs : ∀ i (hi : i + 1 < runs.length),
        (runs[i]'(Nat.lt_of_succ_lt hi)).2 < (runs[i + 1]'hi).1 := by
      intro i hi
      rcases h3 i hi with ⟨m, _, _, hlt1, hlt2⟩
      exact lt_trans hlt1 hlt2
    have hmono := runs_mono (fun j hj => (h1 j hj).2.2) hsep_runs
    have hlt_between : ∀ k₁ k₂ : Fin (runs.length - 1), k₁.1 < k₂.1 →
        ∀ b₁ b₂ : Bool, rootOf (k₁, b₁) < rootOf (k₂, b₂) := by
      intro k₁ k₂ hk b₁ b₂
      have hs1 := hroot_spec k₁
      have hs2 := hroot_spec k₂
      have hleft : rootOf (k₁, b₁) < ((runs[k₁.1 + 1]'(by omega)).1 : ℝ) := by
        cases b₁
        · exact lt_trans hs1.2.1 hs1.2.2.1
        · exact hs1.2.2.1
      have hright : ((runs[k₂.1]'(by omega)).2 : ℝ) < rootOf (k₂, b₂) := by
        cases b₂
        · exact hs2.1
        · exact lt_trans hs2.1 hs2.2.1
      have hmid : ((runs[k₁.1 + 1]'(by omega)).1 : ℝ) ≤ ((runs[k₂.1]'(by omega)).2 : ℝ) := by
        by_cases heq : k₁.1 + 1 = k₂.1
        · have hle' := (h1 _ (List.getElem_mem (show k₂.1 < runs.length by omega))).2.2
          have : runs[k₁.1 + 1]'(by omega) = runs[k₂.1]'(by omega) := by congr 1
          rw [this]
          exact_mod_cast hle'
        · have hlt' : k₁.1 + 1 < k₂.1 := by omega
          have h12 := hmono (k₁.1 + 1) k₂.1 (by omega) (by omega) hlt'
          have hle1 := (h1 _ (List.getElem_mem (show k₁.1 + 1 < runs.length by omega))).2.2
          have hle2 := (h1 _ (List.getElem_mem (show k₂.1 < runs.length by omega))).2.2
          exact_mod_cast le_of_lt (lt_of_le_of_lt hle1 (lt_of_lt_of_le h12 hle2))
      exact lt_of_lt_of_le hleft (le_trans hmid (le_of_lt hright))
    have hinj : Set.InjOn rootOf
        ((Finset.univ : Finset (Fin (runs.length - 1) × Bool)) : Set _) := by
      intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨k₁, b₁⟩
      rcases p₂ with ⟨k₂, b₂⟩
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | hkeq | hgt
      · exact absurd heq (ne_of_lt (hlt_between k₁ k₂ hlt b₁ b₂))
      · have hk : k₁ = k₂ := Fin.ext hkeq
        subst hk
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd heq (ne_of_lt (hroot_spec k₁).2.1)
        · exact absurd heq.symm (ne_of_lt (hroot_spec k₁).2.1)
        · rfl
      · exact absurd heq.symm (ne_of_lt (hlt_between k₂ k₁ hgt b₂ b₁))
    have hmaps : Set.MapsTo rootOf
        ((Finset.univ : Finset (Fin (runs.length - 1) × Bool)) : Set _)
        (Q.roots.toFinset : Set ℝ) := by
      intro p _
      rcases p with ⟨k, b⟩
      have h0 : Q.eval (rootOf (k, b)) = 0 := by
        cases b
        · exact (hroot_spec k).2.2.2.1
        · exact (hroot_spec k).2.2.2.2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr h0)
    have hcard_le : (Finset.univ : Finset (Fin (runs.length - 1) × Bool)).card ≤
        Q.roots.toFinset.card :=
      Finset.card_le_card_of_injOn rootOf hmaps hinj
    have hcard_univ : (Finset.univ : Finset (Fin (runs.length - 1) × Bool)).card =
        (runs.length - 1) * 2 := by
      simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hroots_le : Q.roots.toFinset.card ≤ Q.natDegree :=
      le_trans (Multiset.toFinset_card_le Q.roots) (Polynomial.card_roots' Q)
    omega

end Hps18mKernelRunsAux

theorem Conjectures.Goldbach.Hps18mKernelRuns : (by
  classical
  exact
    ∀ (S : Finset ℚ) (d : ℕ) (w : ℚ → ℚ) (K : ℚ → Polynomial ℚ),
      (∀ z ∈ S, 0 ≤ w z) → (∀ t, (K t).natDegree ≤ d) →
      (∀ t : ℚ, ∀ p : Polynomial ℚ, p.natDegree ≤ d →
        (∑ z ∈ S, w z * (K t).eval z * p.eval z) = p.eval t) →

    ∃ P : Polynomial ℚ, P.natDegree ≤ 2*d ∧ (∀ t : ℚ, P.eval t = (K t).eval t) ∧
      ∀ (T : Finset ℚ) (b : ℚ), 0 < b →
        let U := T.filter (fun t => 1 < b * P.eval t)
        ∃ J : Finset (ℚ × ℚ), J.card ≤ d+1 ∧
          (∀ j ∈ J, j.1 ∈ U ∧ j.2 ∈ U ∧ j.1 ≤ j.2) ∧
          ∀ t ∈ T, (t ∈ U ↔ ∃ j ∈ J, j.1 ≤ t ∧ t ≤ j.2)) := by
  classical
  intro S d w K _ hdeg hrep
  let P : Polynomial ℚ := ∑ z ∈ S, Polynomial.C (w z) * (K z) ^ 2
  obtain ⟨hPdeg, hPeval⟩ := Hps18mKernelRunsAux.diag_poly_spec hdeg hrep
  refine ⟨P, hPdeg, hPeval, ?_⟩
  intro T b _
  dsimp only
  set U := T.filter (fun t => 1 < b * P.eval t)
  obtain ⟨runs, h1, h2, h3⟩ :=
    Hps18mKernelRunsAux.build_runs T.card T U rfl (Finset.filter_subset _ _)
  have hlen : runs.length ≤ d + 1 :=
    Hps18mKernelRunsAux.runs_length_le hPdeg runs h1 h3
  refine ⟨runs.toFinset, le_trans (List.toFinset_card_le runs) hlen, ?_, ?_⟩
  · intro j hj
    exact h1 j (List.mem_toFinset.mp hj)
  · intro t htT
    rw [h2 t htT]
    constructor
    · rintro ⟨j, hj, hle1, hle2⟩
      exact ⟨j, List.mem_toFinset.mpr hj, hle1, hle2⟩
    · rintro ⟨j, hj, hle1, hle2⟩
      exact ⟨j, List.mem_toFinset.mp hj, hle1, hle2⟩
