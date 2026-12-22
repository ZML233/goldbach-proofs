import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- The return simulation and padding adapt Goldbach Proofs' TmReturnWordCapacity (Apache 2.0).
set_option maxHeartbeats 2200000 in

theorem Conjectures.Goldbach.TmDelayedCutTargetCapacity : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (k : ℕ) (M : Machine k),
      let State := Fin k × ℤ × (ℤ → Bool)
      let stepAt := fun c : State =>
        let x := c.2.1
        let f := c.2.2
        let row := M c.1
        ((if f x then row.2 else row.1)).map fun (w, right, q) =>
          (q, x + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = x then w else f i)
      let valid := fun (z : ℕ → State) (T : ℕ) =>
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
        stepAt (z T) = none
      ∀ (n d r : ℕ) (a : Fin n → ℕ → State) (T : Fin n → ℕ)
        (seen : Fin n → List (Fin n)),
        let hit := fun (i j : Fin n) (t : ℕ) =>
          (a i t).2.1 ≤ 0 ∧ ∀ x : ℤ, x ≤ 0 → (a i t).2.2 x = (a j (T j)).2.2 x
        2 ≤ k →
        (∀ i t, t < T i → stepAt (a i t) = some (a i (t + 1))) →
        (∀ i j, (a i 0).1 = (a j 0).1) →
        (∀ i, (a i 0).2.1 = 0 ∧ (a i (T i)).2.1 ≤ 0) →
        (∀ i j, ∀ x : ℤ, x ≤ 0 → (a i 0).2.2 x = (a j 0).2.2 x) →
        (∀ i j, i ≠ j → ¬ hit i j (T i)) →
        (∀ i t, t < T i → ¬ hit i i t) →
        (∀ i, (seen i).length ≤ d) →
        (∀ i j t, t ≤ T i → hit i j t → j ∈ seen i) →
        (∀ i, ((List.range (T i)).filter (fun t =>
          decide ((a i t).2.1 = 1 ∧ (a i (t + 1)).2.1 = 0))).length ≤ r) →
        n ≤ d * k ^ r) := by
  dsimp only
  intro k M n d r a T seen hk hvalid hq0 hpos htape0 _hdiff _hearly hlens hseen hsize
  classical
  let State := Fin k × ℤ × (ℤ → Bool)
  let stepAt : State → Option State := fun c =>
    let x := c.2.1
    let f := c.2.2
    let row := M c.1
    ((if f x then row.2 else row.1)).map fun (w, right, q) =>
      (q, x + (if right then (1 : ℤ) else -1),
        fun i : ℤ => if i = x then w else f i)
  let retPred : Fin n → ℕ → Bool := fun i t =>
    decide ((a i t).2.1 = 1 ∧ (a i (t + 1)).2.1 = 0)
  let retPrefix : Fin n → ℕ → List (Fin k) := fun i t =>
    ((List.range t).filter (retPred i)).map (fun s => (a i (s + 1)).1)
  have retPrefix_succ : ∀ (i : Fin n) (t : ℕ),
      retPrefix i (t + 1) =
        retPrefix i t ++ (if retPred i t then [(a i (t + 1)).1] else []) := by
    intro i t
    simp only [retPrefix, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, List.map_append]
    split_ifs <;> simp
  have retPrefix_mono : ∀ (i : Fin n) (t₁ t₂ : ℕ), t₁ ≤ t₂ →
      ∃ tail : List (Fin k), retPrefix i t₂ = retPrefix i t₁ ++ tail := by
    intro i t₁ t₂ hle
    induction hle with
    | refl => exact ⟨[], by simp⟩
    | @step m _ ih =>
      rcases ih with ⟨tail, htail⟩
      refine ⟨tail ++ (if retPred i m then [(a i (m + 1)).1] else []), ?_⟩
      rw [retPrefix_succ, htail, List.append_assoc]
  have stepAt_move_abs : ∀ {c c' : State}, stepAt c = some c' →
      c'.2.1 = c.2.1 + 1 ∨ c'.2.1 = c.2.1 - 1 := by
    intro c c' h
    simp only [stepAt, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨w, right, q⟩, _, rfl⟩
    cases right <;> simp [sub_eq_add_neg]
  have stepAt_tape_ne : ∀ {c c' : State} {x : ℤ}, stepAt c = some c' →
      c.2.1 ≠ x → c'.2.2 x = c.2.2 x := by
    intro c c' x h hne
    simp only [stepAt, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨w, right, q⟩, _, rfl⟩
    dsimp only
    rw [ite_eq_right hne.symm]
  have stepAt_agree : ∀ {c₁ c₂ : State},
      c₁.1 = c₂.1 → c₁.2.1 = c₂.2.1 →
      (∀ x : ℤ, x ≤ 0 → c₁.2.2 x = c₂.2.2 x) → c₁.2.1 ≤ 0 →
      (stepAt c₁ = none ↔ stepAt c₂ = none) ∧
      (∀ {c₁' c₂' : State}, stepAt c₁ = some c₁' → stepAt c₂ = some c₂' →
        c₁'.1 = c₂'.1 ∧ c₁'.2.1 = c₂'.2.1 ∧
        ∀ x : ℤ, x ≤ 0 → c₁'.2.2 x = c₂'.2.2 x) := by
    intro c₁ c₂ hq hx hf hxle
    have hfx : c₁.2.2 c₁.2.1 = c₂.2.2 c₂.2.1 := by
      rw [← hx]
      exact hf c₁.2.1 hxle
    have hopt : (if c₁.2.2 c₁.2.1 then (M c₁.1).2 else (M c₁.1).1) =
                (if c₂.2.2 c₂.2.1 then (M c₂.1).2 else (M c₂.1).1) := by
      rw [hq, hfx]
    constructor
    · simp only [stepAt, Option.map_eq_none_iff]
      rw [hopt]
    · intro c₁' c₂' h1 h2
      simp only [stepAt, Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨⟨w₁, right₁, q₁⟩, hm1, rfl⟩
      rcases h2 with ⟨⟨w₂, right₂, q₂⟩, hm2, rfl⟩
      rw [hopt] at hm1
      rw [hm1] at hm2
      cases hm2
      refine ⟨rfl, by simp [hx], ?_⟩
      intro x hx'
      dsimp only
      by_cases heq : x = c₁.2.1
      · rw [ite_eq_left heq, ite_eq_left (by rw [← hx]; exact heq)]
      · rw [ite_eq_right heq, ite_eq_right (by rw [← hx]; exact heq)]
        exact hf x hx'
  have exists_first_return : ∀ (i : Fin n) (t : ℕ),
      t < T i → (a i (t + 1)).2.1 = 1 →
      ∃ t' : ℕ, t + 1 < t' ∧ t' ≤ T i ∧
        (a i t').2.1 = 0 ∧
        (∀ x : ℤ, x ≤ 0 → (a i t').2.2 x = (a i (t + 1)).2.2 x) ∧
        retPrefix i t' = retPrefix i (t + 1) ++ [(a i t').1] ∧
        (∀ s : ℕ, t + 1 ≤ s → s < t' → 1 ≤ (a i s).2.1) := by
    intro i t ht h1
    have hex : ∃ t' : ℕ, t + 1 ≤ t' ∧ t' ≤ T i ∧ (a i t').2.1 ≤ 0 :=
      ⟨T i, by omega, le_rfl, (hpos i).2⟩
    classical
    let t' := Nat.find hex
    have ht'_spec := Nat.find_spec hex
    have ht'_ge : t + 1 ≤ t' := ht'_spec.1
    have ht'_le : t' ≤ T i := ht'_spec.2.1
    have ht'_pos : (a i t').2.1 ≤ 0 := ht'_spec.2.2
    have ht'_gt : t + 1 < t' := by
      by_contra h
      have heq : t' = t + 1 := by omega
      rw [heq, h1] at ht'_pos
      omega
    have hall_gt : ∀ s : ℕ, t + 1 ≤ s → s < t' → 1 ≤ (a i s).2.1 := by
      intro s hs1 hs2
      by_contra hlt
      have hmin := Nat.find_min hex hs2
      exact hmin ⟨hs1, by omega, by omega⟩
    have hprev_pos : 1 ≤ (a i (t' - 1)).2.1 := hall_gt (t' - 1) (by omega) (by omega)
    have hstep_prev : stepAt (a i (t' - 1)) = some (a i t') := by
      have hsub : t' - 1 + 1 = t' := by omega
      have h := (hvalid i) (t' - 1) (by omega)
      rw [hsub] at h
      exact h
    have hmove := stepAt_move_abs hstep_prev
    have hprev_eq : (a i (t' - 1)).2.1 = 1 := by omega
    have ht'_eq : (a i t').2.1 = 0 := by omega
    have htape : ∀ x : ℤ, x ≤ 0 → (a i t').2.2 x = (a i (t + 1)).2.2 x := by
      intro x hx
      have hrec : ∀ s : ℕ, t + 1 ≤ s → s ≤ t' → (a i s).2.2 x = (a i (t + 1)).2.2 x := by
        intro s hs1 hs2
        induction s with
        | zero => omega
        | succ s ih =>
          by_cases heq : s + 1 = t + 1
          · rw [heq]
          · have hs_ge : t + 1 ≤ s := by omega
            have hs_lt : s < t' := by omega
            have hstep_s : stepAt (a i s) = some (a i (s + 1)) :=
              (hvalid i) s (by omega)
            have hne : (a i s).2.1 ≠ x := by
              have hge := hall_gt s hs_ge hs_lt
              omega
            rw [stepAt_tape_ne hstep_s hne]
            exact ih hs_ge (by omega)
      exact hrec t' (by omega) le_rfl
    have hret_mid : ∀ s : ℕ, t + 1 ≤ s → s ≤ t' - 1 →
        retPrefix i s = retPrefix i (t + 1) := by
      intro s hs1 hs2
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases heq : s + 1 = t + 1
        · rw [heq]
        · have hs_ge : t + 1 ≤ s := by omega
          have hs_lt : s < t' - 1 := by omega
          have hfalse : retPred i s = false := by
            simp only [retPred, decide_eq_false_iff_not]
            have hge := hall_gt (s + 1) (by omega) (by omega)
            omega
          rw [retPrefix_succ, hfalse, ite_eq_right (by decide), List.append_nil]
          exact ih hs_ge (by omega)
    have hret_eq : retPrefix i t' = retPrefix i (t + 1) ++ [(a i t').1] := by
      have hsub : t' - 1 + 1 = t' := by omega
      have htrue : retPred i (t' - 1) = true := by
        simp only [retPred, decide_eq_true_eq, hsub]
        exact ⟨hprev_eq, ht'_eq⟩
      conv_lhs => rw [← hsub]
      rw [retPrefix_succ, htrue, ite_eq_left rfl, hsub, hret_mid (t' - 1) (by omega) le_rfl]
    exact ⟨t', ht'_gt, ht'_le, ht'_eq, htape, hret_eq, hall_gt⟩
  let obs := fun (i : Fin n) (b : ℕ) => Finset.univ.filter (fun l : Fin n =>
    ∃ t : ℕ, b ≤ t ∧ t ≤ T i ∧ (a i t).2.1 ≤ 0 ∧
      ∀ x : ℤ, x ≤ 0 → (a i t).2.2 x = (a l (T l)).2.2 x)
  have extend : ∀ (i j : Fin n) (ti tj ui uj : ℕ), tj ≤ T j → tj ≤ uj →
      (a j tj).2.1 ≤ 0 →
      (∀ x : ℤ, x ≤ 0 → (a i ti).2.2 x = (a j tj).2.2 x) →
      (∀ s : ℕ, ti + 1 ≤ s → s < ui → 1 ≤ (a i s).2.1) →
      obs i ui ⊆ obs j uj → obs i ti ⊆ obs j tj := by
    intro i j ti tj ui uj htj htju hj hf hgap hsub l hl
    obtain ⟨_,t,ht,ht',hx,he⟩ := Finset.mem_filter.mp hl
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ l, ?_⟩
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact ⟨tj, le_rfl, htj, hj, fun x h => (hf x h).symm.trans (he x h)⟩
    have hu : ui ≤ t := by
      by_contra! hn
      have := hgap t hlt hn
      omega
    obtain ⟨_,u,hle,hu'⟩ := Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ l, t, hu, ht', hx, he⟩))
    exact ⟨u, le_trans htju hle, hu'⟩
  have emptyEnd (i j : Fin n) (t : ℕ) : obs i (T i + 1) ⊆ obs j t := by
    intro l hl
    obtain ⟨_,u,h1,h2,_⟩ := Finset.mem_filter.mp hl
    omega
  have hprefix : ∀ i j : Fin n,
      (∃ tail : List (Fin k), retPrefix j (T j) = retPrefix i (T i) ++ tail) →
      obs i 0 ⊆ obs j 0 ∨ obs j 0 ⊆ obs i 0 := by
    intro i j ⟨tail, htail⟩
    have hsim : ∀ (d ti tj : ℕ), T i - ti = d →
        ti ≤ T i → tj ≤ T j →
        (a i ti).1 = (a j tj).1 →
        (a i ti).2.1 = (a j tj).2.1 →
        (a i ti).2.1 ≤ 0 →
        (∀ x : ℤ, x ≤ 0 → (a i ti).2.2 x = (a j tj).2.2 x) →
        retPrefix i ti = retPrefix j tj →
        (obs i ti ⊆ obs j tj ∨ obs j tj ⊆ obs i ti) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro ti tj hd hti htj hq hx hxle hf hret
        have hagree := stepAt_agree hq hx hf hxle
        have liftBoth (ui uj : ℕ) (hi : ti ≤ ui) (hj : tj ≤ uj)
            (gi : ∀ s, ti + 1 ≤ s → s < ui → 1 ≤ (a i s).2.1)
            (gj : ∀ s, tj + 1 ≤ s → s < uj → 1 ≤ (a j s).2.1) :
            (obs i ui ⊆ obs j uj ∨ obs j uj ⊆ obs i ui) →
            (obs i ti ⊆ obs j tj ∨ obs j tj ⊆ obs i ti) :=
          Or.imp (extend i j ti tj ui uj htj hj (by omega) hf gi)
            (extend j i tj ti uj ui hti hi hxle (fun x h => (hf x h).symm) gj)
        by_cases hti_end : ti = T i
        · apply liftBoth (T i + 1) (tj + 1) (by omega) (by omega) (by intros; omega) (by intros; omega)
          exact Or.inl (emptyEnd _ _ _)
        by_cases htj_end : tj = T j
        · apply liftBoth (ti + 1) (T j + 1) (by omega) (by omega) (by intros; omega) (by intros; omega)
          exact Or.inr (emptyEnd _ _ _)
        · have hti_lt : ti < T i := by omega
          have htj_lt : tj < T j := by omega
          have hsome_i : stepAt (a i ti) = some (a i (ti + 1)) := hvalid i ti hti_lt
          have hsome_j : stepAt (a j tj) = some (a j (tj + 1)) := (hvalid j) tj htj_lt
          have hnext := hagree.2 hsome_i hsome_j
          have hret_i : retPred i ti = false := by
            simp only [retPred, decide_eq_false_iff_not]
            omega
          have hret_j : retPred j tj = false := by
            simp only [retPred, decide_eq_false_iff_not]
            omega
          have hret_next : retPrefix i (ti + 1) = retPrefix j (tj + 1) := by
            rw [retPrefix_succ, retPrefix_succ, hret_i, hret_j]
            simp [hret]
          by_cases hx_next : (a i (ti + 1)).2.1 ≤ 0
          · apply liftBoth (ti+1) (tj+1) (by omega) (by omega) (by intros; omega) (by intros; omega)
            exact ih (T i - (ti + 1)) (by omega) (ti + 1) (tj + 1) rfl
              (by omega) (by omega) hnext.1 hnext.2.1 hx_next hnext.2.2 hret_next
          · have hmove := stepAt_move_abs hsome_i
            have hx_eq1_i : (a i (ti + 1)).2.1 = 1 := by omega
            have hx_eq1_j : (a j (tj + 1)).2.1 = 1 := by rw [← hnext.2.1]; exact hx_eq1_i
            rcases exists_first_return i ti hti_lt hx_eq1_i with
              ⟨ti', hti'_gt, hti'_le, hti'_pos, hti'_tape, hti'_ret, gi⟩
            rcases exists_first_return j tj htj_lt hx_eq1_j with
              ⟨tj', htj'_gt, htj'_le, htj'_pos, htj'_tape, htj'_ret, gj⟩
            rcases retPrefix_mono i ti' (T i) hti'_le with ⟨tail_i, htail_i⟩
            rcases retPrefix_mono j tj' (T j) htj'_le with ⟨tail_j, htail_j⟩
            have heq_all :
                (retPrefix i (ti + 1) ++ [(a i ti').1]) ++ (tail_i ++ tail) =
                (retPrefix j (tj + 1) ++ [(a j tj').1]) ++ tail_j := by
              rw [← hti'_ret, ← htj'_ret, ← List.append_assoc, ← htail_i, ← htail_j]
              exact htail.symm
            rw [hret_next] at heq_all
            simp only [List.append_assoc] at heq_all
            have hcons :
                [(a i ti').1] ++ (tail_i ++ tail) = [(a j tj').1] ++ tail_j :=
              List.append_cancel_left heq_all
            have hq_eq : (a i ti').1 = (a j tj').1 := by
              have h := congrArg List.head? hcons
              simpa using h
            have hret_eq : retPrefix i ti' = retPrefix j tj' := by
              rw [hti'_ret, htj'_ret, hret_next, hq_eq]
            have htape_eq : ∀ x : ℤ, x ≤ 0 → (a i ti').2.2 x = (a j tj').2.2 x := by
              intro x hx0
              rw [hti'_tape x hx0, htj'_tape x hx0]
              exact hnext.2.2 x hx0
            apply liftBoth ti' tj' (by omega) (by omega) gi gj
            exact ih (T i - ti') (by omega) ti' tj' rfl
              hti'_le htj'_le hq_eq (by rw [hti'_pos, htj'_pos]) (by omega) htape_eq hret_eq
    exact hsim (T i - 0) 0 0 rfl (Nat.zero_le _) (Nat.zero_le _)
      (hq0 i j) (by rw [(hpos i).1, (hpos j).1]) (by rw [(hpos i).1]) (htape0 i j) (by simp [retPrefix])
  have hlen (i : Fin n) : (retPrefix i (T i)).length ≤ r := by
    simpa only [retPrefix, List.length_map, retPred] using hsize i
  let d0 : Fin k := ⟨0, by omega⟩
  let pad : Fin n → (Fin r → Fin k) := fun i idx => (retPrefix i (T i)).getD idx.val d0
  have hpref_of_pad : ∀ i j : Fin n, pad i = pad j →
      (retPrefix i (T i)).length ≤ (retPrefix j (T j)).length →
      ∃ tail : List (Fin k), retPrefix j (T j) = retPrefix i (T i) ++ tail := by
    intro i j hpad hle_len
    have hlen_i : (retPrefix i (T i)).length ≤ r := hlen i
    refine ⟨(retPrefix j (T j)).drop (retPrefix i (T i)).length, ?_⟩
    have htake : (retPrefix j (T j)).take (retPrefix i (T i)).length = retPrefix i (T i) := by
      apply List.ext_getElem
      · simp [hle_len]
      · intro m h1 h2
        have hm_r : m < r := lt_of_lt_of_le h2 hlen_i
        have hm_j : m < (retPrefix j (T j)).length := lt_of_lt_of_le h2 hle_len
        have hval : (retPrefix i (T i)).getD m d0 = (retPrefix j (T j)).getD m d0 :=
          congrFun hpad ⟨m, hm_r⟩
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hm_j,
          Option.getD_some] at hval
        rw [List.getElem_take]
        exact hval.symm
    have htd := (List.take_append_drop (retPrefix i (T i)).length (retPrefix j (T j))).symm
    rwa [htake] at htd
  have hbound (w : Fin r → Fin k) : (Finset.univ.filter (fun i => pad i = w)).card ≤ d := by
    let F := Finset.univ.filter (fun i => pad i = w)
    change F.card ≤ d
    by_cases hF : F.Nonempty
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F (fun i => (obs i 0).card) hF
      have inc : F ⊆ (seen j).toFinset := by
        intro i hi
        have hp : pad i = pad j :=
          (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
        have sub : obs i 0 ⊆ obs j 0 := by
          have cmp : obs i 0 ⊆ obs j 0 ∨ obs j 0 ⊆ obs i 0 := by
            rcases le_total (retPrefix i (T i)).length (retPrefix j (T j)).length with h | h
            · exact hprefix i j (hpref_of_pad i j hp h)
            · exact (hprefix j i (hpref_of_pad j i hp.symm h)).symm
          rcases cmp with h | h
          · exact h
          · exact (Finset.eq_of_subset_of_card_le h (hmax i hi)).symm.subset
        have hii : i ∈ obs i 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, T i, Nat.zero_le _, le_rfl, (hpos i).2,
            fun _ _ => rfl⟩
        obtain ⟨_, t, _, ht, hit⟩ := Finset.mem_filter.mp (sub hii)
        exact List.mem_toFinset.mpr (hseen j i t ht hit)
      exact (Finset.card_le_card inc).trans ((seen j).toFinset_card_le.trans (hlens j))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]
  have he := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := pad) (fun i _ => Finset.mem_univ (pad i))
  have h := he.le.trans (Finset.sum_le_sum (fun w _ => hbound w))
  simpa [Fintype.card_fun, mul_comm] using h
