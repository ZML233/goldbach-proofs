import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

private lemma no_int_in_unit_open {q : ℚ} (h0 : 0 < q) (h1 : q < 1) (z : ℤ) : q ≠ (z : ℚ) := by
  intro heq
  rw [heq] at h0 h1
  have hz0 : (0 : ℤ) < z := by exact_mod_cast h0
  have hz1 : z < (1 : ℤ) := by exact_mod_cast h1
  omega

private lemma sum_int_vals {α : Type*} (S : Finset α) (f : α → ℚ)
    (hf : ∀ a ∈ S, ∃ z : ℤ, f a = (z : ℚ)) :
    ∃ z : ℤ, ∑ a ∈ S, f a = (z : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨za, hza⟩
    rcases ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) with ⟨zs, hzs⟩
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs]
    push_cast
    rfl

theorem Conjectures.Goldbach.Hpz67aDirection : (by
  classical
  exact
    ∀ (n : ℕ) (p : Fin 2 → Equiv.Perm (Fin n)),
      let P := fun (x : Fin n → ℚ) (s : Fin 2) (t : Fin (n+1)) =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), x (p s i)
      ∀ x : Fin n → ℚ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
        (∃ i, 0 < x i ∧ x i < 1) →
        ∃ d : Fin n → ℚ, (∃ i, d i ≠ 0) ∧
          (∀ i, d i = 0 ∨ ((d i = 1 ∨ d i = -1) ∧ 0 < x i ∧ x i < 1)) ∧
          ∀ s t, (∃ z : ℤ, P x s t = (z : ℚ)) → P d s t = 0) := by
  classical
  intro n p
  dsimp only
  intro x hx01 hexF
  let P : (Fin n → ℚ) → Fin 2 → Fin (n + 1) → ℚ := fun y s t =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), y (p s i)
  let isInt : Fin 2 → Fin (n + 1) → Prop := fun s t => ∃ z : ℤ, P x s t = (z : ℚ)
  let pos : Fin 2 → Fin n → ℕ := fun s i => ((p s).symm i).val
  let inTail : Fin 2 → Fin n → Prop := fun s i => ∀ t : Fin (n + 1), isInt s t → t.val ≤ pos s i
  let sameBlk : Fin 2 → Fin n → Fin n → Prop := fun s i j =>
    ∀ t : Fin (n + 1), isInt s t → (pos s i < t.val ↔ pos s j < t.val)
  have hP_rew : ∀ (d : Fin n → ℚ) (s : Fin 2) (t : Fin (n + 1)),
      P d s t = ∑ i : Fin n, if pos s i < t.val then d i else 0 := by
    intro d s t
    dsimp only [P, pos]
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (p s) _ _ (fun k => ?_)
    simp only [Equiv.symm_apply_apply]
  have hpartner : ∀ (s : Fin 2) (u : Fin n),
      0 < x u → x u < 1 → ¬inTail s u →
      ∃ v : Fin n, 0 < x v ∧ x v < 1 ∧ v ≠ u ∧ sameBlk s u v := by
    intro s u hu0 hu1 hnt
    dsimp only [inTail] at hnt
    push Not at hnt
    let R : Finset (Fin (n + 1)) := Finset.univ.filter (fun t => isInt s t ∧ pos s u < t.val)
    have hRne : R.Nonempty := by
      rcases hnt with ⟨t, htint, htgt⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htint, htgt⟩⟩
    let tR : Fin (n + 1) := R.min' hRne
    have htR_mem : isInt s tR ∧ pos s u < tR.val :=
      (Finset.mem_filter.mp (Finset.min'_mem R hRne)).2
    let L : Finset (Fin (n + 1)) := Finset.univ.filter (fun t => isInt s t ∧ t.val ≤ pos s u)
    have hLne : L.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ⟨0, ?_⟩, Nat.zero_le _⟩⟩
      dsimp only [P]
      simp
    let tL : Fin (n + 1) := L.max' hLne
    have htL_mem : isInt s tL ∧ tL.val ≤ pos s u :=
      (Finset.mem_filter.mp (Finset.max'_mem L hLne)).2
    have hblk_in : ∀ i : Fin n, tL.val ≤ pos s i → pos s i < tR.val → sameBlk s u i := by
      intro i hiL hiR t htint
      by_cases htu : pos s u < t.val
      · have htR_le : tR ≤ t :=
          Finset.min'_le R t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htint, htu⟩)
        have hti : pos s i < t.val := lt_of_lt_of_le hiR htR_le
        simp only [htu, hti]
      · have hle_u : t.val ≤ pos s u := Nat.le_of_not_lt htu
        have ht_leL : t ≤ tL :=
          Finset.le_max' L t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htint, hle_u⟩)
        have hnoti : ¬(pos s i < t.val) := by
          have : t.val ≤ tL.val := ht_leL
          omega
        simp only [htu, hnoti]
    let Seg : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => tL.val ≤ k.val ∧ k.val < tR.val)
    have hseg_sum : ∃ z : ℤ, ∑ k ∈ Seg, x (p s k) = (z : ℚ) := by
      rcases htR_mem.1 with ⟨zR, hzR⟩
      rcases htL_mem.1 with ⟨zL, hzL⟩
      refine ⟨zR - zL, ?_⟩
      have hunion :
          Finset.univ.filter (fun k : Fin n => k.val < tL.val) ∪ Seg =
            Finset.univ.filter (fun k : Fin n => k.val < tR.val) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Seg]
        have hLR : tL.val < tR.val := lt_of_le_of_lt htL_mem.2 htR_mem.2
        omega
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => k.val < tL.val)) Seg := by
        refine Finset.disjoint_left.mpr (fun k h1 h2 => ?_)
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hsum_u := Finset.sum_union (f := fun k => x (p s k)) hdisj
      rw [hunion] at hsum_u
      change P x s tR = P x s tL + ∑ k ∈ Seg, x (p s k) at hsum_u
      push_cast
      linarith
    by_contra hno
    push Not at hno
    let ku : Fin n := (p s).symm u
    have hku_mem : ku ∈ Seg := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ku, htL_mem.2, htR_mem.2⟩
    have hrest_int : ∀ k ∈ Seg.erase ku, ∃ z : ℤ, x (p s k) = (z : ℚ) := by
      intro k hk
      have hkne : k ≠ ku := (Finset.mem_erase.mp hk).1
      have hkseg := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
      let v : Fin n := p s k
      have hv_ne : v ≠ u := by
        intro heq
        apply hkne
        dsimp only [ku]
        rw [← heq]
        exact ((p s).symm_apply_apply k).symm
      have hv_pos : pos s v = k.val := by
        dsimp only [pos, v]
        rw [(p s).symm_apply_apply k]
      have hsame : sameBlk s u v := hblk_in v (hv_pos ▸ hkseg.1) (hv_pos ▸ hkseg.2)
      have hnotF : ¬(0 < x v ∧ x v < 1) := by
        intro ⟨h0, h1⟩
        exact hno v h0 h1 hv_ne hsame
      have h01 := hx01 v
      by_cases hv0 : x v = 0
      · exact ⟨0, by simp only [Int.cast_zero]; exact hv0⟩
      · have hvpos : 0 < x v := lt_of_le_of_ne h01.1 (Ne.symm hv0)
        have hv1 : x v = 1 := le_antisymm h01.2 (by
          by_contra hlt
          exact hnotF ⟨hvpos, lt_of_le_of_ne h01.2 (ne_of_lt (not_le.mp hlt))⟩)
        exact ⟨1, by simp only [Int.cast_one]; exact hv1⟩
    rcases sum_int_vals (Seg.erase ku) (fun k => x (p s k)) hrest_int with ⟨zrest, hzrest⟩
    rcases hseg_sum with ⟨zseg, hzseg⟩
    have hsplit := Finset.add_sum_erase Seg (fun k => x (p s k)) hku_mem
    have hpku : p s ku = u := (p s).apply_symm_apply u
    rw [hpku, hzrest, hzseg] at hsplit
    have hxu_int : x u = ((zseg - zrest : ℤ) : ℚ) := by
      push_cast
      linarith
    exact no_int_in_unit_open hu0 hu1 (zseg - zrest) hxu_int
  let flip : Fin 2 → Fin 2 := fun s => if s = 0 then 1 else 0
  have hflip_ne : ∀ s : Fin 2, flip s ≠ s := by
    intro s; fin_cases s <;> decide
  have hflip_flip : ∀ s : Fin 2, flip (flip s) = s := by
    intro s; fin_cases s <;> decide
  have hfin2_cases : ∀ (s0 s : Fin 2), s = s0 ∨ s = flip s0 := by
    intro s0 s; fin_cases s0 <;> fin_cases s <;> simp [flip]
  have hbuild_from : ∀ (s0 : Fin 2) (u0 : Fin n),
      0 < x u0 → x u0 < 1 →
      (inTail s0 u0 ∨ ∀ s : Fin 2, ∀ u : Fin n, 0 < x u → x u < 1 → ¬inTail s u) →
      ∃ d : Fin n → ℚ, (∃ i, d i ≠ 0) ∧
        (∀ i, d i = 0 ∨ ((d i = 1 ∨ d i = -1) ∧ 0 < x i ∧ x i < 1)) ∧
        ∀ s t, isInt s t → P d s t = 0 := by
    intro s0 u0 hu0_0 hu0_1 hstart
    let side : ℕ → Fin 2 := fun m => if Even m then flip s0 else s0
    have hside_succ : ∀ m : ℕ, side (m + 1) = flip (side m) := by
      intro m
      dsimp only [side]
      by_cases hm : Even m
      · have hm1 : ¬Even (m + 1) := by
          rcases hm with ⟨k, hk⟩
          intro ⟨k', hk'⟩
          omega
        simp only [hm, hm1, ite_true, ite_false, hflip_flip]
      · have hm1 : Even (m + 1) := by
          have hodd : m % 2 = 1 := by
            have := Nat.mod_two_eq_zero_or_one m
            rcases this with h0 | h1
            · exfalso; exact hm ⟨m / 2, by omega⟩
            · exact h1
          exact ⟨m / 2 + 1, by omega⟩
        simp only [hm, hm1, ite_true, ite_false]
    let step : ℕ → Fin n → Fin n := fun m u =>
      if h : 0 < x u ∧ x u < 1 ∧ ¬inTail (side m) u then
        Classical.choose (hpartner (side m) u h.1 h.2.1 h.2.2)
      else u
    obtain ⟨u, hu0, hu_succ⟩ : ∃ u : ℕ → Fin n, u 0 = u0 ∧ ∀ m, u (m + 1) = step m (u m) :=
      ⟨fun m => Nat.rec u0 step m, rfl, fun _ => rfl⟩
    have hu_inF : ∀ m : ℕ, 0 < x (u m) ∧ x (u m) < 1 := by
      intro m
      induction m with
      | zero => rw [hu0]; exact ⟨hu0_0, hu0_1⟩
      | succ m ih =>
        rw [hu_succ m]
        dsimp only [step]
        split_ifs with h
        · have hsp := Classical.choose_spec (hpartner (side m) (u m) h.1 h.2.1 h.2.2)
          exact ⟨hsp.1, hsp.2.1⟩
        · exact ih
    have hu_edge : ∀ m : ℕ, ¬inTail (side m) (u m) →
        u (m + 1) ≠ u m ∧ sameBlk (side m) (u m) (u (m + 1)) := by
      intro m hnt
      have hcond : 0 < x (u m) ∧ x (u m) < 1 ∧ ¬inTail (side m) (u m) :=
        ⟨(hu_inF m).1, (hu_inF m).2, hnt⟩
      have hsp := Classical.choose_spec (hpartner (side m) (u m) hcond.1 hcond.2.1 hcond.2.2)
      have heq : u (m + 1) = Classical.choose (hpartner (side m) (u m) hcond.1 hcond.2.1 hcond.2.2) := by
        rw [hu_succ m]
        dsimp only [step]
        split_ifs
        rfl
      rw [heq]
      exact ⟨hsp.2.2.1, hsp.2.2.2⟩
    let stopAt : ℕ → Prop := fun L => inTail (side L) (u L) ∨ ∃ k < L, u k = u L
    have hex_stop : ∃ L : ℕ, stopAt L := by
      refine Classical.byContradiction fun hno => ?_
      dsimp only [stopAt] at hno
      push Not at hno
      have hinj : Function.Injective (fun i : Fin (n + 1) => u i.val) := by
        intro i j heq
        by_contra hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        rcases hlt_or with hlt | hlt
        · exact (hno j.val).2 i.val hlt heq
        · exact (hno i.val).2 j.val hlt heq.symm
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    let L : ℕ := @Nat.find stopAt (Classical.decPred stopAt) hex_stop
    have hL_stop : stopAt L := @Nat.find_spec stopAt (Classical.decPred stopAt) hex_stop
    have hL_min : ∀ m < L, ¬inTail (side m) (u m) ∧ ∀ k < m, u k ≠ u m := by
      intro m hm
      have h := @Nat.find_min stopAt (Classical.decPred stopAt) hex_stop m hm
      dsimp only [stopAt] at h
      push Not at h
      exact h
    have hu_inj_lt : ∀ a b : ℕ, a < L → b < L → u a = u b → a = b := by
      intro a b ha hb heq
      rcases lt_trichotomy a b with hlt | heq' | hgt
      · exact absurd heq ((hL_min b hb).2 a hlt)
      · exact heq'
      · exact absurd heq.symm ((hL_min a ha).2 b hgt)
    have hmk_dir : ∀ (a b : ℕ) (hab : a < b),
        (∀ r s, a ≤ r → r < b → a ≤ s → s < b → u r = u s → r = s) →
        (∀ r, a ≤ r → r < b → 0 < x (u r) ∧ x (u r) < 1) →
        (∀ s : Fin 2, ∀ t : Fin (n + 1), isInt s t →
          (∑ r ∈ Finset.Ico a b, if pos s (u r) < t.val then (if Even r then (1 : ℚ) else -1) else 0) = 0) →
        ∃ d : Fin n → ℚ, (∃ i, d i ≠ 0) ∧
          (∀ i, d i = 0 ∨ ((d i = 1 ∨ d i = -1) ∧ 0 < x i ∧ x i < 1)) ∧
          ∀ s t, isInt s t → P d s t = 0 := by
      intro a b hab hinj hinF hcancel
      let d : Fin n → ℚ := fun (i : Fin n) =>
        ∑ r ∈ Finset.Ico a b, @ite ℚ (u r = i) ((inferInstance : DecidableEq (Fin n)) (u r) i) (if Even r then (1 : ℚ) else -1) 0
      have hd_at : ∀ r, a ≤ r → r < b → d (u r) = if Even r then (1 : ℚ) else -1 := by
        intro r hra hrb
        dsimp only [d]
        have hrew : ∀ r' ∈ Finset.Ico a b,
            (if u r' = u r then (if Even r' then (1 : ℚ) else -1) else 0) =
              if r' = r then (if Even r' then (1 : ℚ) else -1) else 0 := by
          intro r' hr'
          have hr'm := Finset.mem_Ico.mp hr'
          have hiff : u r' = u r ↔ r' = r :=
            ⟨fun h => hinj r' r hr'm.1 hr'm.2 hra hrb h, fun h => h ▸ rfl⟩
          simp only [hiff]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.Ico a b) r]
        have hrm : r ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hra, hrb⟩
        simp only [hrm, ite_true]
      refine ⟨d, ?_, ?_, ?_⟩
      · refine ⟨u a, ?_⟩
        rw [hd_at a le_rfl hab]
        by_cases h : Even a <;> simp [h]
      · intro i
        by_cases hex : ∃ r ∈ Finset.Ico a b, u r = i
        · rcases hex with ⟨r, hr, rfl⟩
          have hrm := Finset.mem_Ico.mp hr
          right
          rw [hd_at r hrm.1 hrm.2]
          refine ⟨by by_cases h : Even r <;> simp [h], hinF r hrm.1 hrm.2⟩
        · left
          dsimp only [d]
          refine Finset.sum_eq_zero (fun r hr => ?_)
          have hne : u r ≠ i := fun h => hex ⟨r, hr, h⟩
          simp only [hne, ite_false]
      · intro s t htint
        rw [hP_rew d s t]
        have hswap :
            (∑ i : Fin n, if pos s i < t.val then d i else 0) =
              ∑ r ∈ Finset.Ico a b,
                if pos s (u r) < t.val then (if Even r then (1 : ℚ) else -1) else 0 := by
          have h1 : ∀ i : Fin n,
              (if pos s i < t.val then d i else 0) =
                ∑ r ∈ Finset.Ico a b,
                  if u r = i then (if pos s (u r) < t.val then (if Even r then (1 : ℚ) else -1) else 0) else 0 := by
            intro i
            dsimp only [d]
            by_cases hi : pos s i < t.val
            · simp only [hi, ite_true]
              refine Finset.sum_congr rfl (fun r _ => ?_)
              by_cases hri : u r = i
              · rw [hri]; simp only [hi, ite_true]
              · simp only [hri, ite_false]
            · simp only [hi, ite_false]
              symm
              refine Finset.sum_eq_zero (fun r _ => ?_)
              by_cases hri : u r = i
              · rw [hri]; simp only [hi, ite_false, ite_true]
              · simp only [hri, ite_false]
          rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_ite_eq Finset.univ (u r)]
          simp only [Finset.mem_univ, ite_true]
        rw [hswap]
        exact hcancel s t htint
    have hpair_cancel : ∀ (c m : ℕ) (f : ℕ → ℚ),
        (∀ j < m, f (c + 2 * j) + f (c + 2 * j + 1) = 0) →
        ∑ r ∈ Finset.Ico c (c + 2 * m), f r = 0 := by
      intro c m f hf
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep1 : c + 2 * (m + 1) = (c + 2 * m + 1) + 1 := by omega
        have hle1 : c ≤ c + 2 * m := by omega
        have hle2 : c ≤ c + 2 * m + 1 := by omega
        rw [hstep1, Finset.sum_Ico_succ_top hle2, Finset.sum_Ico_succ_top hle1]
        rw [ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), zero_add, hf m (Nat.lt_succ_self m)]
    have hsame_cancel : ∀ (s : Fin 2) (t : Fin (n + 1)), isInt s t →
        ∀ a b : ℕ, sameBlk s (u a) (u b) → (Even a ↔ ¬Even b) →
        (if pos s (u a) < t.val then (if Even a then (1 : ℚ) else -1) else 0) +
          (if pos s (u b) < t.val then (if Even b then (1 : ℚ) else -1) else 0) = 0 := by
      intro s t htint a b hsame hpar
      have hiff := hsame t htint
      by_cases ha : pos s (u a) < t.val
      · have hb : pos s (u b) < t.val := hiff.mp ha
        simp only [ha, hb, ite_true]
        by_cases he : Even a
        · have ho : ¬Even b := hpar.mp he
          simp only [he, ho, ite_true, ite_false]
          linarith
        · have ho : Even b := by
            by_contra hnb
            exact he (hpar.mpr hnb)
          simp only [he, ho, ite_true, ite_false]
          linarith
      · have hb : ¬(pos s (u b) < t.val) := fun h => ha (hiff.mpr h)
        simp only [ha, hb, ite_false, add_zero]
    have hpar_succ : ∀ r : ℕ, Even r ↔ ¬Even (r + 1) := by
      intro r
      constructor
      · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
      · intro hno
        have h := Nat.mod_two_eq_zero_or_one r
        rcases h with h0 | h1
        · exact ⟨r / 2, by omega⟩
        · exfalso; exact hno ⟨r / 2 + 1, by omega⟩
    rcases Classical.em (∃ k < L, u k = u L) with hrep | hrep
    · rcases hrep with ⟨k, hkL, hukL⟩
      have hlen_ge2 : k + 2 ≤ L := by
        have hne : u L ≠ u (L - 1) := by
          have h1 := (hu_edge (L - 1) (hL_min (L - 1) (by omega)).1).1
          have hL1 : L - 1 + 1 = L := by omega
          rwa [hL1] at h1
        by_contra hlt
        have heq : k = L - 1 := by omega
        subst heq
        exact hne hukL.symm
      have hcycle_solve : ∀ (a b : ℕ), k ≤ a → b = L → a + 2 ≤ b → Even (b - a) →
          sameBlk (side a) (u a) (u (a + 1)) →
          sameBlk (side (b - 1)) (u (b - 1)) (u a) →
          ∃ d : Fin n → ℚ, (∃ i, d i ≠ 0) ∧
            (∀ i, d i = 0 ∨ ((d i = 1 ∨ d i = -1) ∧ 0 < x i ∧ x i < 1)) ∧
            ∀ s t, isInt s t → P d s t = 0 := by
        intro a b hka hb hab heven hstart_blk hwrap_blk
        subst hb
        rcases heven with ⟨m, hm⟩
        have hbm : L = a + 2 * m := by omega
        refine hmk_dir a L (by omega)
          (fun r s hra hrb hsa hsb h => hu_inj_lt r s hrb hsb h)
          (fun r _ _ => hu_inF r) ?_
        intro s t htint
        have hcases := hfin2_cases (side a) s
        rcases hcases with rfl | rfl
        · rw [hbm]
          refine hpair_cancel a m _ (fun j hj => ?_)
          have hside_eq : side (a + 2 * j) = side a := by
            dsimp only [side]
            have hiff : Even (a + 2 * j) ↔ Even a := by
              constructor
              · rintro ⟨w, hw⟩; exact ⟨w - j, by omega⟩
              · rintro ⟨w, hw⟩; exact ⟨w + j, by omega⟩
            simp only [hiff]
          have hedge := (hu_edge (a + 2 * j) (hL_min (a + 2 * j) (by omega)).1).2
          rw [hside_eq] at hedge
          exact hsame_cancel (side a) t htint (a + 2 * j) (a + 2 * j + 1) hedge (hpar_succ _)
        · have hfirst_last :
              (∑ r ∈ Finset.Ico a L,
                  if pos (flip (side a)) (u r) < t.val then (if Even r then (1 : ℚ) else -1) else 0) =
                (if pos (flip (side a)) (u a) < t.val then (if Even a then (1 : ℚ) else -1) else 0) +
                (if pos (flip (side a)) (u (L - 1)) < t.val then (if Even (L - 1) then (1 : ℚ) else -1) else 0) +
                ∑ r ∈ Finset.Ico (a + 1) (L - 1),
                  if pos (flip (side a)) (u r) < t.val then (if Even r then (1 : ℚ) else -1) else 0 := by
            have hL1 : L = (L - 1) + 1 := by omega
            have haL1 : a ≤ L - 1 := by omega
            have ha1L1 : a + 1 ≤ L - 1 := by omega
            conv_lhs => rw [hL1, Finset.sum_Ico_succ_top haL1,
              Finset.sum_eq_sum_Ico_succ_bot (show a < L - 1 by omega)]
            linarith
          rw [hfirst_last]
          have hside_last : side (L - 1) = flip (side a) := by
            have h1 : side (L - 1) = side (a + 1) := by
              dsimp only [side]
              have hiff : Even (L - 1) ↔ Even (a + 1) := by
                constructor
                · rintro ⟨w, hw⟩; exact ⟨w - (m - 1), by omega⟩
                · rintro ⟨w, hw⟩; exact ⟨w + (m - 1), by omega⟩
              simp only [hiff]
            rw [h1, hside_succ a]
          have hpar_al : Even a ↔ ¬Even (L - 1) := by
            constructor
            · rintro ⟨w, hw⟩ ⟨w', hw'⟩; omega
            · intro hno
              have h := Nat.mod_two_eq_zero_or_one a
              rcases h with h0 | h1
              · exact ⟨a / 2, by omega⟩
              · exfalso; exact hno ⟨a / 2 + m, by omega⟩
          have hwrap : sameBlk (flip (side a)) (u a) (u (L - 1)) := by
            intro t' ht'
            rw [hside_last] at hwrap_blk
            exact (hwrap_blk t' ht').symm
          have hfl0 := hsame_cancel (flip (side a)) t htint a (L - 1) hwrap hpar_al
          have hmid_eq : L - 1 = (a + 1) + 2 * (m - 1) := by omega
          have hmid0 : ∑ r ∈ Finset.Ico (a + 1) ((a + 1) + 2 * (m - 1)),
              (if pos (flip (side a)) (u r) < t.val then (if Even r then (1 : ℚ) else -1) else 0) = 0 := by
            refine hpair_cancel (a + 1) (m - 1) _ (fun j hj => ?_)
            have hside_eq : side (a + 1 + 2 * j) = flip (side a) := by
              rw [← hside_succ a]
              dsimp only [side]
              have hiff : Even (a + 1 + 2 * j) ↔ Even (a + 1) := by
                constructor
                · rintro ⟨w, hw⟩; exact ⟨w - j, by omega⟩
                · rintro ⟨w, hw⟩; exact ⟨w + j, by omega⟩
              simp only [hiff]
            have hedge := (hu_edge (a + 1 + 2 * j) (hL_min (a + 1 + 2 * j) (by omega)).1).2
            rw [hside_eq] at hedge
            exact hsame_cancel (flip (side a)) t htint (a + 1 + 2 * j) (a + 1 + 2 * j + 1) hedge (hpar_succ _)
          rw [hfl0, zero_add, hmid_eq, hmid0]
      by_cases hev : Even (L - k)
      · have hwrap : sameBlk (side (L - 1)) (u (L - 1)) (u k) := by
          have h1 := (hu_edge (L - 1) (hL_min (L - 1) (by omega)).1).2
          have hL1 : L - 1 + 1 = L := by omega
          rw [hL1, ← hukL] at h1
          exact h1
        exact hcycle_solve k L le_rfl rfl hlen_ge2 hev
          (hu_edge k (hL_min k hkL).1).2 hwrap
      · have hodd_ge3 : k + 3 ≤ L := by
          by_contra hlt
          have : L - k = 2 := by omega
          exact hev ⟨1, by omega⟩
        have hev' : Even (L - (k + 1)) := by
          have h := Nat.mod_two_eq_zero_or_one (L - k)
          rcases h with h0 | h1
          · exfalso; exact hev ⟨(L - k) / 2, by omega⟩
          · exact ⟨(L - k - 1) / 2, by omega⟩
        have hside_kl : side (L - 1) = side k := by
          dsimp only [side]
          have hiff : Even (L - 1) ↔ Even k := by
            have hmod : (L - k) % 2 = 1 := by
              have h := Nat.mod_two_eq_zero_or_one (L - k)
              rcases h with h0 | h1
              · exfalso; exact hev ⟨(L - k) / 2, by omega⟩
              · exact h1
            constructor
            · rintro ⟨w, hw⟩; exact ⟨w - (L - k - 1) / 2, by omega⟩
            · rintro ⟨w, hw⟩; exact ⟨w + (L - k - 1) / 2, by omega⟩
          simp only [hiff]
        have hwrap : sameBlk (side (L - 1)) (u (L - 1)) (u (k + 1)) := by
          have h1 := (hu_edge (L - 1) (hL_min (L - 1) (by omega)).1).2
          have hL1 : L - 1 + 1 = L := by omega
          rw [hL1, ← hukL] at h1
          have h2 := (hu_edge k (hL_min k hkL).1).2
          rw [← hside_kl] at h2
          intro t' ht'
          exact (h1 t' ht').trans (h2 t' ht')
        exact hcycle_solve (k + 1) L (Nat.le_succ k) rfl (by omega) hev'
          (hu_edge (k + 1) (hL_min (k + 1) (by omega)).1).2 hwrap
    · have hL_tail : inTail (side L) (u L) := by
        rcases hL_stop with h | h
        · exact h
        · exact absurd h hrep
      have hu0_tail : inTail s0 u0 := by
        rcases hstart with h | hall
        · exact h
        · exfalso
          exact hall (side L) (u L) (hu_inF L).1 (hu_inF L).2 hL_tail
      have hinj_le : ∀ r s, 0 ≤ r → r < L + 1 → 0 ≤ s → s < L + 1 → u r = u s → r = s := by
        intro r s _ hr _ hs heq
        by_cases hrL : r = L
        · subst hrL
          by_cases hsL : s = L
          · exact hsL.symm
          · exfalso; exact hrep ⟨s, by omega, heq.symm⟩
        · by_cases hsL : s = L
          · subst hsL; exfalso; exact hrep ⟨r, by omega, heq⟩
          · exact hu_inj_lt r s (by omega) (by omega) heq
      refine hmk_dir 0 (L + 1) (Nat.succ_pos L) hinj_le (fun r _ _ => hu_inF r) ?_
      intro s t htint
      have hcases := hfin2_cases s0 s
      rcases hcases with hs_eq | hs_eq
      · rw [hs_eq] at htint ⊢
        have h0_skip : ¬(pos s0 (u 0) < t.val) := by
          rw [hu0]
          exact not_lt.mpr (hu0_tail t htint)
        rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos L)]
        simp only [h0_skip, ite_false, zero_add]
        by_cases hLev : Even L
        · rcases hLev with ⟨m, hm⟩
          have heq : L.succ = 1 + 2 * m := by omega
          rw [heq]
          refine hpair_cancel 1 m _ (fun j hj => ?_)
          have hside_eq : side (1 + 2 * j) = s0 := by
            dsimp only [side]
            have hodd : ¬Even (1 + 2 * j) := by rintro ⟨w, hw⟩; omega
            simp only [hodd, ite_false]
          have hedge := (hu_edge (1 + 2 * j) (hL_min (1 + 2 * j) (by omega)).1).2
          rw [hside_eq] at hedge
          exact hsame_cancel s0 t htint (1 + 2 * j) (1 + 2 * j + 1) hedge (hpar_succ _)
        · have hL_side : side L = s0 := by
            dsimp only [side]
            simp only [hLev, ite_false]
          have hL_skip : ¬(pos s0 (u L) < t.val) := by
            rw [← hL_side]
            exact not_lt.mpr (hL_tail t (hL_side.symm ▸ htint))
          have h1L : 1 ≤ L := by
            by_contra h0
            have hL0 : L = 0 := by omega
            rw [hL0] at hLev
            exact hLev ⟨0, rfl⟩
          rw [Finset.sum_Ico_succ_top h1L]
          simp only [hL_skip, ite_false, add_zero]
          have hL_m : ∃ m : ℕ, L = 1 + 2 * m := by
            have h := Nat.mod_two_eq_zero_or_one L
            rcases h with h0 | h1
            · exfalso; exact hLev ⟨L / 2, by omega⟩
            · exact ⟨L / 2, by omega⟩
          rcases hL_m with ⟨m, hm⟩
          rw [hm]
          refine hpair_cancel 1 m _ (fun j hj => ?_)
          have hside_eq : side (1 + 2 * j) = s0 := by
            dsimp only [side]
            have hodd : ¬Even (1 + 2 * j) := by rintro ⟨w, hw⟩; omega
            simp only [hodd, ite_false]
          have hedge := (hu_edge (1 + 2 * j) (hL_min (1 + 2 * j) (by omega)).1).2
          rw [hside_eq] at hedge
          exact hsame_cancel s0 t htint (1 + 2 * j) (1 + 2 * j + 1) hedge (hpar_succ _)
      · rw [hs_eq] at htint ⊢
        by_cases hLev : Even L
        · have hL_side : side L = flip s0 := by
            dsimp only [side]
            simp only [hLev, ite_true]
          have hL_skip : ¬(pos (flip s0) (u L) < t.val) := by
            rw [← hL_side]
            exact not_lt.mpr (hL_tail t (hL_side.symm ▸ htint))
          rw [Finset.sum_Ico_succ_top (Nat.zero_le L)]
          simp only [hL_skip, ite_false, add_zero]
          rcases hLev with ⟨m, hm⟩
          have heq : L = 0 + 2 * m := by omega
          rw [heq]
          refine hpair_cancel 0 m _ (fun j hj => ?_)
          have hside_eq : side (0 + 2 * j) = flip s0 := by
            dsimp only [side]
            have hev : Even (0 + 2 * j) := ⟨j, by omega⟩
            simp only [hev, ite_true]
          have hedge := (hu_edge (0 + 2 * j) (hL_min (0 + 2 * j) (by omega)).1).2
          rw [hside_eq] at hedge
          exact hsame_cancel (flip s0) t htint (0 + 2 * j) (0 + 2 * j + 1) hedge (hpar_succ _)
        · have hL_m : ∃ m : ℕ, L + 1 = 0 + 2 * m := by
            have h := Nat.mod_two_eq_zero_or_one L
            rcases h with h0 | h1
            · exfalso; exact hLev ⟨L / 2, by omega⟩
            · exact ⟨L / 2 + 1, by omega⟩
          rcases hL_m with ⟨m, hm⟩
          rw [hm]
          refine hpair_cancel 0 m _ (fun j hj => ?_)
          have hside_eq : side (0 + 2 * j) = flip s0 := by
            dsimp only [side]
            have hev : Even (0 + 2 * j) := ⟨j, by omega⟩
            simp only [hev, ite_true]
          have hedge := (hu_edge (0 + 2 * j) (hL_min (0 + 2 * j) (by omega)).1).2
          rw [hside_eq] at hedge
          exact hsame_cancel (flip s0) t htint (0 + 2 * j) (0 + 2 * j + 1) hedge (hpar_succ _)
  by_cases htail_ex : ∃ s : Fin 2, ∃ u : Fin n, 0 < x u ∧ x u < 1 ∧ inTail s u
  · rcases htail_ex with ⟨s0, u0, hu0, hu1, ht⟩
    exact hbuild_from s0 u0 hu0 hu1 (Or.inl ht)
  · push Not at htail_ex
    rcases hexF with ⟨u0, hu0, hu1⟩
    exact hbuild_from 0 u0 hu0 hu1 (Or.inr htail_ex)
