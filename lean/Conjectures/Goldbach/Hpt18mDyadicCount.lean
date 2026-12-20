import Mathlib

private def hpt18m_rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, m => (m % 2) * 2 ^ h + hpt18m_rev h (m / 2)

private lemma hpt18m_rev_lt (h m : ℕ) : hpt18m_rev h m < 2 ^ h := by
  induction h generalizing m with
  | zero => simp [hpt18m_rev]
  | succ h ih =>
      simp only [hpt18m_rev]
      have h2 := ih (m / 2)
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega

private lemma hpt18m_rev_div (h j m : ℕ) (hj : j ≤ h) :
    hpt18m_rev h m / 2 ^ (h - j) = hpt18m_rev j (m % 2 ^ j) := by
  induction j generalizing h m with
  | zero =>
      simp only [Nat.sub_zero, pow_zero, Nat.mod_one, hpt18m_rev]
      exact Nat.div_eq_of_lt (hpt18m_rev_lt h m)
  | succ j ih =>
      cases h with
      | zero => omega
      | succ h =>
          have hjh : j ≤ h := by omega
          have hsub : h + 1 - (j + 1) = h - j := by omega
          rw [hsub]
          simp only [hpt18m_rev]
          have hsplit : 2 ^ h = 2 ^ j * 2 ^ (h - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjh]
          have hpos : 0 < 2 ^ (h - j) := pow_pos (by omega) _
          have hdiv : ((m % 2) * 2 ^ h + hpt18m_rev h (m / 2)) / 2 ^ (h - j) =
              (m % 2) * 2 ^ j + hpt18m_rev h (m / 2) / 2 ^ (h - j) := by
            rw [hsplit, ← mul_assoc, mul_comm ((m % 2) * 2 ^ j) (2 ^ (h - j)), Nat.mul_add_div hpos]
          rw [hdiv, ih h (m / 2) hjh]
          have hmod2 : (m % 2 ^ (j + 1)) % 2 = m % 2 := by
            have hd : 2 ∣ 2 ^ (j + 1) := by rw [pow_succ]; exact dvd_mul_left 2 _
            exact Nat.mod_mod_of_dvd m hd
          have hdiv2 : (m % 2 ^ (j + 1)) / 2 = (m / 2) % 2 ^ j := by
            rw [pow_succ, mul_comm (2 ^ j) 2, Nat.mod_mul_right_div_self]
          rw [hmod2, hdiv2]

private lemma hpt18m_rev_inj (j : ℕ) :
    ∀ a < 2 ^ j, ∀ b < 2 ^ j, hpt18m_rev j a = hpt18m_rev j b → a = b := by
  induction j with
  | zero =>
      intro a ha b hb _
      simp only [pow_zero] at ha hb
      omega
  | succ j ih =>
      intro a ha b hb heq
      simp only [hpt18m_rev] at heq
      have hra := hpt18m_rev_lt j (a / 2)
      have hrb := hpt18m_rev_lt j (b / 2)
      have hma : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hmb : b % 2 < 2 := Nat.mod_lt b (by omega)
      have hmod : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · omega
        · simp [ha0, hb1] at heq; omega
        · simp [ha1, hb0] at heq; omega
        · omega
      have hrev_eq : hpt18m_rev j (a / 2) = hpt18m_rev j (b / 2) := by
        rw [hmod] at heq
        omega
      have ha2 : a / 2 < 2 ^ j := by
        rw [pow_succ] at ha; omega
      have hb2 : b / 2 < 2 ^ j := by
        rw [pow_succ] at hb; omega
      have hdiv_eq : a / 2 = b / 2 := ih (a / 2) ha2 (b / 2) hb2 hrev_eq
      have := Nat.div_add_mod a 2
      have := Nat.div_add_mod b 2
      omega

private lemma hpt18m_card_le_D (h D j : ℕ) (hj : j < h) (f : ℕ → ℕ)
    (hant : Antitone f) (hf0 : f 0 ≤ D) :
    ((Finset.range (2 ^ j)).filter (fun k => f (k * 2 ^ (h - j)) ≠ f ((k + 1) * 2 ^ (h - j)))).card ≤ D := by
  classical
  have htele : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (f (k * 2 ^ (h - j)) - f ((k + 1) * 2 ^ (h - j)))) +
        f (m * 2 ^ (h - j)) = f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hle : f ((m + 1) * 2 ^ (h - j)) ≤ f (m * 2 ^ (h - j)) :=
          hant (Nat.mul_le_mul_right _ (Nat.le_succ m))
        omega
  have h1 :
      ((Finset.range (2 ^ j)).filter (fun k => f (k * 2 ^ (h - j)) ≠ f ((k + 1) * 2 ^ (h - j)))).card ≤
      ∑ k ∈ Finset.range (2 ^ j), (f (k * 2 ^ (h - j)) - f ((k + 1) * 2 ^ (h - j))) := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    have hle : f ((k + 1) * 2 ^ (h - j)) ≤ f (k * 2 ^ (h - j)) :=
      hant (Nat.mul_le_mul_right _ (Nat.le_succ k))
    split_ifs <;> omega
  have ht := htele (2 ^ j)
  omega

theorem Conjectures.Goldbach.Hpt18mDyadicCount : (by
  classical
  exact
    ∀ h D : ℕ,
      let n := 2 ^ h
      let valid := fun f : ℕ → ℕ => Antitone f ∧ f 0 ≤ D
      let A := fun (f : ℕ → ℕ) (j : ℕ) => (Finset.range (2 ^ j)).filter (fun k =>
        f (k * 2 ^ (h - j)) ≠ f ((k + 1) * 2 ^ (h - j)))
      ((∀ f, valid f →
        (2 + ∑ j ∈ Finset.range h, (A f j).card) ≤ 2 + ∑ j ∈ Finset.range h, min (2 ^ j) D) ∧
       (∀ f g, valid f → valid g → f 0 = g 0 → f n = g n →
        (∀ j < h, ∀ k ∈ A f j, f ((2 * k + 1) * 2 ^ (h - j - 1)) = g ((2 * k + 1) * 2 ^ (h - j - 1))) →
        ∀ i ≤ n, f i = g i) ∧
       ∃ f, valid f ∧ ∀ j < h, (A f j).card = min (2 ^ j) D)) := by
  classical
  dsimp only
  intro h D
  set n := 2 ^ h
  set A := fun (f : ℕ → ℕ) (j : ℕ) => (Finset.range (2 ^ j)).filter (fun k =>
    f (k * 2 ^ (h - j)) ≠ f ((k + 1) * 2 ^ (h - j)))
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    refine Nat.add_le_add_left (Finset.sum_le_sum fun j hj => ?_) 2
    refine le_min ?_ (hpt18m_card_le_D h D j (Finset.mem_range.mp hj) f hf.1 hf.2)
    calc (A f j).card ≤ (Finset.range (2 ^ j)).card := Finset.card_filter_le _ _
      _ = 2 ^ j := Finset.card_range _
  · intro f g hf hg h0 hn hmid
    have hlevel : ∀ j ≤ h, ∀ k ≤ 2 ^ j, f (k * 2 ^ (h - j)) = g (k * 2 ^ (h - j)) := by
      intro j
      induction j with
      | zero =>
          intro _ k hk
          simp only [pow_zero, Nat.sub_zero] at hk ⊢
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
          · simpa using h0
          · simpa [n] using hn
      | succ j ih =>
          intro hj k hk
          have hjlt : j < h := by omega
          have hih := ih (by omega)
          have hpow : 2 * 2 ^ (h - (j + 1)) = 2 ^ (h - j) := by
            have heq : h - j = (h - (j + 1)) + 1 := by omega
            rw [heq, pow_succ, mul_comm]
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hm : m ≤ 2 ^ j := by rw [pow_succ] at hk; omega
            have hidx : (m + m) * 2 ^ (h - (j + 1)) = m * 2 ^ (h - j) := by
              rw [← hpow]; ring
            rw [hidx]
            exact hih m hm
          · have hm : m < 2 ^ j := by rw [pow_succ] at hk; omega
            by_cases hmA : m ∈ A f j
            · have hsub : h - (j + 1) = h - j - 1 := by omega
              rw [hsub]
              exact hmid j hjlt m hmA
            · have hfeq : f (m * 2 ^ (h - j)) = f ((m + 1) * 2 ^ (h - j)) := by
                by_contra hne
                exact hmA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hne⟩)
              have hgl : g (m * 2 ^ (h - j)) = f (m * 2 ^ (h - j)) := (hih m (by omega)).symm
              have hgr : g ((m + 1) * 2 ^ (h - j)) = f ((m + 1) * 2 ^ (h - j)) := (hih (m + 1) (by omega)).symm
              have hle1 : m * 2 ^ (h - j) ≤ (2 * m + 1) * 2 ^ (h - (j + 1)) := by
                rw [← hpow]
                have : m * (2 * 2 ^ (h - (j + 1))) = (2 * m) * 2 ^ (h - (j + 1)) := by ring
                rw [this]
                exact Nat.mul_le_mul_right _ (by omega)
              have hle2 : (2 * m + 1) * 2 ^ (h - (j + 1)) ≤ (m + 1) * 2 ^ (h - j) := by
                rw [← hpow]
                have : (m + 1) * (2 * 2 ^ (h - (j + 1))) = (2 * m + 2) * 2 ^ (h - (j + 1)) := by ring
                rw [this]
                exact Nat.mul_le_mul_right _ (by omega)
              have hf1 := hf.1 hle1
              have hf2 := hf.1 hle2
              have hg1 := hg.1 hle1
              have hg2 := hg.1 hle2
              omega
    intro i hi
    have hfull := hlevel h le_rfl i hi
    simpa [Nat.sub_self] using hfull
  · set M := min D (2 ^ h)
    set f : ℕ → ℕ := fun i => D - ((Finset.range M).filter (fun m => hpt18m_rev h m < i)).card
    have hvalid : Antitone f ∧ f 0 ≤ D := by
      refine ⟨?_, ?_⟩
      · intro i1 i2 hle
        have hsub : (Finset.range M).filter (fun m => hpt18m_rev h m < i1) ⊆
            (Finset.range M).filter (fun m => hpt18m_rev h m < i2) := by
          intro m hm
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hm).1, lt_of_lt_of_le (Finset.mem_filter.mp hm).2 hle⟩
        have hcle := Finset.card_le_card hsub
        exact Nat.sub_le_sub_left hcle D
      · simp [f]
    refine ⟨f, hvalid, ?_⟩
    intro j hj
    have hjle : j ≤ h := Nat.le_of_lt hj
    have hpow_le : 2 ^ j ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hjle
    have hA_eq : A f j = (Finset.range (min (2 ^ j) D)).image (hpt18m_rev j) := by
      ext k
      simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hk, hne⟩
        have hsub : (Finset.range M).filter (fun m => hpt18m_rev h m < k * 2 ^ (h - j)) ⊆
            (Finset.range M).filter (fun m => hpt18m_rev h m < (k + 1) * 2 ^ (h - j)) := by
          intro m hm
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hm).1, lt_of_lt_of_le (Finset.mem_filter.mp hm).2
              (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩
        have hstrict :
            ((Finset.range M).filter (fun m => hpt18m_rev h m < k * 2 ^ (h - j))).card <
            ((Finset.range M).filter (fun m => hpt18m_rev h m < (k + 1) * 2 ^ (h - j))).card := by
          have hle := Finset.card_le_card hsub
          by_contra hnot
          have heq : ((Finset.range M).filter (fun m => hpt18m_rev h m < k * 2 ^ (h - j))).card =
              ((Finset.range M).filter (fun m => hpt18m_rev h m < (k + 1) * 2 ^ (h - j))).card := by omega
          exact hne (by simp [f, heq])
        have hdiff_ne :
            (((Finset.range M).filter (fun m => hpt18m_rev h m < (k + 1) * 2 ^ (h - j))) \
             ((Finset.range M).filter (fun m => hpt18m_rev h m < k * 2 ^ (h - j)))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub2 := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub2
          omega
        obtain ⟨m, hm⟩ := hdiff_ne
        have hm1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1
        have hm2 := (Finset.mem_sdiff.mp hm).2
        have hmM : m < M := Finset.mem_range.mp hm1.1
        have hlt2 : hpt18m_rev h m < (k + 1) * 2 ^ (h - j) := hm1.2
        have hge1 : k * 2 ^ (h - j) ≤ hpt18m_rev h m := by
          by_contra hlt1
          exact hm2 (Finset.mem_filter.mpr ⟨hm1.1, by omega⟩)
        have hpos : 0 < 2 ^ (h - j) := pow_pos (by omega) _
        have hdiv : hpt18m_rev h m / 2 ^ (h - j) = k := by
          have h1 : k ≤ hpt18m_rev h m / 2 ^ (h - j) := (Nat.le_div_iff_mul_le hpos).mpr hge1
          have h2 : hpt18m_rev h m / 2 ^ (h - j) < k + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hlt2
          omega
        rw [hpt18m_rev_div h j m hjle] at hdiv
        refine ⟨m % 2 ^ j, ?_, hdiv⟩
        have hmod_lt : m % 2 ^ j < 2 ^ j := Nat.mod_lt m (pow_pos (by omega) _)
        have hmod_le : m % 2 ^ j ≤ m := Nat.mod_le m _
        omega
      · rintro ⟨m, hm, rfl⟩
        have hm2j : m < 2 ^ j := lt_of_lt_of_le hm (min_le_left _ _)
        have hmD : m < D := lt_of_lt_of_le hm (min_le_right _ _)
        have hmM : m < M := by omega
        refine ⟨hpt18m_rev_lt j m, ?_⟩
        have hdiv : hpt18m_rev h m / 2 ^ (h - j) = hpt18m_rev j m := by
          rw [hpt18m_rev_div h j m hjle, Nat.mod_eq_of_lt hm2j]
        have hpos : 0 < 2 ^ (h - j) := pow_pos (by omega) _
        have hge1 : hpt18m_rev j m * 2 ^ (h - j) ≤ hpt18m_rev h m :=
          (Nat.le_div_iff_mul_le hpos).mp (le_of_eq hdiv.symm)
        have hlt2 : hpt18m_rev h m < (hpt18m_rev j m + 1) * 2 ^ (h - j) :=
          (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
        have hsub : (Finset.range M).filter (fun x => hpt18m_rev h x < hpt18m_rev j m * 2 ^ (h - j)) ⊆
            (Finset.range M).filter (fun x => hpt18m_rev h x < (hpt18m_rev j m + 1) * 2 ^ (h - j)) := by
          intro x hx
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2
              (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
        have hssub : (Finset.range M).filter (fun x => hpt18m_rev h x < hpt18m_rev j m * 2 ^ (h - j)) ⊂
            (Finset.range M).filter (fun x => hpt18m_rev h x < (hpt18m_rev j m + 1) * 2 ^ (h - j)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          have hin : m ∈ (Finset.range M).filter (fun x => hpt18m_rev h x < (hpt18m_rev j m + 1) * 2 ^ (h - j)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmM, hlt2⟩
          rw [← heq] at hin
          have := (Finset.mem_filter.mp hin).2
          omega
        have hclt := Finset.card_lt_card hssub
        have hcleD : ((Finset.range M).filter (fun x => hpt18m_rev h x < (hpt18m_rev j m + 1) * 2 ^ (h - j))).card ≤ D := by
          calc ((Finset.range M).filter _).card ≤ (Finset.range M).card := Finset.card_filter_le _ _
            _ = M := Finset.card_range M
            _ ≤ D := min_le_left _ _
        simp only [f]
        omega
    change (A f j).card = min (2 ^ j) D
    rw [hA_eq, Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb heq
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      exact hpt18m_rev_inj j a (lt_of_lt_of_le ha' (min_le_left _ _))
        b (lt_of_lt_of_le hb' (min_le_left _ _)) heq
