import Mathlib

namespace Hpz84mRadiiAux

def gg (b H u : ℕ) : ℕ := 1 + min H u + min H (b - 1 - u)

def Zf (i : ℕ) : ℤ := if i % 2 = 0 then -((i / 2 : ℕ) : ℤ) else (((i + 1) / 2 : ℕ) : ℤ)

def NN (Y : ℕ → ℤ) (H a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, if |Y i - Y j| ≤ (H : ℤ) then 1 else 0

def inv (q : ℤ) : ℕ := if q ≤ 0 then (-2 * q).toNat else (2 * q - 1).toNat

theorem swapSum (R T : Finset ℕ) (g : ℕ → ℕ) (hc : R.card = T.card)
    (h : ∀ u ∈ R, u ∉ T → ∀ v ∈ T, g u ≤ g v) : ∑ u ∈ R, g u ≤ ∑ u ∈ T, g u := by
  have h1 : ∑ u ∈ R \ T, g u ≤ ∑ u ∈ T \ R, g u := by
    rcases (T \ R).eq_empty_or_nonempty with he | hne
    · have h0 : (R \ T).card = 0 := by
        rw [Finset.card_sdiff_comm hc, he, Finset.card_empty]
      rw [Finset.card_eq_zero.mp h0, he]
    · obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image (T \ R) g hne
      calc ∑ u ∈ R \ T, g u ≤ (R \ T).card • g v0 :=
            Finset.sum_le_card_nsmul _ _ _ (fun u hu =>
              h u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2 v0
                (Finset.mem_sdiff.mp hv0).1)
        _ = (T \ R).card • g v0 := by rw [Finset.card_sdiff_comm hc]
        _ ≤ ∑ u ∈ T \ R, g u := Finset.card_nsmul_le_sum _ _ _ (fun v hv => hmin v hv)
  have e1 : ∑ u ∈ R \ T, g u + ∑ u ∈ R ∩ T, g u = ∑ u ∈ R, g u := by
    have h3 := Finset.sum_sdiff (f := g) (Finset.inter_subset_left : R ∩ T ⊆ R)
    rwa [show R \ (R ∩ T) = R \ T by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto] at h3
  have e2 : ∑ u ∈ T \ R, g u + ∑ u ∈ R ∩ T, g u = ∑ u ∈ T, g u := by
    have h3 := Finset.sum_sdiff (f := g) (Finset.inter_subset_right : R ∩ T ⊆ T)
    rwa [show T \ (R ∩ T) = T \ R by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto] at h3
  linarith

theorem coreA (X : ℕ → ℤ) (a b H : ℕ) (hab : a ≤ b)
    (hX : ∀ i < b, ∀ j < b, X i = X j → i = j) :
    NN X H a b ≤ ∑ u ∈ Finset.Ico ((b - 1) / 2 - (a - 1) / 2)
      ((b - 1) / 2 - (a - 1) / 2 + a), gg b H u := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ i,
      r i = ((Finset.range b).filter (fun j => X j < X i)).card := ⟨_, fun _ => rfl⟩
  have key : ∀ i < b, (∑ j ∈ Finset.range b, if |X i - X j| ≤ (H : ℤ) then 1 else 0)
      ≤ gg b H (r i) ∧ r i < b := by
    intro i hi
    have hcf := Finset.card_filter (fun j => |X i - X j| ≤ (H : ℤ)) (Finset.range b)
    have hneg : ((Finset.range b).filter (fun j => X j < X i)).card
        + ((Finset.range b).filter (fun j => ¬ X j < X i)).card = b := by
      have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range b)
        (fun j => X j < X i)
      rw [Finset.card_range] at h3
      exact h3
    have himem : i ∈ (Finset.range b).filter (fun j => ¬ X j < X i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, lt_irrefl _⟩
    have hU : ((Finset.range b).filter (fun j => X i < X j ∧ X j ≤ X i + H)).card
        ≤ ((Finset.range b).filter (fun j => ¬ X j < X i)).card - 1 := by
      rw [← Finset.card_erase_of_mem himem]
      apply Finset.card_le_card
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, hj'.1, by omega⟩
      intro hji
      rw [hji] at hj'
      exact lt_irrefl _ hj'.2.1
    have hU2 : ((Finset.range b).filter (fun j => X i < X j ∧ X j ≤ X i + H)).card ≤ H := by
      have h3 := Finset.card_le_card_of_injOn
        (s := (Finset.range b).filter (fun j => X i < X j ∧ X j ≤ X i + H))
        (t := Finset.Ioc (X i) (X i + H)) X
        (fun j hj => by
          have hj' := Finset.mem_filter.mp hj
          exact Finset.mem_Ioc.mpr ⟨hj'.2.1, hj'.2.2⟩)
        (fun j hj j' hj' h => hX j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) j'
          (Finset.mem_range.mp (Finset.mem_filter.mp hj').1) h)
      rw [Int.card_Ioc] at h3
      omega
    have hL1 : ((Finset.range b).filter (fun j => X i - H ≤ X j ∧ X j < X i)).card
        ≤ ((Finset.range b).filter (fun j => X j < X i)).card := by
      apply Finset.card_le_card
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj'.1, hj'.2.2⟩
    have hL2 : ((Finset.range b).filter (fun j => X i - H ≤ X j ∧ X j < X i)).card ≤ H := by
      have h3 := Finset.card_le_card_of_injOn
        (s := (Finset.range b).filter (fun j => X i - H ≤ X j ∧ X j < X i))
        (t := Finset.Ico (X i - H) (X i)) X
        (fun j hj => by
          have hj' := Finset.mem_filter.mp hj
          exact Finset.mem_Ico.mpr ⟨hj'.2.1, hj'.2.2⟩)
        (fun j hj j' hj' h => hX j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) j'
          (Finset.mem_range.mp (Finset.mem_filter.mp hj').1) h)
      rw [Int.card_Ico] at h3
      omega
    have hsub : (Finset.range b).filter (fun j => |X i - X j| ≤ (H : ℤ))
        ⊆ insert i ((Finset.range b).filter (fun j => X i - H ≤ X j ∧ X j < X i)
          ∪ (Finset.range b).filter (fun j => X i < X j ∧ X j ≤ X i + H)) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have habs := abs_le.mp hj'.2
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlt : X j < X i
      · right; left; exact ⟨hj'.1, by omega, hlt⟩
      · by_cases hgt : X i < X j
        · right; right; exact ⟨hj'.1, hgt, by omega⟩
        · left; exact hX j (Finset.mem_range.mp hj'.1) i hi (by omega)
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
    have hpos := Finset.card_pos.mpr ⟨i, himem⟩
    refine ⟨?_, ?_⟩
    · rw [← hcf, hr i]
      unfold gg
      omega
    · rw [hr i]
      omega
  have hmono : ∀ i < b, ∀ i', X i < X i' → r i < r i' := by
    intro i hi i' hlt
    rw [hr i, hr i']
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj'.1, lt_trans hj'.2 hlt⟩)]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  have hinj : Set.InjOn r (Finset.range a : Set ℕ) := by
    intro i hi i' hi' h
    have hi1 : i < b := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hi)) hab
    have hi2 : i' < b := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hi')) hab
    by_contra hne
    rcases lt_trichotomy (X i) (X i') with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hmono i hi1 i' h1))
    · exact hne (hX i hi1 i' hi2 h1)
    · exact absurd h.symm (ne_of_lt (hmono i' hi2 i h1))
  unfold NN
  calc (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, if |X i - X j| ≤ (H : ℤ) then 1 else 0)
      ≤ ∑ i ∈ Finset.range a, gg b H (r i) := Finset.sum_le_sum fun i hi =>
        (key i (lt_of_lt_of_le (Finset.mem_range.mp hi) hab)).1
    _ = ∑ u ∈ (Finset.range a).image r, gg b H u :=
        (Finset.sum_image (fun i hi i' hi' h => hinj hi hi' h)).symm
    _ ≤ ∑ u ∈ Finset.Ico ((b - 1) / 2 - (a - 1) / 2) ((b - 1) / 2 - (a - 1) / 2 + a),
          gg b H u := swapSum _ _ _
        (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ico]; omega)
        (by
          intro u hu hnu v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          have hi' := Finset.mem_range.mp hi
          have hlt := (key i (lt_of_lt_of_le hi' hab)).2
          rw [Finset.mem_Ico] at hnu hv
          unfold gg
          omega)

theorem Zf_inj (i j : ℕ) (h : Zf i = Zf j) : i = j := by
  unfold Zf at h
  split_ifs at h <;> omega

theorem Zf_inv (q : ℤ) : Zf (inv q) = q := by
  unfold Zf inv
  split_ifs <;> omega

theorem coreB (a b H : ℕ) (hab : a ≤ b) :
    ∑ u ∈ Finset.Ico ((b - 1) / 2 - (a - 1) / 2) ((b - 1) / 2 - (a - 1) / 2 + a), gg b H u
      ≤ NN Zf H a b := by
  obtain ⟨uf, huf⟩ : ∃ uf : ℕ → ℕ, ∀ i, uf i = (Zf i + ((b - 1) / 2 : ℕ)).toNat :=
    ⟨_, fun _ => rfl⟩
  have hZb : ∀ i < a, -(((a - 1) / 2 : ℕ) : ℤ) ≤ Zf i ∧ Zf i ≤ ((a / 2 : ℕ) : ℤ) := by
    intro i hi
    unfold Zf
    split_ifs <;> omega
  have hinj : Set.InjOn uf (Finset.range a : Set ℕ) := by
    intro i hi i' hi' h
    have h1 := hZb i (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    have h2 := hZb i' (Finset.mem_range.mp (Finset.mem_coe.mp hi'))
    rw [huf, huf] at h
    exact Zf_inj i i' (by omega)
  have himg : (Finset.range a).image uf
      = Finset.Ico ((b - 1) / 2 - (a - 1) / 2) ((b - 1) / 2 - (a - 1) / 2 + a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hi' := Finset.mem_range.mp hi
      have h1 := hZb i hi'
      rw [Finset.mem_Ico, huf]
      omega
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ico]
      omega
  rw [← himg, Finset.sum_image (fun i hi i' hi' h => hinj hi hi' h)]
  unfold NN
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h1 := hZb i hi'
  have hcf := Finset.card_filter (fun j => |Zf i - Zf j| ≤ (H : ℤ)) (Finset.range b)
  rw [← hcf]
  have hle := Finset.card_le_card_of_injOn
    (s := Finset.Icc (max (Zf i - H) (-(((b - 1) / 2 : ℕ) : ℤ)))
      (min (Zf i + H) ((b / 2 : ℕ) : ℤ)))
    (t := (Finset.range b).filter (fun j => |Zf i - Zf j| ≤ (H : ℤ))) inv
    (fun q hq => by
      have hq' := Finset.mem_Icc.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · unfold inv
        split_ifs <;> omega
      · rw [Zf_inv, abs_le]
        omega)
    (fun q _ q' _ h => by
      calc q = Zf (inv q) := (Zf_inv q).symm
        _ = Zf (inv q') := by rw [h]
        _ = q' := Zf_inv q')
  rw [Int.card_Icc] at hle
  rw [huf]
  unfold gg
  omega

theorem NN_symm (Y : ℕ → ℤ) (H a b : ℕ) : NN Y H a b = NN Y H b a := by
  unfold NN
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [abs_sub_comm]

theorem core (X : ℕ → ℤ) (n a b H : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (hX : ∀ i < n, ∀ j < n, X i = X j → i = j) : NN X H a b ≤ NN Zf H a b := by
  rcases le_total a b with hab | hab
  · exact (coreA X a b H hab (fun i hi j hj h => hX i (by omega) j (by omega) h)).trans
      (coreB a b H hab)
  · rw [NN_symm X, NN_symm Zf]
    exact (coreA X b a H hab (fun i hi j hj h => hX i (by omega) j (by omega) h)).trans
      (coreB b a H hab)

theorem tele (f : ℕ → ℝ) (m N : ℕ) (h : m ≤ N) :
    ∑ k ∈ Finset.range N, (if m ≤ k then f k - f (k + 1) else 0) = f m - f N := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun k hk =>
      if_neg (by have h3 := Finset.mem_range.mp hk; omega)
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, if_pos hN]
    ring

theorem layer (n : ℕ) (W cc : ℕ → ℝ) (Y : ℕ → ℤ) (H : ℕ)
    (hW : ∀ i < n, W i = ∑ k ∈ Finset.range n, if i ≤ k then cc k else 0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (if |Y i - Y j| ≤ (H : ℤ) then W i * W j else 0)
      = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        cc k * cc l * (NN Y H (k + 1) (l + 1) : ℝ) := by
  have h1 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      (if |Y i - Y j| ≤ (H : ℤ) then W i * W j else 0)
        = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
            (if |Y i - Y j| ≤ (H : ℤ) ∧ i ≤ k ∧ j ≤ l then cc k * cc l else 0) := by
    intro i hi j hj
    by_cases h : |Y i - Y j| ≤ (H : ℤ)
    · rw [if_pos h, hW i (Finset.mem_range.mp hi), hW j (Finset.mem_range.mp hj),
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h2 : i ≤ k <;> by_cases h3 : j ≤ l <;> simp [h, h2, h3]
    · rw [if_neg h]
      symm
      exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
        if_neg (fun hh => h hh.1)
  have h2 : ∀ k ∈ Finset.range n, ∀ l ∈ Finset.range n,
      cc k * cc l * (NN Y H (k + 1) (l + 1) : ℝ)
        = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (if |Y i - Y j| ≤ (H : ℤ) ∧ i ≤ k ∧ j ≤ l then cc k * cc l else 0) := by
    intro k hk l hl
    have hk' := Finset.mem_range.mp hk
    have hl' := Finset.mem_range.mp hl
    have e1 : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          (if |Y i - Y j| ≤ (H : ℤ) ∧ i ≤ k ∧ j ≤ l then cc k * cc l else 0)
        = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (if |Y i - Y j| ≤ (H : ℤ) ∧ i ≤ k ∧ j ≤ l then cc k * cc l else 0) := by
      have s1 := Finset.sum_subset
        (f := fun i => ∑ j ∈ Finset.range n,
          (if |Y i - Y j| ≤ (H : ℤ) ∧ i ≤ k ∧ j ≤ l then cc k * cc l else 0))
        (Finset.range_mono (show k + 1 ≤ n by omega))
        (fun i _ hi => Finset.sum_eq_zero fun j _ => if_neg (fun hh =>
          hi (Finset.mem_range.mpr (by have h3 := hh.2.1; omega))))
      refine Eq.trans ?_ s1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_subset (Finset.range_mono (show l + 1 ≤ n by omega))
        (fun j _ hj => if_neg (fun hh =>
          hj (Finset.mem_range.mpr (by have h3 := hh.2.2; omega))))
    rw [← e1]
    unfold NN
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    by_cases h : |Y i - Y j| ≤ (H : ℤ)
    · have h3 : i ≤ k := by omega
      have h4 : j ≤ l := by omega
      simp [h, h3, h4]
    · simp [h]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    h1 i hi j hj) ?_
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun l hl => (h2 k hk l hl).symm

end Hpz84mRadiiAux

theorem Conjectures.Goldbach.Hpz84mRadii : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → ℤ),
      Antitone w → (∀ i, 0 ≤ w i) → Function.Injective x →
      let z := fun i : Fin n => if i.val % 2 = 0 then -((i.val / 2 : ℕ) : ℤ)
        else (((i.val+1) / 2 : ℕ) : ℤ)
      ∀ H : ℕ,
        let C := fun y : Fin n → ℤ => ∑ i, ∑ j,
          if |y i - y j| ≤ (H : ℤ) then w i * w j else 0
        C x ≤ C z) := by
  classical
  intro n w x hw hw0 hx z H C
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℝ, ∀ m, W m = if h : m < n then w ⟨m, h⟩ else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ → ℤ, ∀ m, X m = if h : m < n then x ⟨m, h⟩ else 0 :=
    ⟨_, fun _ => rfl⟩
  have hWi : ∀ i : Fin n, W i.val = w i := fun i => by rw [hWdef, dif_pos i.isLt]
  have hXi : ∀ i : Fin n, X i.val = x i := fun i => by rw [hXdef, dif_pos i.isLt]
  have hZi : ∀ i : Fin n, Hpz84mRadiiAux.Zf i.val = z i := fun i => rfl
  have hWn : W n = 0 := by rw [hWdef, dif_neg (lt_irrefl n)]
  have hW0 : ∀ m, 0 ≤ W m := by
    intro m
    rw [hWdef]
    split_ifs with h
    · exact hw0 _
    · exact le_refl _
  obtain ⟨cc, hccdef⟩ : ∃ cc : ℕ → ℝ, ∀ k, cc k = W k - W (k + 1) := ⟨_, fun _ => rfl⟩
  have hcc : ∀ m, 0 ≤ cc m := by
    intro m
    rw [hccdef]
    by_cases h : m + 1 < n
    · rw [hWdef m, hWdef (m + 1), dif_pos h, dif_pos (by omega : m < n)]
      exact sub_nonneg.mpr (hw (Fin.mk_le_mk.mpr (Nat.le_succ m)))
    · have h3 : W (m + 1) = 0 := by rw [hWdef, dif_neg h]
      rw [h3, sub_zero]
      exact hW0 m
  have hWsum : ∀ i < n, W i = ∑ k ∈ Finset.range n, if i ≤ k then cc k else 0 := by
    intro i hi
    have h3 := Hpz84mRadiiAux.tele W i n (le_of_lt hi)
    rw [hWn, sub_zero] at h3
    refine Eq.trans h3.symm ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hccdef]
  have hXinj : ∀ i < n, ∀ j < n, X i = X j → i = j := by
    intro i hi j hj h
    rw [hXdef, hXdef, dif_pos hi, dif_pos hj] at h
    exact congrArg Fin.val (hx h)
  have hC : ∀ (y : Fin n → ℤ) (Y : ℕ → ℤ), (∀ i : Fin n, Y i.val = y i) →
      (∑ i, ∑ j, if |y i - y j| ≤ (H : ℤ) then w i * w j else 0)
        = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          cc k * cc l * (Hpz84mRadiiAux.NN Y H (k + 1) (l + 1) : ℝ) := by
    intro y Y hY
    rw [← Hpz84mRadiiAux.layer n W cc Y H hWsum]
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      if |Y i - Y j| ≤ (H : ℤ) then W i * W j else 0) n)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun j =>
      if |Y i.val - Y j| ≤ (H : ℤ) then W i.val * W j else 0) n)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hY, hY, hWi, hWi]
  show (∑ i, ∑ j, if |x i - x j| ≤ (H : ℤ) then w i * w j else 0)
    ≤ (∑ i, ∑ j, if |z i - z j| ≤ (H : ℤ) then w i * w j else 0)
  rw [hC x X hXi, hC z Hpz84mRadiiAux.Zf hZi]
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
  have hk' := Finset.mem_range.mp hk
  have hl' := Finset.mem_range.mp hl
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Hpz84mRadiiAux.core X n (k + 1) (l + 1) H (by omega) (by omega) hXinj))
    (mul_nonneg (hcc k) (hcc l))
