import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

private def zLee (k : ℕ) (x : ZMod (3 * k + 2)) : ℕ :=
  min x.val (-x).val

private def zProf (k : ℕ) (x : ZMod (3 * k + 2)) : ℕ :=
  if zLee k x ≤ k then 2 * k + 1 - zLee k x else 0

private def zHexR (k : ℕ) (x : ZMod (3 * k + 2) × ZMod (3 * k + 2)) : ℕ :=
  max (max (zLee k x.1) (zLee k x.2)) (zLee k (x.1 + x.2))

private def zBall (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2)) :=
  (Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x => zHexR k (x - z) ≤ k

private def zSymD {α : Type*} [DecidableEq α] (A B : Finset α) : ℕ :=
  (A.filter fun i => i ∉ B).card + (B.filter fun i => i ∉ A).card

private lemma my_sum_comm_nat {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_insert (f := fun x => f x b) ha).symm

private lemma nat_dist_eq_sum_Icc (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Nat.dist a b = ∑ t ∈ Finset.Icc 1 M, if (t ≤ a ↔ t ≤ b) then 0 else 1 := by
  have h1 : (∑ t ∈ Finset.Icc 1 M, if (t ≤ a ↔ t ≤ b) then 0 else 1) =
      ((Finset.Icc 1 M).filter (fun t => ¬ (t ≤ a ↔ t ≤ b))).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro t _
    by_cases h : (t ≤ a ↔ t ≤ b)
    · simp only [eq_true h, not_true_eq_false, ↓reduceIte]
    · simp only [eq_false h, not_false_eq_true, ↓reduceIte]
  rw [h1]
  rcases le_total a b with hab | hba
  · have hdist : Nat.dist a b = b - a := by unfold Nat.dist; omega
    have hfil : (Finset.Icc 1 M).filter (fun t => ¬ (t ≤ a ↔ t ≤ b)) = Finset.Ioc a b := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hdist, hfil, Nat.card_Ioc]
  · have hdist : Nat.dist a b = a - b := by unfold Nat.dist; omega
    have hfil : (Finset.Icc 1 M).filter (fun t => ¬ (t ≤ a ↔ t ≤ b)) = Finset.Ioc b a := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hdist, hfil, Nat.card_Ioc]

private lemma zmod_neg_val {N : ℕ} [NeZero N] (x : ZMod N) :
    (-x).val = if x.val = 0 then 0 else N - x.val := by
  have hN : 0 < N := NeZero.pos N
  have hxlt : x.val < N := x.val_lt
  have hnxlt : (-x).val < N := (-x).val_lt
  have hadd : (x.val + (-x).val) % N = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  split_ifs with h0
  · rw [h0, zero_add, Nat.mod_eq_of_lt hnxlt] at hadd; exact hadd
  · have hdvd : N ∣ (x.val + (-x).val) := Nat.dvd_of_mod_eq_zero hadd
    rcases hdvd with ⟨q, hq⟩
    rcases q with _ | _ | q
    · omega
    · omega
    · simp only [Nat.mul_succ] at hq; omega

private lemma zmod_sub_val {N : ℕ} [NeZero N] (x y : ZMod N) :
    (x - y).val = if y.val ≤ x.val then x.val - y.val else x.val + N - y.val := by
  have hN : 0 < N := NeZero.pos N
  have hxlt : x.val < N := x.val_lt
  have hylt : y.val < N := y.val_lt
  rw [sub_eq_add_neg, ZMod.val_add, zmod_neg_val]
  by_cases hy0 : y.val = 0
  · simp only [hy0, ↓reduceIte, Nat.zero_le, add_zero, Nat.sub_zero]
    exact Nat.mod_eq_of_lt hxlt
  · simp only [hy0, ↓reduceIte]
    by_cases hle : y.val ≤ x.val
    · simp only [hle, ↓reduceIte]
      have hrew : x.val + (N - y.val) = (x.val - y.val) + N := by omega
      rw [hrew, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [hle, ↓reduceIte]
      have hrew : x.val + (N - y.val) = x.val + N - y.val := by omega
      rw [hrew]
      exact Nat.mod_eq_of_lt (by omega)

private lemma zmod_interval_shift_diff {N : ℕ} [NeZero N] (L : ℕ) (hLN : L ≤ N) (h : ZMod N) :
    let S := (Finset.univ : Finset (ZMod N)).filter (fun x => x.val < L)
    (S.filter (fun x => x - h ∉ S)).card =
      min (min h.val (-h).val) (min L (N - L)) := by
  intro S
  have hN : 0 < N := NeZero.pos N
  have hcard_eq : ∀ g : ZMod N,
      (S.filter (fun x => x - g ∉ S)).card = (S.filter (fun x => x - (-g) ∉ S)).card := by
    intro g
    let T := S.image (fun x => x + g)
    have hTcard : T.card = S.card :=
      Finset.card_image_of_injective S fun a b hab => add_right_cancel hab
    have h1 : (S.filter (fun x => x - g ∉ S)).card = (S.filter (fun x => x ∉ T)).card := by
      congr 1; ext x
      simp only [T, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hxS, hnot⟩
        refine ⟨hxS, ?_⟩
        rintro ⟨y, hyS, hyx⟩
        have : x - g = y := by rw [← hyx]; ring
        exact hnot (this ▸ hyS)
      · rintro ⟨hxS, hnot⟩
        refine ⟨hxS, fun hmem => hnot ⟨x - g, hmem, by ring⟩⟩
    have h2 : (S.filter (fun x => x ∉ T)).card = (T.filter (fun x => x ∉ S)).card := by
      have ha : (S.filter (fun x => x ∈ T)).card + (S.filter (fun x => x ∉ T)).card = S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hb : (T.filter (fun x => x ∈ S)).card + (T.filter (fun x => x ∉ S)).card = T.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hinter : S.filter (fun x => x ∈ T) = T.filter (fun x => x ∈ S) := by
        ext x; simp only [Finset.mem_filter]; exact and_comm
      rw [hinter] at ha
      omega
    have h3 : (T.filter (fun x => x ∉ S)).card = (S.filter (fun x => x - (-g) ∉ S)).card := by
      refine Finset.card_bij (fun x _ => x - g) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxT, hxnotS⟩
        rcases Finset.mem_image.mp hxT with ⟨y, hyS, rfl⟩
        rw [Finset.mem_filter]
        have hsub : y + g - g = y := by ring
        have hsub2 : y - -g = y + g := by ring
        rw [hsub, hsub2]
        exact ⟨hyS, hxnotS⟩
      · intro a _ b _ hab
        rw [sub_eq_add_neg, sub_eq_add_neg] at hab
        exact add_right_cancel hab
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hynot⟩
        refine ⟨y + g, ?_, by ring⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨y, hyS, rfl⟩, ?_⟩
        have : y - -g = y + g := by ring
        rwa [this] at hynot
    omega
  have hmain_small : ∀ g : ZMod N, 2 * g.val ≤ N →
      (S.filter (fun x => x - g ∉ S)).card = min g.val (min L (N - L)) := by
    intro g hg2
    let d := g.val
    have hfilt : (S.filter (fun x => x - g ∉ S)).card = (Finset.Ico (L + d - N) (min L d)).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot⟩
        have hxL : x.val < L := (Finset.mem_filter.mp hxS).2
        have hnotL : ¬ (x - g).val < L := fun hlt => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        rw [zmod_sub_val] at hnotL
        rw [Finset.mem_Ico]
        by_cases hle : d ≤ x.val
        · simp only [d, hle, ↓reduceIte] at hnotL; omega
        · simp only [d, hle, ↓reduceIte] at hnotL; omega
      · intro a _ b _ hab; exact ZMod.val_injective N hab
      · intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
        have haN : a < N := by omega
        let x : ZMod N := (a : ZMod N)
        have hxval : x.val = a := ZMod.val_natCast_of_lt haN
        refine ⟨x, ?_, hxval⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
        intro hxmem
        have hlt : (x - g).val < L := (Finset.mem_filter.mp hxmem).2
        rw [zmod_sub_val, hxval] at hlt
        have hnotle : ¬ d ≤ a := by omega
        simp only [d, hnotle, ↓reduceIte] at hlt
        omega
    rw [hfilt, Nat.card_Ico]
    omega
  have hneg_val : (-h).val = if h.val = 0 then 0 else N - h.val := zmod_neg_val h
  have hhlt : h.val < N := h.val_lt
  rcases le_or_gt (2 * h.val) N with hle | hgt
  · have hmin : min h.val (-h).val = h.val := by rw [hneg_val]; split_ifs <;> omega
    rw [hmin]; exact hmain_small h hle
  · have hneg2 : 2 * (-h).val ≤ N := by rw [hneg_val]; split_ifs <;> omega
    have hmin : min h.val (-h).val = (-h).val := by rw [hneg_val]; split_ifs <;> omega
    rw [hcard_eq h, hmin]; exact hmain_small (-h) hneg2

private lemma zmod_ball_iff_shift {N : ℕ} [NeZero N] (j : ℕ) (hj : 2 * j + 1 ≤ N) (x : ZMod N) :
    min x.val (-x).val ≤ j ↔ (x + (j : ZMod N)).val < 2 * j + 1 := by
  have hxlt : x.val < N := x.val_lt
  have hjlt : j < N := by omega
  have hjval : (j : ZMod N).val = j := ZMod.val_natCast_of_lt hjlt
  have hadd : (x + (j : ZMod N)).val = if x.val + j < N then x.val + j else x.val + j - N := by
    rw [ZMod.val_add, hjval]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc
        (x.val + j) % N = ((x.val + j - N) + N) % N := by congr 1; omega
        _ = (x.val + j - N) % N := Nat.add_mod_right _ _
        _ = x.val + j - N := Nat.mod_eq_of_lt (by omega)
  rw [zmod_neg_val, hadd]
  split_ifs <;> omega

private lemma zmod_ball_symm_diff {N : ℕ} [NeZero N] (j : ℕ) (hj : 2 * j + 1 ≤ N) (h : ZMod N) :
    let r := fun x : ZMod N => min x.val (-x).val
    (∑ x : ZMod N, if (r x ≤ j ↔ r (x - h) ≤ j) then 0 else 1) =
      2 * min (r h) (min (2 * j + 1) (N - (2 * j + 1))) := by
  intro r
  let B := (Finset.univ : Finset (ZMod N)).filter (fun x => r x ≤ j)
  let S := (Finset.univ : Finset (ZMod N)).filter (fun x => x.val < 2 * j + 1)
  have hB_eq : ∀ x : ZMod N, x ∈ B ↔ x + (j : ZMod N) ∈ S := by
    intro x
    simp only [B, S, r, Finset.mem_filter, Finset.mem_univ, true_and]
    exact zmod_ball_iff_shift j hj x
  have hsum_eq : (∑ x : ZMod N, if (r x ≤ j ↔ r (x - h) ≤ j) then 0 else 1) =
      (B.filter (fun x => x - h ∉ B)).card + (B.filter (fun x => x - (-h) ∉ B)).card := by
    have h1 : (∑ x : ZMod N, if (r x ≤ j ↔ r (x - h) ≤ j) then 0 else 1) =
        ((Finset.univ : Finset (ZMod N)).filter (fun x => (x ∈ B ∧ x - h ∉ B) ∨ (x ∉ B ∧ x - h ∈ B))).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro x _
      have hm1 : x ∈ B ↔ r x ≤ j := by simp [B]
      have hm2 : x - h ∈ B ↔ r (x - h) ≤ j := by simp [B]
      by_cases h1x : r x ≤ j <;> by_cases h2x : r (x - h) ≤ j <;> simp [hm1, hm2, h1x, h2x]
    rw [h1]
    have hunion :
        (Finset.univ : Finset (ZMod N)).filter (fun x => (x ∈ B ∧ x - h ∉ B) ∨ (x ∉ B ∧ x - h ∈ B)) =
        (B.filter (fun x => x - h ∉ B)) ∪
          ((Finset.univ : Finset (ZMod N)).filter (fun x => x ∉ B ∧ x - h ∈ B)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    have hdisj : Disjoint (B.filter (fun x => x - h ∉ B))
        ((Finset.univ : Finset (ZMod N)).filter (fun x => x ∉ B ∧ x - h ∈ B)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).1
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    refine Finset.card_bij (fun x _ => x - h) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxnot, hxh⟩
      rw [Finset.mem_filter]
      have hsub : x - h - -h = x := by ring
      rw [hsub]; exact ⟨hxh, hxnot⟩
    · intro a _ b _ hab
      rw [sub_eq_add_neg, sub_eq_add_neg] at hab; exact add_right_cancel hab
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hynot⟩
      refine ⟨y + h, ?_, by ring⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, by ring_nf; exact hyB⟩
      have : y - -h = y + h := by ring
      rwa [this] at hynot
  have hshift_card : ∀ g : ZMod N,
      (B.filter (fun x => x - g ∉ B)).card = (S.filter (fun x => x - g ∉ S)).card := by
    intro g
    refine Finset.card_bij (fun x _ => x + (j : ZMod N)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxnot⟩
      rw [Finset.mem_filter]
      refine ⟨(hB_eq x).mp hxB, ?_⟩
      have hrew : x + (j : ZMod N) - g = (x - g) + (j : ZMod N) := by ring
      rw [hrew]; exact fun hm => hxnot ((hB_eq (x - g)).mpr hm)
    · intro a _ b _ hab; exact add_right_cancel hab
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hynot⟩
      refine ⟨y - (j : ZMod N), ?_, by ring⟩
      rw [Finset.mem_filter]
      refine ⟨(hB_eq _).mpr (by ring_nf; exact hyS), ?_⟩
      intro hm
      have hm' := (hB_eq _).mp hm
      have hrew : y - (j : ZMod N) - g + (j : ZMod N) = y - g := by ring
      rw [hrew] at hm'; exact hynot hm'
  rw [hsum_eq, hshift_card h, hshift_card (-h),
    zmod_interval_shift_diff (2 * j + 1) hj h,
    zmod_interval_shift_diff (2 * j + 1) hj (-h)]
  have hrneg : min (-h).val (- -h).val = r h := by
    dsimp only [r]; rw [neg_neg, min_comm]
  rw [hrneg]
  ring

private lemma profile_formula (k : ℕ) (hk : 0 < k) (h : ZMod (3 * k + 2)) :
    (∑ x : ZMod (3 * k + 2), Nat.dist (zProf k x) (zProf k (x - h))) =
      2 * ((k + 1) * min (zLee k h) (k + 1) +
        ∑ j ∈ Finset.range k, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1)))) := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hf_le : ∀ x : ZMod (3 * k + 2), zProf k x ≤ 2 * k + 1 := by
    intro x; dsimp only [zProf]; split_ifs <;> omega
  have hstep1 : (∑ x : ZMod (3 * k + 2), Nat.dist (zProf k x) (zProf k (x - h))) =
      ∑ t ∈ Finset.Icc 1 (2 * k + 1),
        ∑ x : ZMod (3 * k + 2), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1 := by
    have hpt : ∀ x : ZMod (3 * k + 2),
        Nat.dist (zProf k x) (zProf k (x - h)) =
          ∑ t ∈ Finset.Icc 1 (2 * k + 1), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1 :=
      fun x => nat_dist_eq_sum_Icc (2 * k + 1) (zProf k x) (zProf k (x - h)) (hf_le x) (hf_le (x - h))
    rw [Finset.sum_congr rfl fun x _ => hpt x, my_sum_comm_nat]
  rw [hstep1]
  have hsplit : Finset.Icc 1 (2 * k + 1) = Finset.Icc 1 (k + 1) ∪ Finset.Icc (k + 2) (2 * k + 1) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k + 1)) (Finset.Icc (k + 2) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1 ht2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : (∑ t ∈ Finset.Icc 1 (k + 1),
        ∑ x : ZMod (3 * k + 2), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1) =
      (k + 1) * (2 * min (zLee k h) (k + 1)) := by
    have hterm : ∀ t ∈ Finset.Icc 1 (k + 1),
        (∑ x : ZMod (3 * k + 2), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1) =
          2 * min (zLee k h) (k + 1) := by
      intro t ht
      have ht' := Finset.mem_Icc.mp ht
      have hiff : ∀ x : ZMod (3 * k + 2), t ≤ zProf k x ↔ zLee k x ≤ k := by
        intro x; dsimp only [zProf]; split_ifs <;> omega
      have hcongr : (∑ x : ZMod (3 * k + 2), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1) =
          ∑ x : ZMod (3 * k + 2), if (zLee k x ≤ k ↔ zLee k (x - h) ≤ k) then 0 else 1 := by
        apply Finset.sum_congr rfl; intro x _
        simp only [hiff x, hiff (x - h)]
      rw [hcongr]
      change (∑ x : ZMod (3 * k + 2), if (min x.val (-x).val ≤ k ↔ min (x - h).val (-(x - h)).val ≤ k) then 0 else 1) = _
      rw [zmod_ball_symm_diff k (by omega) h]
      have hmin : min (2 * k + 1) (3 * k + 2 - (2 * k + 1)) = k + 1 := by omega
      rw [hmin]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hsub : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hsub]
  have hhigh : (∑ t ∈ Finset.Icc (k + 2) (2 * k + 1),
        ∑ x : ZMod (3 * k + 2), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1) =
      ∑ j ∈ Finset.range k, 2 * min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) := by
    refine Finset.sum_bij (fun t _ => 2 * k + 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Icc] at ht1 ht2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨2 * k + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      let j := 2 * k + 1 - t
      have hiff : ∀ x : ZMod (3 * k + 2), t ≤ zProf k x ↔ zLee k x ≤ j := by
        intro x; dsimp only [zProf, j]; split_ifs <;> omega
      have hcongr : (∑ x : ZMod (3 * k + 2), if (t ≤ zProf k x ↔ t ≤ zProf k (x - h)) then 0 else 1) =
          ∑ x : ZMod (3 * k + 2), if (zLee k x ≤ j ↔ zLee k (x - h) ≤ j) then 0 else 1 := by
        apply Finset.sum_congr rfl; intro x _
        simp only [hiff x, hiff (x - h)]
      rw [hcongr]
      change (∑ x : ZMod (3 * k + 2), if (min x.val (-x).val ≤ j ↔ min (x - h).val (-(x - h)).val ≤ j) then 0 else 1) = _
      rw [zmod_ball_symm_diff j (by omega) h]
      rfl
  rw [hlow, hhigh, ← Finset.mul_sum]
  ring

private lemma symm_diff_dist_le {α : Type*} [DecidableEq α] (X Y : Finset α) :
    Nat.dist X.card Y.card ≤ zSymD X Y := by
  have hx : (X.filter (fun i => i ∈ Y)).card + (X.filter (fun i => i ∉ Y)).card = X.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hy : (Y.filter (fun i => i ∈ X)).card + (Y.filter (fun i => i ∉ X)).card = Y.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hinter : X.filter (fun i => i ∈ Y) = Y.filter (fun i => i ∈ X) := by
    ext i; simp only [Finset.mem_filter]; exact and_comm
  rw [hinter] at hx
  dsimp only [zSymD]
  unfold Nat.dist
  omega

private lemma symm_diff_dist_eq_of_subset {α : Type*} [DecidableEq α] (X Y : Finset α)
    (h : X ⊆ Y ∨ Y ⊆ X) : zSymD X Y = Nat.dist X.card Y.card := by
  have hx : (X.filter (fun i => i ∈ Y)).card + (X.filter (fun i => i ∉ Y)).card = X.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hy : (Y.filter (fun i => i ∈ X)).card + (Y.filter (fun i => i ∉ X)).card = Y.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hinter : X.filter (fun i => i ∈ Y) = Y.filter (fun i => i ∈ X) := by
    ext i; simp only [Finset.mem_filter]; exact and_comm
  rw [hinter] at hx
  dsimp only [zSymD]
  rcases h with hXY | hYX
  · have h0 : X.filter (fun i => i ∉ Y) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact fun hi => hXY hi
    rw [h0, Finset.card_empty] at hx ⊢
    unfold Nat.dist; omega
  · have h0 : Y.filter (fun i => i ∉ X) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact fun hi => hYX hi
    rw [h0, Finset.card_empty] at hy ⊢
    unfold Nat.dist; omega

private lemma zSymD_sum {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    zSymD A B = ∑ x : α, if (x ∈ A ↔ x ∈ B) then 0 else 1 := by
  have h1 : (A.filter (fun i => i ∉ B)).card = ∑ x : α, if x ∈ A ∧ x ∉ B then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext x; simp
  have h2 : (B.filter (fun i => i ∉ A)).card = ∑ x : α, if x ∈ B ∧ x ∉ A then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext x; simp
  dsimp only [zSymD]
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

private lemma zSymD_tri {α : Type*} [Fintype α] [DecidableEq α] (A B C : Finset α) :
    zSymD A C ≤ zSymD A B + zSymD B C := by
  rw [zSymD_sum A C, zSymD_sum A B, zSymD_sum B C, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> simp [hA, hB, hC]

private lemma zSymD_symm {α : Type*} [DecidableEq α] (A B : Finset α) : zSymD A B = zSymD B A := by
  dsimp only [zSymD]; omega

private lemma zSymD_of_bij {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → α) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (A B A' B' : Finset α)
    (hA : ∀ x, f x ∈ A' ↔ x ∈ A) (hB : ∀ x, f x ∈ B' ↔ x ∈ B) :
    zSymD A B = zSymD A' B' := by
  rw [zSymD_sum A B, zSymD_sum A' B']
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x1 _ x2 _ h; rw [← hgf x1, ← hgf x2, h]
  · intro y _; exact ⟨g y, Finset.mem_univ _, hfg y⟩
  · intro x _; simp only [hA x, hB x]

private lemma zLee_neg (k : ℕ) (x : ZMod (3 * k + 2)) : zLee k (-x) = zLee k x := by
  dsimp only [zLee]; rw [neg_neg, min_comm]

private lemma zLee_zero_iff (k : ℕ) (x : ZMod (3 * k + 2)) : zLee k x = 0 ↔ x = 0 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hxlt : x.val < 3 * k + 2 := x.val_lt
  dsimp only [zLee]; rw [zmod_neg_val]
  constructor
  · intro h0
    have hv0 : x.val = 0 := by split_ifs at h0 <;> omega
    exact ZMod.val_injective (3 * k + 2) (by rw [hv0, ZMod.val_zero])
  · rintro rfl; simp [ZMod.val_zero]

private lemma zval_one (k : ℕ) (hk : 0 < k) : (1 : ZMod (3 * k + 2)).val = 1 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]

private lemma zval_two (k : ℕ) (hk : 0 < k) : (2 : ZMod (3 * k + 2)).val = 2 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hcast : ((2 : ℕ) : ZMod (3 * k + 2)) = (2 : ZMod (3 * k + 2)) := rfl
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma zLee_one (k : ℕ) (hk : 0 < k) : zLee k 1 = 1 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  dsimp only [zLee]; rw [zmod_neg_val, zval_one k hk]
  simp only [Nat.one_ne_zero, ↓reduceIte]; omega

private lemma zLee_two (k : ℕ) (hk : 0 < k) : zLee k 2 = 2 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  dsimp only [zLee]; rw [zmod_neg_val, zval_two k hk]
  have h20 : (2 : ℕ) ≠ 0 := by omega
  simp only [h20, ↓reduceIte]; omega

private lemma zLee_le1_iff (k : ℕ) (hk : 0 < k) (x : ZMod (3 * k + 2)) :
    zLee k x ≤ 1 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hxlt : x.val < 3 * k + 2 := x.val_lt
  constructor
  · intro hle
    dsimp only [zLee] at hle; rw [zmod_neg_val] at hle
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 3 * k + 1 := by split_ifs at hle <;> omega
    rcases hcases with h0 | h1 | hm1
    · left; exact ZMod.val_injective (3 * k + 2) (by rw [h0, ZMod.val_zero])
    · right; left; exact ZMod.val_injective (3 * k + 2) (by rw [h1, zval_one k hk])
    · right; right
      have hneg1 : (-1 : ZMod (3 * k + 2)).val = 3 * k + 1 := by
        rw [zmod_neg_val, zval_one k hk]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega
      exact ZMod.val_injective (3 * k + 2) (by rw [hm1, hneg1])
  · rintro (rfl | rfl | rfl)
    · rw [(zLee_zero_iff k 0).mpr rfl]; omega
    · rw [zLee_one k hk]
    · rw [zLee_neg, zLee_one k hk]

private def zSlice (k : ℕ) (u : ZMod (3 * k + 2)) : Finset (ZMod (3 * k + 2)) :=
  (Finset.univ : Finset (ZMod (3 * k + 2))).filter fun v =>
    zLee k u ≤ k ∧ zLee k v ≤ k ∧ zLee k (u + v) ≤ k

private lemma zSlice_mem_small (k : ℕ) (u v : ZMod (3 * k + 2)) (hu : u.val ≤ k) :
    v ∈ zSlice k u ↔ (v + (k : ZMod (3 * k + 2))).val < 2 * k + 1 - u.val := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hru : zLee k u ≤ k := by dsimp only [zLee]; omega
  have hiff1 : zLee k v ≤ k ↔ (v + (k : ZMod (3 * k + 2))).val < 2 * k + 1 :=
    zmod_ball_iff_shift k (by omega) v
  have hiff2 : zLee k (u + v) ≤ k ↔ (u + (v + (k : ZMod (3 * k + 2)))).val < 2 * k + 1 := by
    have hrew : u + v + (k : ZMod (3 * k + 2)) = u + (v + (k : ZMod (3 * k + 2))) := by ring
    dsimp only [zLee]
    rw [zmod_ball_iff_shift k (by omega) (u + v), hrew]
  simp only [zSlice, Finset.mem_filter, Finset.mem_univ, true_and, hru, true_and, hiff1, hiff2]
  constructor
  · rintro ⟨hw, huw⟩
    have hsum : (u + (v + (k : ZMod (3 * k + 2)))).val =
        u.val + (v + (k : ZMod (3 * k + 2))).val := by
      rw [ZMod.val_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsum] at huw; omega
  · intro hlt
    have hw : (v + (k : ZMod (3 * k + 2))).val < 2 * k + 1 := by omega
    have hsum : (u + (v + (k : ZMod (3 * k + 2)))).val =
        u.val + (v + (k : ZMod (3 * k + 2))).val := by
      rw [ZMod.val_add]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hw, by rw [hsum]; omega⟩

private lemma zSlice_card (k : ℕ) (u : ZMod (3 * k + 2)) : (zSlice k u).card = zProf k u := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hsmall : ∀ w : ZMod (3 * k + 2), w.val ≤ k → (zSlice k w).card = 2 * k + 1 - w.val := by
    intro w hw
    have hbij : (zSlice k w).card = (Finset.range (2 * k + 1 - w.val)).card := by
      refine Finset.card_bij (fun v _ => (v + (k : ZMod (3 * k + 2))).val) ?_ ?_ ?_
      · intro v hv; exact Finset.mem_range.mpr ((zSlice_mem_small k w v hw).mp hv)
      · intro a _ b _ hab; exact add_right_cancel (ZMod.val_injective (3 * k + 2) hab)
      · intro a ha
        have ha' : a < 2 * k + 1 - w.val := Finset.mem_range.mp ha
        let v : ZMod (3 * k + 2) := (a : ZMod (3 * k + 2)) - (k : ZMod (3 * k + 2))
        have hvadd : v + (k : ZMod (3 * k + 2)) = (a : ZMod (3 * k + 2)) := by dsimp only [v]; ring
        have hvval : (v + (k : ZMod (3 * k + 2))).val = a := by
          rw [hvadd]; exact ZMod.val_natCast_of_lt (by omega)
        exact ⟨v, (zSlice_mem_small k w v hw).mpr (by rw [hvval]; exact ha'), hvval⟩
    rw [hbij, Finset.card_range]
  have hneg_card : (zSlice k (-u)).card = (zSlice k u).card := by
    refine Finset.card_bij (fun v _ => -v) ?_ ?_ ?_
    · intro v hv
      simp only [zSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 : zLee k u ≤ k := by have h := hv.1; rwa [zLee_neg] at h
      have h2 : zLee k (-v) ≤ k := by rw [zLee_neg]; exact hv.2.1
      have h3 : zLee k (u + -v) ≤ k := by
        have hsum : u + -v = -(-u + v) := by ring
        rw [hsum, zLee_neg]; exact hv.2.2
      exact ⟨h1, h2, h3⟩
    · intro a _ b _ hab; exact neg_injective hab
    · intro v hv
      refine ⟨-v, ?_, neg_neg v⟩
      simp only [zSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hsum : -u + -v = -(u + v) := by ring
      rw [hsum, zLee_neg, zLee_neg, zLee_neg]
      exact hv
  by_cases hru : zLee k u ≤ k
  · have hru_eq : zProf k u = 2 * k + 1 - zLee k u := by dsimp only [zProf]; simp [hru]
    rw [hru_eq]
    rcases le_or_gt u.val k with hu | hu
    · have hru_val : zLee k u = u.val := by
        have hult : u.val < 3 * k + 2 := u.val_lt
        dsimp only [zLee]; rw [zmod_neg_val]; split_ifs <;> omega
      rw [hru_val]; exact hsmall u hu
    · have hneg_le : (-u).val ≤ k := by dsimp only [zLee] at hru; omega
      have hru_val : zLee k u = (-u).val := by dsimp only [zLee]; omega
      rw [hru_val, ← hneg_card]; exact hsmall (-u) hneg_le
  · have hru_eq : zProf k u = 0 := by dsimp only [zProf]; simp [hru]
    have hemp : zSlice k u = ∅ := by
      ext v; simp only [zSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      exact fun h => (hru h).elim
    rw [hru_eq, hemp, Finset.card_empty]

private lemma zBall_fiber_symD (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    zSymD (zBall k z) (zBall k 0) =
      ∑ u : ZMod (3 * k + 2),
        zSymD ((zSlice k (u - z.1)).image (fun v => v + z.2)) (zSlice k u) := by
  rw [zSymD_sum]
  have hprod : (∑ x : ZMod (3 * k + 2) × ZMod (3 * k + 2),
        if (x ∈ zBall k z ↔ x ∈ zBall k 0) then 0 else 1) =
      ∑ u : ZMod (3 * k + 2), ∑ v : ZMod (3 * k + 2),
        if ((u, v) ∈ zBall k z ↔ (u, v) ∈ zBall k 0) then 0 else 1 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hprod]
  apply Finset.sum_congr rfl; intro u _
  rw [zSymD_sum]
  apply Finset.sum_congr rfl; intro v _
  have hX : v ∈ (zSlice k (u - z.1)).image (fun w => w + z.2) ↔ (u, v) ∈ zBall k z := by
    simp only [zSlice, zBall, zHexR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, max_le_iff]
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      have hsub : w + z.2 - z.2 = w := by ring
      change (zLee k (u - z.1) ≤ k ∧ zLee k (w + z.2 - z.2) ≤ k) ∧
        zLee k ((u - z.1) + (w + z.2 - z.2)) ≤ k
      rw [hsub]; exact ⟨⟨h1, h2⟩, h3⟩
    · intro h
      change (zLee k (u - z.1) ≤ k ∧ zLee k (v - z.2) ≤ k) ∧
        zLee k ((u - z.1) + (v - z.2)) ≤ k at h
      exact ⟨v - z.2, ⟨h.1.1, h.1.2, h.2⟩, by ring⟩
  have hY : v ∈ zSlice k u ↔ (u, v) ∈ zBall k 0 := by
    simp only [zSlice, zBall, zHexR, Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff]
    change (zLee k u ≤ k ∧ zLee k v ≤ k ∧ zLee k (u + v) ≤ k) ↔
      (zLee k (u - 0) ≤ k ∧ zLee k (v - 0) ≤ k) ∧ zLee k ((u - 0) + (v - 0)) ≤ k
    simp only [sub_zero]; tauto
  simp only [hX, hY]

private lemma zBall_proj1_le (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    (∑ u : ZMod (3 * k + 2), Nat.dist (zProf k u) (zProf k (u - z.1))) ≤
      zSymD (zBall k z) (zBall k 0) := by
  rw [zBall_fiber_symD]
  refine Finset.sum_le_sum fun u _ => ?_
  let X := (zSlice k (u - z.1)).image (fun v => v + z.2)
  let Y := zSlice k u
  have hXcard : X.card = zProf k (u - z.1) := by
    dsimp only [X]
    rw [Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab), zSlice_card]
  have hYcard : Y.card = zProf k u := zSlice_card k u
  have hcomm : Nat.dist (zProf k u) (zProf k (u - z.1)) = Nat.dist X.card Y.card := by
    rw [hXcard, hYcard]; unfold Nat.dist; omega
  rw [hcomm]
  exact symm_diff_dist_le X Y

private lemma zBall_symD_trans (k : ℕ) (x y : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    zSymD (zBall k x) (zBall k y) = zSymD (zBall k (x - y)) (zBall k 0) := by
  refine zSymD_of_bij (fun p => p - y) (fun p => p + y)
    (fun p => by ext <;> dsimp <;> ring) (fun p => by ext <;> dsimp <;> ring)
    (zBall k x) (zBall k y) (zBall k (x - y)) (zBall k 0) ?_ ?_
  · intro p
    simp only [zBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have h : (p - y) - (x - y) = p - x := by ext <;> dsimp <;> ring
    rw [h]
  · intro p
    simp only [zBall, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero]

private lemma zBall_symD_swap (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    zSymD (zBall k z) (zBall k 0) = zSymD (zBall k (z.2, z.1)) (zBall k 0) := by
  refine zSymD_of_bij (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
    (fun _ => rfl) (fun _ => rfl)
    (zBall k z) (zBall k 0) (zBall k (z.2, z.1)) (zBall k 0) ?_ ?_
  · intro p
    dsimp only [zBall]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    dsimp only [zHexR]
    change max (max (zLee k (p.2 - z.2)) (zLee k (p.1 - z.1))) (zLee k ((p.2 - z.2) + (p.1 - z.1))) ≤ k ↔
      max (max (zLee k (p.1 - z.1)) (zLee k (p.2 - z.2))) (zLee k ((p.1 - z.1) + (p.2 - z.2))) ≤ k
    rw [max_comm (zLee k (p.2 - z.2)) (zLee k (p.1 - z.1)), add_comm (p.2 - z.2)]
  · intro p
    simp only [zBall, zHexR, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero]
    rw [max_comm (zLee k p.2) (zLee k p.1), add_comm p.2 p.1]

private lemma zBall_symD_shear (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    zSymD (zBall k z) (zBall k 0) = zSymD (zBall k (z.1 + z.2, -z.2)) (zBall k 0) := by
  have hR : ∀ q : ZMod (3 * k + 2) × ZMod (3 * k + 2), zHexR k (q.1 + q.2, -q.2) = zHexR k q := by
    intro q
    dsimp only [zHexR]
    have hsum : q.1 + q.2 + -q.2 = q.1 := by ring
    rw [hsum, zLee_neg]
    omega
  refine zSymD_of_bij (fun p => (p.1 + p.2, -p.2)) (fun p => (p.1 + p.2, -p.2))
    (fun p => by ext <;> dsimp <;> ring) (fun p => by ext <;> dsimp <;> ring)
    (zBall k z) (zBall k 0) (zBall k (z.1 + z.2, -z.2)) (zBall k 0) ?_ ?_
  · intro p
    simp only [zBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : (p.1 + p.2, -p.2) - (z.1 + z.2, -z.2) = ((p - z).1 + (p - z).2, -(p - z).2) := by
      ext <;> dsimp <;> ring
    rw [hsub, hR (p - z)]
  · intro p
    simp only [zBall, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero]
    rw [hR p]

private lemma zBall_dist_ge_4k2 (k : ℕ) (hk : 0 < k)
    (x y : ZMod (3 * k + 2) × ZMod (3 * k + 2)) (hne : x ≠ y) :
    4 * k + 2 ≤ zSymD (zBall k x) (zBall k y) := by
  have hprof_ge1 : ∀ h : ZMod (3 * k + 2), 1 ≤ zLee k h →
      4 * k + 2 ≤ ∑ u : ZMod (3 * k + 2), Nat.dist (zProf k u) (zProf k (u - h)) := by
    intro h hh
    rw [profile_formula k hk h]
    have h1 : 1 ≤ min (zLee k h) (k + 1) := by omega
    have h2 : k ≤ ∑ j ∈ Finset.range k, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) := by
      calc
        k = ∑ _j ∈ Finset.range k, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range k, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) :=
              Finset.sum_le_sum fun j hj => by have := Finset.mem_range.mp hj; omega
    have hmul : k + 1 ≤ (k + 1) * min (zLee k h) (k + 1) := by
      calc k + 1 = (k + 1) * 1 := by ring
        _ ≤ (k + 1) * min (zLee k h) (k + 1) := Nat.mul_le_mul_left _ h1
    omega
  rw [zBall_symD_trans]
  let z := x - y
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hne
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h2' => hz0 (Prod.ext h1 h2')
    have hrp : 1 ≤ zLee k z.2 := by have := (zLee_zero_iff k z.2).not.mpr h2; omega
    rw [zBall_symD_swap]
    exact le_trans (hprof_ge1 z.2 hrp) (zBall_proj1_le k (z.2, z.1))
  · have hrp : 1 ≤ zLee k z.1 := by have := (zLee_zero_iff k z.1).not.mpr h1; omega
    exact le_trans (hprof_ge1 z.1 hrp) (zBall_proj1_le k z)

private lemma zBall_dist_ge_8k2 (k : ℕ) (hk : 0 < k)
    (x y : ZMod (3 * k + 2) × ZMod (3 * k + 2)) (hgt : 1 < zHexR k (x - y)) :
    8 * k + 2 ≤ zSymD (zBall k x) (zBall k y) := by
  have hprof_ge2 : ∀ h : ZMod (3 * k + 2), 2 ≤ zLee k h →
      8 * k + 2 ≤ ∑ u : ZMod (3 * k + 2), Nat.dist (zProf k u) (zProf k (u - h)) := by
    intro h hh
    rw [profile_formula k hk h]
    have h1 : 2 ≤ min (zLee k h) (k + 1) := by omega
    have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
    have hsplit : (∑ j ∈ Finset.range k, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1)))) =
        min (zLee k h) (min (2 * 0 + 1) (3 * k + 2 - (2 * 0 + 1))) +
          ∑ j ∈ (Finset.range k).erase 0, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) :=
      (Finset.add_sum_erase _ _ h0mem).symm
    have h0val : min (zLee k h) (min (2 * 0 + 1) (3 * k + 2 - (2 * 0 + 1))) = 1 := by omega
    have hrest : 2 * (k - 1) ≤
        ∑ j ∈ (Finset.range k).erase 0, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) := by
      calc
        2 * (k - 1) = ∑ _j ∈ (Finset.range k).erase 0, 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem h0mem, Finset.card_range, smul_eq_mul]; ring
        _ ≤ ∑ j ∈ (Finset.range k).erase 0, min (zLee k h) (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) :=
              Finset.sum_le_sum fun j hj => by
                have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
                have hlt : j < k := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
                omega
    have hmul : 2 * (k + 1) ≤ (k + 1) * min (zLee k h) (k + 1) := by
      calc 2 * (k + 1) = (k + 1) * 2 := by ring
        _ ≤ (k + 1) * min (zLee k h) (k + 1) := Nat.mul_le_mul_left _ h1
    omega
  rw [zBall_symD_trans]
  let z := x - y
  have hgt' : 1 < zHexR k z := hgt
  dsimp only [zHexR] at hgt'
  have hcases : 2 ≤ zLee k z.1 ∨ 2 ≤ zLee k z.2 ∨ 2 ≤ zLee k (z.1 + z.2) := by omega
  rcases hcases with h1 | h2 | h3
  · exact le_trans (hprof_ge2 z.1 h1) (zBall_proj1_le k z)
  · rw [zBall_symD_swap]; exact le_trans (hprof_ge2 z.2 h2) (zBall_proj1_le k (z.2, z.1))
  · rw [zBall_symD_shear]; exact le_trans (hprof_ge2 (z.1 + z.2) h3) (zBall_proj1_le k (z.1 + z.2, -z.2))

private lemma zBall_dist_10 (k : ℕ) (hk : 0 < k) :
    zSymD (zBall k (1, 0)) (zBall k 0) = 4 * k + 2 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  rw [zBall_fiber_symD]
  have hslice_sub : ∀ u : ZMod (3 * k + 2),
      zSlice k (u - 1) ⊆ zSlice k u ∨ zSlice k u ⊆ zSlice k (u - 1) := by
    intro u
    by_cases hru : zLee k u ≤ k
    · by_cases hru1 : zLee k (u - 1) ≤ k
      · have hult : u.val < 3 * k + 2 := u.val_lt
        have hu1val : (u - 1).val = if u.val = 0 then 3 * k + 1 else u.val - 1 := by
          rw [zmod_sub_val, zval_one k hk]; split_ifs <;> omega
        by_cases hpos : 1 ≤ u.val ∧ u.val ≤ k
        · right
          intro v hv
          have h1 := (zSlice_mem_small k u v hpos.2).mp hv
          have hu1le : (u - 1).val ≤ k := by rw [hu1val]; split_ifs <;> omega
          exact (zSlice_mem_small k (u - 1) v hu1le).mpr (by rw [hu1val]; split_ifs <;> omega)
        · left
          have hneg_u : (-u).val < k := by
            dsimp only [zLee] at hru hru1
            rw [zmod_neg_val] at hru hru1 ⊢
            rw [hu1val] at hru1
            split_ifs at hru hru1 ⊢ <;> omega
          have hneg_u1 : (-(u - 1)).val = (-u).val + 1 := by
            have hrew : -(u - 1) = (-u) + 1 := by ring
            rw [hrew, ZMod.val_add, zval_one k hk]
            exact Nat.mod_eq_of_lt (by omega)
          have hmem_neg : ∀ w v : ZMod (3 * k + 2), v ∈ zSlice k w ↔ -v ∈ zSlice k (-w) := by
            intro w v
            simp only [zSlice, Finset.mem_filter, Finset.mem_univ, true_and]
            have hsum : -w + -v = -(w + v) := by ring
            rw [hsum, zLee_neg, zLee_neg, zLee_neg]
          intro v hv
          have hv1 : -v ∈ zSlice k (-(u - 1)) := (hmem_neg (u - 1) v).mp hv
          have hv2 := (zSlice_mem_small k (-(u - 1)) (-v) (by omega)).mp hv1
          have hv3 : -v ∈ zSlice k (-u) := (zSlice_mem_small k (-u) (-v) (by omega)).mpr (by omega)
          exact (hmem_neg u v).mpr hv3
      · left; intro v hv; exact (hru1 (Finset.mem_filter.mp hv).2.1).elim
    · right; intro v hv; exact (hru (Finset.mem_filter.mp hv).2.1).elim
  have hterm : ∀ u : ZMod (3 * k + 2),
      zSymD ((zSlice k (u - 1)).image (fun v => v + 0)) (zSlice k u) =
        Nat.dist (zProf k u) (zProf k (u - 1)) := by
    intro u
    have hXeq : (zSlice k (u - 1)).image (fun v => v + 0) = zSlice k (u - 1) := by ext v; simp
    rw [hXeq, symm_diff_dist_eq_of_subset _ _ (hslice_sub u), zSlice_card, zSlice_card]
    unfold Nat.dist; omega
  rw [Finset.sum_congr rfl fun u _ => hterm u, profile_formula k hk 1, zLee_one k hk]
  have h1 : min 1 (k + 1) = 1 := by omega
  have h2 : (∑ j ∈ Finset.range k, min 1 (min (2 * j + 1) (3 * k + 2 - (2 * j + 1)))) = k := by
    have ht : ∀ j ∈ Finset.range k, min 1 (min (2 * j + 1) (3 * k + 2 - (2 * j + 1))) = 1 := by
      intro j hj; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_congr rfl ht]; simp
  rw [h1, h2]
  ring

private lemma zBall_list_bounds (k : ℕ) (hk : 0 < k)
    (A : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))) :
    ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
        zSymD A (zBall k x) ≤ 2 * k).card ≤ 1 ∧
      ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
        zSymD A (zBall k x) ≤ 4 * k).card ≤ 3 := by
  constructor
  · by_contra hgt
    have h2 : 1 < ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
        zSymD A (zBall k x) ≤ 2 * k).card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨x, hx, y, hy, hxy⟩
    have hx' : zSymD A (zBall k x) ≤ 2 * k := (Finset.mem_filter.mp hx).2
    have hy' : zSymD A (zBall k y) ≤ 2 * k := (Finset.mem_filter.mp hy).2
    have htri := zSymD_tri (zBall k x) A (zBall k y)
    rw [zSymD_symm (zBall k x) A] at htri
    have hlb := zBall_dist_ge_4k2 k hk x y hxy
    omega
  · let S := (Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
      zSymD A (zBall k x) ≤ 4 * k
    change S.card ≤ 3
    by_cases hSemp : S = ∅
    · rw [hSemp, Finset.card_empty]; omega
    · rcases Finset.nonempty_iff_ne_empty.mpr hSemp with ⟨x0, hx0⟩
      let T := (S.erase x0).image (fun x => x - x0)
      have hTcard : T.card + 1 = S.card := by
        have hinj : T.card = (S.erase x0).card :=
          Finset.card_image_of_injective _ fun a b hab => by
            rw [sub_eq_add_neg, sub_eq_add_neg] at hab; exact add_right_cancel hab
        rw [hinj, Finset.card_erase_of_mem hx0]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x0, hx0⟩
        omega
      have hT_R1 : ∀ y ∈ T, y ≠ 0 ∧ zHexR k y ≤ 1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hne : x ≠ x0 := (Finset.mem_erase.mp hx).1
        have hdx : zSymD A (zBall k x) ≤ 4 * k := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        have hdx0 : zSymD A (zBall k x0) ≤ 4 * k := (Finset.mem_filter.mp hx0).2
        have htri := zSymD_tri (zBall k x) A (zBall k x0)
        rw [zSymD_symm (zBall k x) A] at htri
        refine ⟨sub_ne_zero.mpr hne, ?_⟩
        by_contra hgt
        have hlb := zBall_dist_ge_8k2 k hk x x0 (by omega)
        omega
      have hT_pair : ∀ y ∈ T, ∀ z ∈ T, zHexR k (y - z) ≤ 1 := by
        intro y hy z hz
        rcases Finset.mem_image.mp hy with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨x2, hx2, rfl⟩
        have h1 : zSymD A (zBall k x1) ≤ 4 * k := (Finset.mem_filter.mp (Finset.mem_erase.mp hx1).2).2
        have h2 : zSymD A (zBall k x2) ≤ 4 * k := (Finset.mem_filter.mp (Finset.mem_erase.mp hx2).2).2
        have htri := zSymD_tri (zBall k x1) A (zBall k x2)
        rw [zSymD_symm (zBall k x1) A] at htri
        have hrew : (x1 - x0) - (x2 - x0) = x1 - x2 := by ext <;> dsimp <;> ring
        rw [hrew]
        by_contra hgt
        have hlb := zBall_dist_ge_8k2 k hk x1 x2 (by omega)
        omega
      let U1 : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2)) := {(1, 0), (0, -1), (-1, 1)}
      let U2 : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2)) := {(-1, 0), (0, 1), (1, -1)}
      have hT_sub : T ⊆ U1 ∪ U2 := by
        intro y hy
        rcases hT_R1 y hy with ⟨hy0, hyR⟩
        dsimp only [zHexR] at hyR
        have h1 := (zLee_le1_iff k hk y.1).mp (by omega)
        have h2 := (zLee_le1_iff k hk y.2).mp (by omega)
        have h3 : zLee k (y.1 + y.2) ≤ 1 := by omega
        rcases y with ⟨a, b⟩
        dsimp only at hy0 h1 h2 h3
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact (hy0 rfl).elim
        · simp [U1, U2]
        · simp [U1, U2]
        · simp [U1, U2]
        · have : (1 : ZMod (3 * k + 2)) + 1 = 2 := by ring
          rw [this, zLee_two k hk] at h3; omega
        · simp [U1, U2]
        · simp [U1, U2]
        · simp [U1, U2]
        · have : (-1 : ZMod (3 * k + 2)) + -1 = -(2 : ZMod (3 * k + 2)) := by ring
          rw [this, zLee_neg, zLee_two k hk] at h3; omega
      have hU1_indep : ∀ y ∈ U1, ∀ z ∈ U1, y ≠ z → 1 < zHexR k (y - z) := by
        intro y hy z hz hne
        simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hy hz
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        · exact (hne rfl).elim
        · dsimp only [zHexR]
          have : (1 - 0 : ZMod (3 * k + 2)) + (0 - -1) = 2 := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (1 - -1 : ZMod (3 * k + 2)) = 2 := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (0 - 1 : ZMod (3 * k + 2)) + (-1 - 0) = -(2 : ZMod (3 * k + 2)) := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_neg, zLee_two k hk]; omega
        · exact (hne rfl).elim
        · dsimp only [zHexR]
          have : (-1 - 1 : ZMod (3 * k + 2)) = -(2 : ZMod (3 * k + 2)) := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_neg, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (-1 - 1 : ZMod (3 * k + 2)) = -(2 : ZMod (3 * k + 2)) := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_neg, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (1 - -1 : ZMod (3 * k + 2)) = 2 := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_two k hk]; omega
        · exact (hne rfl).elim
      have hU2_indep : ∀ y ∈ U2, ∀ z ∈ U2, y ≠ z → 1 < zHexR k (y - z) := by
        intro y hy z hz hne
        simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hy hz
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        · exact (hne rfl).elim
        · dsimp only [zHexR]
          have : (-1 - 0 : ZMod (3 * k + 2)) + (0 - 1) = -(2 : ZMod (3 * k + 2)) := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_neg, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (-1 - 1 : ZMod (3 * k + 2)) = -(2 : ZMod (3 * k + 2)) := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_neg, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (0 - -1 : ZMod (3 * k + 2)) + (1 - 0) = 2 := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_two k hk]; omega
        · exact (hne rfl).elim
        · dsimp only [zHexR]
          have : (1 - -1 : ZMod (3 * k + 2)) = 2 := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (1 - -1 : ZMod (3 * k + 2)) = 2 := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_two k hk]; omega
        · dsimp only [zHexR]
          have : (-1 - 1 : ZMod (3 * k + 2)) = -(2 : ZMod (3 * k + 2)) := by ring
          simp only [Prod.fst_sub, Prod.snd_sub, this, zLee_neg, zLee_two k hk]; omega
        · exact (hne rfl).elim
      have hTU1 : (T ∩ U1).card ≤ 1 := by
        by_contra hgt
        rcases Finset.one_lt_card.mp (by omega : 1 < (T ∩ U1).card) with ⟨y, hy, z, hz, hne⟩
        have hp := hT_pair y (Finset.mem_inter.mp hy).1 z (Finset.mem_inter.mp hz).1
        have hi := hU1_indep y (Finset.mem_inter.mp hy).2 z (Finset.mem_inter.mp hz).2 hne
        omega
      have hTU2 : (T ∩ U2).card ≤ 1 := by
        by_contra hgt
        rcases Finset.one_lt_card.mp (by omega : 1 < (T ∩ U2).card) with ⟨y, hy, z, hz, hne⟩
        have hp := hT_pair y (Finset.mem_inter.mp hy).1 z (Finset.mem_inter.mp hz).1
        have hi := hU2_indep y (Finset.mem_inter.mp hy).2 z (Finset.mem_inter.mp hz).2 hne
        omega
      have hT_le2 : T.card ≤ (T ∩ U1).card + (T ∩ U2).card := by
        have hsub : T ⊆ (T ∩ U1) ∪ (T ∩ U2) := by
          intro y hy
          rcases Finset.mem_union.mp (hT_sub hy) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, h2⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega

private lemma zBall_witness (k : ℕ) (hk : 0 < k) :
    ∃ A : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2)),
      ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
        zSymD A (zBall k x) ≤ 2 * k + 1).card = 3 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  let x0 : ZMod (3 * k + 2) × ZMod (3 * k + 2) := (0, 0)
  let x1 : ZMod (3 * k + 2) × ZMod (3 * k + 2) := (1, 0)
  let x2 : ZMod (3 * k + 2) × ZMod (3 * k + 2) := (0, 1)
  let A := (zBall k x0 ∩ zBall k x1) ∪ (zBall k x1 ∩ zBall k x2) ∪ (zBall k x2 ∩ zBall k x0)
  let rot : ZMod (3 * k + 2) × ZMod (3 * k + 2) → ZMod (3 * k + 2) × ZMod (3 * k + 2) :=
    fun p => (1 - p.1 - p.2, p.1)
  let rotInv : ZMod (3 * k + 2) × ZMod (3 * k + 2) → ZMod (3 * k + 2) × ZMod (3 * k + 2) :=
    fun p => (p.2, 1 - p.1 - p.2)
  have hrot_rl : ∀ p, rot (rotInv p) = p := fun p => by dsimp only [rot, rotInv]; ext <;> dsimp <;> ring
  have hrot_lr : ∀ p, rotInv (rot p) = p := fun p => by dsimp only [rot, rotInv]; ext <;> dsimp <;> ring
  have hrot0 : rot x0 = x1 := by dsimp only [rot, x0, x1]; ext <;> dsimp <;> ring
  have hrot1 : rot x1 = x2 := by dsimp only [rot, x1, x2]; ext <;> dsimp <;> ring
  have hrot2 : rot x2 = x0 := by dsimp only [rot, x2, x0]; ext <;> dsimp <;> ring
  have hrotR : ∀ p q : ZMod (3 * k + 2) × ZMod (3 * k + 2), zHexR k (rot p - rot q) = zHexR k (p - q) := by
    intro p q
    dsimp only [zHexR, rot]
    have h1 : 1 - p.1 - p.2 - (1 - q.1 - q.2) = -((p.1 - q.1) + (p.2 - q.2)) := by ring
    have h2 : -((p.1 - q.1) + (p.2 - q.2)) + (p.1 - q.1) = -(p.2 - q.2) := by ring
    change max (max (zLee k (1 - p.1 - p.2 - (1 - q.1 - q.2))) (zLee k (p.1 - q.1)))
        (zLee k ((1 - p.1 - p.2 - (1 - q.1 - q.2)) + (p.1 - q.1))) =
      max (max (zLee k (p.1 - q.1)) (zLee k (p.2 - q.2))) (zLee k ((p.1 - q.1) + (p.2 - q.2)))
    rw [h1, h2, zLee_neg, zLee_neg]
    omega
  have hrotH : ∀ z p, rot p ∈ zBall k (rot z) ↔ p ∈ zBall k z := by
    intro z p
    simp only [zBall, Finset.mem_filter, Finset.mem_univ, true_and, hrotR]
  have hrotA : ∀ p, rot p ∈ A ↔ p ∈ A := by
    intro p
    have h0 : rot p ∈ zBall k x1 ↔ p ∈ zBall k x0 := by rw [← hrot0]; exact hrotH x0 p
    have h1 : rot p ∈ zBall k x2 ↔ p ∈ zBall k x1 := by rw [← hrot1]; exact hrotH x1 p
    have h2 : rot p ∈ zBall k x0 ↔ p ∈ zBall k x2 := by rw [← hrot2]; exact hrotH x2 p
    dsimp only [A]
    simp only [Finset.mem_union, Finset.mem_inter]
    rw [h0, h1, h2]
    by_cases ha : p ∈ zBall k x0 <;> by_cases hb : p ∈ zBall k x1 <;> by_cases hc : p ∈ zBall k x2 <;>
      simp [ha, hb, hc]
  have hDA01 : zSymD A (zBall k x0) = zSymD A (zBall k x1) :=
    zSymD_of_bij rot rotInv hrot_rl hrot_lr A (zBall k x0) A (zBall k x1) hrotA
      (fun p => by rw [← hrot0]; exact hrotH x0 p)
  have hDA12 : zSymD A (zBall k x1) = zSymD A (zBall k x2) :=
    zSymD_of_bij rot rotInv hrot_rl hrot_lr A (zBall k x1) A (zBall k x2) hrotA
      (fun p => by rw [← hrot1]; exact hrotH x1 p)
  have hD01 : zSymD (zBall k x0) (zBall k x1) = 4 * k + 2 := by
    rw [zSymD_symm]; exact zBall_dist_10 k hk
  have hD12 : zSymD (zBall k x1) (zBall k x2) = 4 * k + 2 := by
    rw [← hD01]
    exact (zSymD_of_bij rot rotInv hrot_rl hrot_lr (zBall k x0) (zBall k x1) (zBall k x1) (zBall k x2)
      (fun p => by rw [← hrot0]; exact hrotH x0 p)
      (fun p => by rw [← hrot1]; exact hrotH x1 p)).symm
  have hD20 : zSymD (zBall k x2) (zBall k x0) = 4 * k + 2 := by
    rw [← hD12]
    exact (zSymD_of_bij rot rotInv hrot_rl hrot_lr (zBall k x1) (zBall k x2) (zBall k x2) (zBall k x0)
      (fun p => by rw [← hrot1]; exact hrotH x1 p)
      (fun p => by rw [← hrot2]; exact hrotH x2 p)).symm
  have hsum_maj : 2 * (zSymD A (zBall k x0) + zSymD A (zBall k x1) + zSymD A (zBall k x2)) =
      zSymD (zBall k x0) (zBall k x1) + zSymD (zBall k x1) (zBall k x2) + zSymD (zBall k x2) (zBall k x0) := by
    rw [zSymD_sum A (zBall k x0), zSymD_sum A (zBall k x1), zSymD_sum A (zBall k x2),
      zSymD_sum (zBall k x0) (zBall k x1), zSymD_sum (zBall k x1) (zBall k x2),
      zSymD_sum (zBall k x2) (zBall k x0),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    have hAmem : p ∈ A ↔
        (p ∈ zBall k x0 ∧ p ∈ zBall k x1) ∨ (p ∈ zBall k x1 ∧ p ∈ zBall k x2) ∨
        (p ∈ zBall k x2 ∧ p ∈ zBall k x0) := by
      dsimp only [A]
      simp only [Finset.mem_union, Finset.mem_inter, or_assoc]
    by_cases h0 : p ∈ zBall k x0 <;> by_cases h1 : p ∈ zBall k x1 <;> by_cases h2 : p ∈ zBall k x2 <;>
      simp [hAmem, h0, h1, h2]
  have hDA_val : zSymD A (zBall k x0) = 2 * k + 1 ∧ zSymD A (zBall k x1) = 2 * k + 1 ∧
      zSymD A (zBall k x2) = 2 * k + 1 := by omega
  refine ⟨A, ?_⟩
  have h1ne0 : (1 : ZMod (3 * k + 2)) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [zval_one k hk, ZMod.val_zero] at this
    omega
  have hx01 : x0 ≠ x1 := fun h => h1ne0 (congrArg Prod.fst h).symm
  have hx02 : x0 ≠ x2 := fun h => h1ne0 (congrArg Prod.snd h).symm
  have hx12 : x1 ≠ x2 := fun h => h1ne0 (congrArg Prod.fst h)
  have h3le : 3 ≤ ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
      zSymD A (zBall k x) ≤ 2 * k + 1).card := by
    have hsub : ({x0, x1, x2} : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))) ⊆
        (Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
          zSymD A (zBall k x) ≤ 2 * k + 1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard3 : ({x0, x1, x2} : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hx12]
      · simp [hx01, hx02]
    calc 3 = ({x0, x1, x2} : Finset _).card := hcard3.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hle3 : ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
      zSymD A (zBall k x) ≤ 2 * k + 1).card ≤ 3 := by
    have hmono : ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
          zSymD A (zBall k x) ≤ 2 * k + 1).card ≤
        ((Finset.univ : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))).filter fun x =>
          zSymD A (zBall k x) ≤ 4 * k).card := by
      apply Finset.card_le_card; intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by
        have := (Finset.mem_filter.mp hx).2; omega⟩
    exact le_trans hmono (zBall_list_bounds k hk A).2
  omega

theorem Conjectures.Goldbach.Hpz75vList : (by
  classical
  exact
    ∀ k : ℕ, 0 < k →
      let r := fun x : ZMod (3*k+2) => min x.val (-x).val
      let P := (Finset.univ : Finset (ZMod (3*k+2) × ZMod (3*k+2)))
      let R := fun x : ZMod (3*k+2) × ZMod (3*k+2) => max (max (r x.1) (r x.2)) (r (x.1+x.2))
      let H := fun z => P.filter fun x => R (x-z) ≤ k
      let D := fun A B : Finset (ZMod (3*k+2) × ZMod (3*k+2)) =>
        (A.filter fun i => i ∉ B).card + (B.filter fun i => i ∉ A).card
      let N := fun A t => (P.filter fun x => D A (H x) ≤ t).card
      (∀ A ⊆ P, N A (2*k) ≤ 1 ∧ N A (4*k) ≤ 3) ∧
        ∃ A ⊆ P, N A (2*k+1) = 3) := by
  classical
  intro k hk r P R H D N
  constructor
  · intro A _
    exact zBall_list_bounds k hk A
  · rcases zBall_witness k hk with ⟨A, hA⟩
    exact ⟨A, Finset.subset_univ A, hA⟩
