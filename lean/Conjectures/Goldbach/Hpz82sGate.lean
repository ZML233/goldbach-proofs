import Mathlib

theorem Conjectures.Goldbach.Hpz82sGate : (by
  classical
  exact
    ∀ (h d n : ℕ) (a : Fin d → Fin (n+1) → ℤ)
      (f : Fin d → Fin (n+1) → Fin (h+1)) (t : Fin (h+1) → ℤ),
      (∀ j, StrictMono (a j)) →
      let Q := fun g : Fin d → Fin (n+1) → Fin (h+1) => ∀ j i,
        (Finset.univ.filter fun x => g j x = i).card =
        (Finset.univ.filter fun x => f j x = i).card
      let e := fun (g : Fin d → Fin (n+1) → Fin (h+1)) (i : Fin (h+1)) =>
        (∑ j, ∑ x ∈ Finset.univ.filter (fun x => g j x = i), a j x) - t i
      (∑ i, e f i) = 0 →
      (∀ S : Finset (Fin (h+1)), ∃ g, Q g ∧ (∑ i ∈ S, e g i) ≤ 0) →
      ∃ g, Q g ∧ ∀ S : Finset (Fin (h+1)), 0 < ∑ i ∈ S, e g i →
        ∃ (j : Fin d) (x : Fin n), g j x.castSucc ∉ S ∧ g j x.succ ∈ S ∧
          e g (g j x.succ) - e g (g j x.castSucc) ≤ a j x.succ - a j x.castSucc) := by
  classical
  intro h d n a f t ha Q e _ hcoal
  let F : Finset (Fin d → Fin (n + 1) → Fin (h + 1)) := Finset.univ.filter Q
  have hfF : f ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Q]
    intro j i; trivial
  let Φ : (Fin d → Fin (n + 1) → Fin (h + 1)) → ℤ := fun g => ∑ i : Fin (h + 1), (e g i) ^ 2
  obtain ⟨g, hgF, hgmin⟩ := Finset.exists_min_image F Φ ⟨f, hfF⟩
  have hgQ : Q g := (Finset.mem_filter.mp hgF).2
  refine ⟨g, hgQ, ?_⟩
  intro S hSpos
  have hex : ∃ (j : Fin d) (x : Fin n), g j x.castSucc ∉ S ∧ g j x.succ ∈ S := by
    by_contra hnone
    push Not at hnone
    have hanti : ∀ (j : Fin d) (y₁ y₂ : Fin (n + 1)), y₁ ≤ y₂ → g j y₂ ∈ S → g j y₁ ∈ S := by
      intro j y₁ y₂ hle hmem
      have hstep : ∀ m : ℕ, ∀ z : Fin (n + 1), ∀ (hz : z.val + m < n + 1),
          g j ⟨z.val + m, hz⟩ ∈ S → g j z ∈ S := by
        intro m
        induction m with
        | zero =>
          intro z _ hz
          simpa using hz
        | succ m ih =>
          intro z hz hmem'
          let x : Fin n := ⟨z.val + m, by omega⟩
          have hx_succ : x.succ = ⟨z.val + (m + 1), by omega⟩ := by
            ext; simp [x]; omega
          have hx_cast : x.castSucc = ⟨z.val + m, by omega⟩ := by
            ext; simp [x]
          have hprev : g j x.castSucc ∈ S := by
            by_contra hnot
            exact hnone j x hnot (by rwa [hx_succ])
          exact ih z (by omega) (by rwa [← hx_cast])
      have hres := hstep (y₂.val - y₁.val) y₁ (by omega) (by
        have : (⟨y₁.val + (y₂.val - y₁.val), by omega⟩ : Fin (n + 1)) = y₂ := by
          ext; dsimp only; omega
        rwa [this])
      exact hres
    obtain ⟨g', hg'Q, hg'le⟩ := hcoal S
    have hsum_le : ∀ j : Fin d,
        ∑ y ∈ Finset.univ.filter (fun y => g j y ∈ S), a j y ≤
        ∑ y ∈ Finset.univ.filter (fun y => g' j y ∈ S), a j y := by
      intro j
      set T := Finset.univ.filter (fun y => g j y ∈ S)
      set T' := Finset.univ.filter (fun y => g' j y ∈ S)
      have hcard_eq : T.card = T'.card := by
        have h1 : T.card = ∑ i ∈ S, (Finset.univ.filter fun y => g j y = i).card := by
          simp only [T, Finset.card_filter]
          calc ∑ y : Fin (n + 1), (if g j y ∈ S then 1 else 0)
              = ∑ y : Fin (n + 1), ∑ i ∈ S, (if g j y = i then 1 else 0) := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  simp [Finset.sum_ite_eq]
            _ = ∑ i ∈ S, ∑ y : Fin (n + 1), (if g j y = i then 1 else 0) := Finset.sum_comm
        have h2 : T'.card = ∑ i ∈ S, (Finset.univ.filter fun y => g' j y = i).card := by
          simp only [T', Finset.card_filter]
          calc ∑ y : Fin (n + 1), (if g' j y ∈ S then 1 else 0)
              = ∑ y : Fin (n + 1), ∑ i ∈ S, (if g' j y = i then 1 else 0) := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  simp [Finset.sum_ite_eq]
            _ = ∑ i ∈ S, ∑ y : Fin (n + 1), (if g' j y = i then 1 else 0) := Finset.sum_comm
        rw [h1, h2]
        refine Finset.sum_congr rfl fun i _ => (hgQ j i).trans (hg'Q j i).symm
      set A := T \ T'
      set B := T' \ T
      have hAB_card : A.card = B.card := by
        have h1 : A.card + (T ∩ T').card = T.card := Finset.card_sdiff_add_card_inter T T'
        have h2 : B.card + (T' ∩ T).card = T'.card := Finset.card_sdiff_add_card_inter T' T
        rw [Finset.inter_comm] at h2
        omega
      have hsplit1 : ∑ y ∈ T, a j y = ∑ y ∈ A, a j y + ∑ y ∈ T ∩ T', a j y := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_left : T ∩ T' ⊆ T), Finset.sdiff_inter_self_left]
      have hsplit2 : ∑ y ∈ T', a j y = ∑ y ∈ B, a j y + ∑ y ∈ T ∩ T', a j y := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_right : T ∩ T' ⊆ T'),
          Finset.sdiff_inter_self_right]
      rw [hsplit1, hsplit2]
      suffices hAB : ∑ y ∈ A, a j y ≤ ∑ y ∈ B, a j y by linarith
      by_cases hAempty : A = ∅
      · have hBempty : B = ∅ := Finset.card_eq_zero.mp (by rw [← hAB_card, hAempty, Finset.card_empty])
        rw [hAempty, hBempty]
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
        have hBne : B.Nonempty := Finset.card_pos.mp (by rw [← hAB_card]; exact Finset.card_pos.mpr hAne)
        have hlt_all : ∀ x ∈ A, ∀ y ∈ B, x < y := by
          intro x hx y hy
          by_contra hge
          have hle : y ≤ x := not_lt.mp hge
          have hxT : g j x ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          have hyT : g j y ∈ S := hanti j y x hle hxT
          have hy_in : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyT⟩
          exact (Finset.mem_sdiff.mp hy).2 hy_in
        let m := A.max' hAne
        have hmA : m ∈ A := Finset.max'_mem A hAne
        calc ∑ y ∈ A, a j y
            ≤ ∑ _y ∈ A, a j m := Finset.sum_le_sum fun y hy => (ha j).monotone (Finset.le_max' A y hy)
          _ = (A.card : ℤ) * a j m := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (B.card : ℤ) * a j m := by rw [hAB_card]
          _ = ∑ _y ∈ B, a j m := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ B, a j y := Finset.sum_le_sum fun y hy => (ha j).monotone (hlt_all m hmA y hy).le
    have he_sum : ∀ (g₀ : Fin d → Fin (n + 1) → Fin (h + 1)),
        ∑ i ∈ S, e g₀ i =
          (∑ j : Fin d, ∑ y ∈ Finset.univ.filter (fun y => g₀ j y ∈ S), a j y) - ∑ i ∈ S, t i := by
      intro g₀
      dsimp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_filter]
      calc ∑ i ∈ S, ∑ y : Fin (n + 1), (if g₀ j y = i then a j y else 0)
          = ∑ y : Fin (n + 1), ∑ i ∈ S, (if g₀ j y = i then a j y else 0) := Finset.sum_comm
        _ = ∑ y : Fin (n + 1), (if g₀ j y ∈ S then a j y else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [Finset.sum_ite_eq]
    have hle : ∑ i ∈ S, e g i ≤ ∑ i ∈ S, e g' i := by
      rw [he_sum g, he_sum g']
      have := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsum_le j)
      linarith
    linarith
  obtain ⟨j, x, hu_out, hv_in⟩ := hex
  refine ⟨j, x, hu_out, hv_in, ?_⟩
  set u := g j x.castSucc
  set v := g j x.succ
  have huv : u ≠ v := fun heq => hu_out (by rwa [heq])
  let g' : Fin d → Fin (n + 1) → Fin (h + 1) :=
    fun j' y => if j' = j then g j' (Equiv.swap x.castSucc x.succ y) else g j' y
  have hg'Q : Q g' := by
    intro j' i
    by_cases hjj : j' = j
    · subst hjj
      rw [← hgQ j' i]
      refine Finset.card_bij (fun y _ => Equiv.swap x.castSucc x.succ y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', ↓reduceIte] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ heq
        exact (Equiv.swap x.castSucc x.succ).injective heq
      · intro y hy
        refine ⟨Equiv.swap x.castSucc x.succ y, ?_, Equiv.swap_apply_self _ _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', ↓reduceIte,
          Equiv.swap_apply_self] at hy ⊢
        exact hy
    · have : g' j' = g j' := by funext y; simp [g', hjj]
      rw [this]
      exact hgQ j' i
  have hg'F : g' ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hg'Q
  have hmin : Φ g ≤ Φ g' := hgmin g' hg'F
  set Δ : ℤ := a j x.succ - a j x.castSucc
  have hx_ne : x.castSucc ≠ x.succ := Fin.ne_of_lt x.castSucc_lt_succ
  have hΔpos : 0 < Δ := sub_pos.mpr (ha j x.castSucc_lt_succ)
  have he_diff : ∀ i : Fin (h + 1),
      e g' i = e g i + (if i = u then Δ else if i = v then -Δ else 0) := by
    intro i
    dsimp only [e]
    have hsum_j :
        (∑ y ∈ Finset.univ.filter (fun y => g' j y = i), a j y) =
        (∑ y ∈ Finset.univ.filter (fun y => g j y = i), a j y) +
          (if i = u then Δ else if i = v then -Δ else 0) := by
      simp only [Finset.sum_filter]
      let rem := (Finset.univ.erase x.castSucc).erase x.succ
      have hx2_mem : x.succ ∈ (Finset.univ : Finset (Fin (n + 1))).erase x.castSucc :=
        Finset.mem_erase.mpr ⟨hx_ne.symm, Finset.mem_univ _⟩
      have hdecomp : ∀ (gg : Fin d → Fin (n + 1) → Fin (h + 1)),
          (∑ y : Fin (n + 1), if gg j y = i then a j y else 0) =
            (if gg j x.castSucc = i then a j x.castSucc else 0) +
            ((if gg j x.succ = i then a j x.succ else 0) +
             ∑ y ∈ rem, if gg j y = i then a j y else 0) := by
        intro gg
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x.castSucc),
          ← Finset.add_sum_erase _ _ hx2_mem]
      rw [hdecomp g', hdecomp g]
      have hrem : (∑ y ∈ rem, if g' j y = i then a j y else 0) =
          ∑ y ∈ rem, if g j y = i then a j y else 0 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy2 : y ≠ x.succ := (Finset.mem_erase.mp hy).1
        have hy1 : y ≠ x.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp only [g', ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
      rw [hrem]
      have h1' : g' j x.castSucc = v := by simp only [g', ↓reduceIte, Equiv.swap_apply_left, v]
      have h2' : g' j x.succ = u := by simp only [g', ↓reduceIte, Equiv.swap_apply_right, u]
      rw [h1', h2']
      change (if v = i then a j x.castSucc else 0) +
          ((if u = i then a j x.succ else 0) + ∑ y ∈ rem, if g j y = i then a j y else 0) =
        ((if u = i then a j x.castSucc else 0) +
          ((if v = i then a j x.succ else 0) + ∑ y ∈ rem, if g j y = i then a j y else 0)) +
          (if i = u then Δ else if i = v then -Δ else 0)
      by_cases hiu : i = u
      · subst hiu
        simp only [↓reduceIte, huv.symm, Δ]
        ring
      · by_cases hiv : i = v
        · subst hiv
          simp only [↓reduceIte, hiu, Ne.symm hiu, Δ]
          ring
        · simp only [hiu, hiv, Ne.symm hiu, Ne.symm hiv, ↓reduceIte, add_zero]
    have hsum_all :
        (∑ j' : Fin d, ∑ y ∈ Finset.univ.filter (fun y => g' j' y = i), a j' y) =
        (∑ j' : Fin d, ∑ y ∈ Finset.univ.filter (fun y => g j' y = i), a j' y) +
          (if i = u then Δ else if i = v then -Δ else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hsum_j]
      have hother : (∑ j' ∈ Finset.univ.erase j, ∑ y ∈ Finset.univ.filter (fun y => g' j' y = i), a j' y) =
          ∑ j' ∈ Finset.univ.erase j, ∑ y ∈ Finset.univ.filter (fun y => g j' y = i), a j' y := by
        refine Finset.sum_congr rfl fun j' hj' => ?_
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        have : g' j' = g j' := by funext y; simp [g', hne]
        rw [this]
      rw [hother]
      ring
    linarith
  have hphi_diff : Φ g' - Φ g = 2 * Δ * (Δ - (e g v - e g u)) := by
    dsimp only [Φ]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (h + 1),
        (e g' i) ^ 2 - (e g i) ^ 2 =
          (if i = u then (e g u + Δ) ^ 2 - (e g u) ^ 2
           else if i = v then (e g v - Δ) ^ 2 - (e g v) ^ 2 else 0) := by
      intro i
      rw [he_diff i]
      by_cases hiu : i = u
      · subst hiu; simp only [↓reduceIte]
      · by_cases hiv : i = v
        · subst hiv; simp only [↓reduceIte, hiu]; ring
        · simp only [hiu, hiv, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    have hv_mem : v ∈ (Finset.univ : Finset (Fin (h + 1))).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ hv_mem]
    have hrest : ∑ i ∈ (Finset.univ.erase u).erase v,
        (if i = u then (e g u + Δ) ^ 2 - (e g u) ^ 2
         else if i = v then (e g v - Δ) ^ 2 - (e g v) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
      have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp only [hiu, hiv, ↓reduceIte]
    rw [hrest, add_zero]
    simp only [↓reduceIte, huv.symm]
    ring
  have hprod_nn : 0 ≤ 2 * Δ * (Δ - (e g v - e g u)) := by linarith
  have hlin_nn : 0 ≤ Δ - (e g v - e g u) := by
    have h2Δ : 0 < 2 * Δ := by linarith
    exact nonneg_of_mul_nonneg_right hprod_nn h2Δ
  linarith
