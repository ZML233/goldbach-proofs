import Mathlib

theorem Conjectures.Goldbach.Hph18sReciprocalShare : (by
  classical
  exact
    ∀ (n : ℕ) (X R : Finset ℕ), (∀ x ∈ X, 2 ≤ x ∧ x+2 ≤ n) →
    let B := fun p : ℕ => X.filter (fun x => (p < x ∧ p ∣ x) ∨ (p < n-x ∧ p ∣ n-x))
    (∀ p ∈ R, Nat.Prime p ∧ p^2 ≤ n) →
    (∀ p : ℕ, Nat.Prime p → p^2 ≤ n → p ∉ R → B p = ∅) →
    let G := X.filter (fun x => Nat.Prime x ∧ Nat.Prime (n-x))
    ∀ F : ℕ → Finset ℕ, (∀ p ∈ R, ∀ q ∈ F p, q ∈ R ∧ q < p) →
    let C := fun p q : ℕ => B p ∩ B q
    (X.card : ℝ) + (∑ p ∈ R, ∑ q ∈ F p,
      ((C p q).card : ℝ)^2 / (∑ j ∈ F p, ((C p q ∩ C p j).card : ℝ))) ≤
      (G.card : ℝ) + ∑ p ∈ R, ((B p).card : ℝ)) := by
  classical
  dsimp only
  intro n X R hX _ hmiss F hF
  let B := fun p : ℕ => X.filter (fun x => (p < x ∧ p ∣ x) ∨ (p < n-x ∧ p ∣ n-x))
  let G := X.filter (fun x => Nat.Prime x ∧ Nat.Prime (n-x))
  let C := fun p q => B p ∩ B q
  let M := fun p x => (F p).filter (fun j => x ∈ C p j)
  let U := fun p => (B p).filter (fun x => (M p x).Nonempty)
  have sub (p : ℕ) : U p ⊆ B p := Finset.filter_subset _ _
  have cover : X ⊆ G ∪ R.biUnion (fun p => B p \ U p) := by
    intro x hx
    by_cases hg : Nat.Prime x ∧ Nat.Prime (n-x)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hg⟩)
    have factor (t : ℕ) (ht : 2 ≤ t) (hn : t ≤ n) (hc : ¬ t.Prime) :
        ∃ p : ℕ, p.Prime ∧ p^2 ≤ n ∧ p < t ∧ p ∣ t := by
      have hs := Nat.minFac_sq_le_self (by omega : 0 < t) hc
      have hp := Nat.minFac_prime (by omega : t ≠ 1)
      refine ⟨_,hp,hs.trans hn,?_,Nat.minFac_dvd t⟩
      have := hp.two_le
      nlinarith
    have ne : (R.filter (fun p => x ∈ B p)).Nonempty := by
      obtain ⟨h1,h2⟩ := hX x hx
      obtain ⟨p,hp,hs,he⟩ : ∃ p : ℕ, p.Prime ∧ p^2 ≤ n ∧ x ∈ B p := by
        by_cases h : Nat.Prime x
        · obtain ⟨p,hp,hs,hl,hd⟩ := factor (n-x) (by omega) (by omega) (fun hh => hg ⟨h,hh⟩)
          exact ⟨p,hp,hs,Finset.mem_filter.mpr ⟨hx,Or.inr ⟨hl,hd⟩⟩⟩
        · obtain ⟨p,hp,hs,hl,hd⟩ := factor x h1 (by omega) h
          exact ⟨p,hp,hs,Finset.mem_filter.mpr ⟨hx,Or.inl ⟨hl,hd⟩⟩⟩
      refine ⟨p,Finset.mem_filter.mpr ⟨?_,he⟩⟩
      by_contra h
      have he' : B p = ∅ := hmiss p hp hs h
      rw [he'] at he
      exact Finset.notMem_empty _ he
    obtain ⟨p,hpm,hmin⟩ := Finset.exists_min_image _ id ne
    obtain ⟨hr,hb⟩ := Finset.mem_filter.mp hpm
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hr,
      Finset.mem_sdiff.mpr ⟨hb,?_⟩⟩)
    intro h
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjr,hlt⟩ := hF p hr j hf
    exact hlt.not_ge (hmin j (Finset.mem_filter.mpr ⟨hjr,(Finset.mem_inter.mp hc).2⟩))
  have total : X.card + ∑ p ∈ R, (U p).card ≤ G.card + ∑ p ∈ R, (B p).card := by
    have bd : X.card ≤ G.card + ∑ p ∈ R, (B p \ U p).card :=
      (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    refine (Nat.add_le_add_right bd _).trans ?_
    rw [Nat.add_assoc,← Finset.sum_add_distrib]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun p _ =>
      (Finset.card_sdiff_add_card_eq_card (sub p)).le) _
  have share (p : ℕ) : (∑ q ∈ F p,
      ((C p q).card : ℝ)^2 / (∑ j ∈ F p, ((C p q ∩ C p j).card : ℝ))) ≤
      ((U p).card : ℝ) := by
    let D := fun x => ((M p x).card : ℝ)
    have hsub (q : ℕ) (hq : q ∈ F p) : C p q ⊆ U p := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
        q,Finset.mem_filter.mpr ⟨hq,hx⟩⟩
    have eq (q : ℕ) : (∑ x ∈ C p q, D x) =
        ∑ j ∈ F p, ((C p q ∩ C p j).card : ℝ) := by
      simp only [D,M,Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter,show (C p q).filter (fun x => x ∈ C p j) =
        C p q ∩ C p j by ext; simp]
      simp
    calc
      _ ≤ ∑ q ∈ F p, ∑ x ∈ U p, if x ∈ C p q then (1:ℝ) / D x else 0 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hpos (x : ℕ) (hx : x ∈ C p q) : 0 < D x := by
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp (hsub q hq hx)).2)
        rw [← eq, ← Finset.sum_filter,show (U p).filter (fun x => x ∈ C p q) = C p q by
          ext x; rw [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hsub q hq h,h⟩⟩]
        simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,one_pow] using
          Finset.sq_sum_div_le_sum_sq_div (C p q) (fun _ => (1:ℝ)) hpos
      _ = _ := by
        rw [Finset.sum_comm]
        calc
          _ = ∑ _x ∈ U p, (1:ℝ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hd : 0 < D x := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hx).2)
            rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
            change D x * (1 / D x) = 1
            rw [← mul_div_assoc,mul_one,div_self hd.ne']
          _ = _ := by simp
  have hb : (X.card : ℝ) + ∑ p ∈ R, ((U p).card : ℝ) ≤
      (G.card : ℝ) + ∑ p ∈ R, ((B p).card : ℝ) := by exact_mod_cast total
  exact (add_le_add_right (Finset.sum_le_sum (fun p _ => share p)) _).trans hb
