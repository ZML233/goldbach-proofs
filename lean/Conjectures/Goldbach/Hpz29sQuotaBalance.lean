import Mathlib

private abbrev QS := Finset ℕ

open scoped BigOperators

private theorem qcount (E M : QS) (T : Finset QS) (k : ℕ) :
    (∑ z ∈ E.powersetCard (k+1) ×ˢ T,
      (z.1.filter (fun x => Disjoint ((z.1.erase x) ∩ z.2) M)).card) =
    (((E.powersetCard k ×ˢ T).filter
      (fun z => Disjoint (z.1 ∩ z.2) M)).card) * (E.card - k) := by
  classical
  let U := (E.powersetCard (k+1) ×ˢ T).sigma
    (fun z => z.1.filter (fun x => Disjoint ((z.1.erase x) ∩ z.2) M))
  let V := ((E.powersetCard k ×ˢ T).filter
    (fun z => Disjoint (z.1 ∩ z.2) M)).sigma (fun z => E \ z.1)
  have hv : U.card = V.card := by
    apply Finset.card_bij (fun u _ => ⟨(u.1.1.erase u.2, u.1.2), u.2⟩)
    · rintro ⟨⟨A,B⟩,x⟩ hx
      have h := Finset.mem_sigma.mp hx
      rcases Finset.mem_product.mp h.1 with ⟨ha,hb⟩
      rcases Finset.mem_powersetCard.mp ha with ⟨haE,haK⟩
      rcases Finset.mem_filter.mp h.2 with ⟨hxA,hgood⟩
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,hb⟩,hgood⟩,
        Finset.mem_sdiff.mpr ⟨haE hxA, by simp⟩⟩
      exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans haE, by
        rw [Finset.card_erase_of_mem hxA,haK]; omega⟩
    · rintro ⟨⟨A,B⟩,x⟩ hx ⟨⟨A',B'⟩,y⟩ hy heq
      have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
      have hyA : y ∈ A' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1
      have hab : (A.erase x,B) = (A'.erase y,B') := congrArg Sigma.fst heq
      have hxy : x = y := congrArg (fun t : Σ _ : QS × QS, ℕ => t.2) heq
      have heA := congrArg Prod.fst hab
      have heB : B = B' := congrArg Prod.snd hab
      have heA' := congrArg (insert x) heA
      subst y
      rw [Finset.insert_erase hxA,Finset.insert_erase hyA] at heA'
      subst A'
      subst B'
      rfl
    · rintro ⟨⟨A,B⟩,x⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hab,hxa⟩
      rcases Finset.mem_filter.mp hab with ⟨hab,hgood⟩
      rcases Finset.mem_product.mp hab with ⟨ha,hb⟩
      rcases Finset.mem_powersetCard.mp ha with ⟨hAE,haK⟩
      rcases Finset.mem_sdiff.mp hxa with ⟨hxE,hxA⟩
      refine ⟨⟨(insert x A,B),x⟩,?_, by simp [Finset.erase_insert hxA]⟩
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,hb⟩,
        Finset.mem_filter.mpr ⟨by simp, by simpa [Finset.erase_insert hxA] using hgood⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hxE
        · exact hAE hz
      · rw [Finset.card_insert_of_notMem hxA,haK]
  rw [Finset.card_sigma, Finset.card_sigma] at hv
  rw [hv]
  have hsum :
      ∑ z ∈ (E.powersetCard k ×ˢ T).filter (fun z => Disjoint (z.1 ∩ z.2) M),
          (E \ z.1).card =
      ∑ _z ∈ (E.powersetCard k ×ˢ T).filter (fun z => Disjoint (z.1 ∩ z.2) M),
          (E.card-k) := by
    apply Finset.sum_congr rfl
    intro z hz
    have hzPS := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
    rw [Finset.card_sdiff_of_subset hzPS.1,hzPS.2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem qpoint (A B M : QS) (k l : ℕ) (ha : A.card = k+1) (hb : B.card = l+1)
    (hl : l ≤ k) :
    (l+1) * (A.filter (fun x => Disjoint ((A.erase x) ∩ B) M)).card ≤
      (k+1) * (B.filter (fun x => Disjoint (A ∩ (B.erase x)) M)).card := by
  classical
  let X := A.filter (fun x => Disjoint ((A.erase x) ∩ B) M)
  let Y := B.filter (fun x => Disjoint (A ∩ (B.erase x)) M)
  change (l+1)*X.card ≤ (k+1)*Y.card
  by_cases h : Disjoint (A ∩ B) M
  · have hX : X = A := by
      apply Finset.filter_true_of_mem
      intro x hx
      exact Finset.disjoint_left.mpr (fun v hv =>
        Finset.disjoint_left.mp h (Finset.mem_inter.mpr
          ⟨Finset.erase_subset _ _ (Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩))
    have hY : Y = B := by
      apply Finset.filter_true_of_mem
      intro x hx
      exact Finset.disjoint_left.mpr (fun v hv =>
        Finset.disjoint_left.mp h (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1,Finset.erase_subset _ _ (Finset.mem_inter.mp hv).2⟩))
    rw [hX,hY,ha,hb,Nat.mul_comm (l+1)]
  · by_cases hempty : X = ∅
    · simp [hempty]
    have hne : ∃ v, v ∈ A ∧ v ∈ B ∧ v ∈ M := by
      simpa [Finset.disjoint_left,Finset.mem_inter,and_assoc] using h
    obtain ⟨v,hva,hvb,hvm⟩ := hne
    have hsub : X ⊆ {v} := by
      intro x hx
      have hxgood := (Finset.mem_filter.mp hx).2
      have e : x = v := by
        by_contra hnv
        exact (Finset.disjoint_left.mp hxgood
          (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hnv,hva⟩,hvb⟩)) hvm
      simpa using e
    obtain ⟨x,hx⟩ := Finset.nonempty_of_ne_empty hempty
    have hxv : x = v := Finset.mem_singleton.mp (hsub hx)
    subst x
    have hvGood : Disjoint ((A.erase v) ∩ B) M := (Finset.mem_filter.mp hx).2
    have hy : v ∈ Y := by
      apply Finset.mem_filter.mpr
      refine ⟨hvb, Finset.disjoint_left.mpr ?_⟩
      intro w hw
      obtain ⟨hWa, hWb⟩ := Finset.mem_inter.mp hw
      obtain ⟨hWv, hWb⟩ := Finset.mem_erase.mp hWb
      exact Finset.disjoint_left.mp hvGood
        (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hWv,hWa⟩,hWb⟩)
    have hxLe : X.card ≤ 1 := by simpa using Finset.card_le_card hsub
    have hyGe : 1 ≤ Y.card := Finset.card_pos.mpr ⟨v,hy⟩
    calc
      (l+1)*X.card ≤ (l+1)*1 := Nat.mul_le_mul_left _ hxLe
      _ ≤ (k+1)*Y.card := Nat.mul_le_mul (Nat.succ_le_succ hl) hyGe

theorem Conjectures.Goldbach.Hpz29sQuotaBalance : (by
  classical
  exact
    ∀ (E M : Finset ℕ) (k l : ℕ), M ⊆ E → l ≤ k → k < E.card →
      let miss := fun a b =>
        let D := (E.powersetCard a) ×ˢ (E.powersetCard b)
        (((D.filter (fun z => Disjoint (z.1 ∩ z.2) M)).card : ℚ) / (D.card : ℚ))
      miss k (l+1) ≤ miss (k+1) l) := by
  classical
  intro E M k l _ hl hk
  let D (a b : ℕ) := E.powersetCard a ×ˢ E.powersetCard b
  let G (a b : ℕ) := (D a b).filter (fun z => Disjoint (z.1 ∩ z.2) M)
  have cardD (a b : ℕ) : (D a b).card = E.card.choose a * E.card.choose b := by
    simp [D]
  have swapG : (G l (k+1)).card = (G (k+1) l).card := by
    apply Finset.card_bij (fun z _ => z.swap)
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hD,hG⟩
      rcases Finset.mem_product.mp hD with ⟨h1,h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,by simpa [Finset.inter_comm] using hG⟩
    · intro a ha b hb he
      exact Prod.swap_injective he
    · intro z hz
      refine ⟨z.swap,?_,by simp⟩
      rcases Finset.mem_filter.mp hz with ⟨hD,hG⟩
      rcases Finset.mem_product.mp hD with ⟨h1,h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,by simpa [Finset.inter_comm] using hG⟩
  have left := qcount E M (E.powersetCard (l+1)) k
  have right := qcount E M (E.powersetCard (k+1)) l
  change (∑ z ∈ D (k+1) (l+1), _) = (G k (l+1)).card * (E.card-k) at left
  change (∑ z ∈ D (l+1) (k+1), _) = (G l (k+1)).card * (E.card-l) at right
  rw [swapG] at right
  have right' :
      (∑ z ∈ D (k+1) (l+1),
        (z.2.filter (fun x => Disjoint (z.1 ∩ (z.2.erase x)) M)).card) =
      (G (k+1) l).card * (E.card-l) := by
    rw [← right]
    simp only [D, Finset.sum_product]
    rw [Finset.sum_comm]
    simp [Finset.inter_comm]
  have htot : (l+1) * ((G k (l+1)).card * (E.card-k)) ≤
      (k+1) * ((G (k+1) l).card * (E.card-l)) := by
    rw [← left, ← right', Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    rcases Finset.mem_product.mp hz with ⟨h1,h2⟩
    exact qpoint z.1 z.2 M k l (Finset.mem_powersetCard.mp h1).2
      (Finset.mem_powersetCard.mp h2).2 hl
  have choiceK : E.card.choose (k+1) * (k+1) = E.card.choose k * (E.card-k) :=
    Nat.choose_succ_right_eq _ _
  have choiceL : E.card.choose (l+1) * (l+1) = E.card.choose l * (E.card-l) :=
    Nat.choose_succ_right_eq _ _
  have hcross : (G k (l+1)).card * (D (k+1) l).card ≤
      (G (k+1) l).card * (D k (l+1)).card := by
    rw [cardD,cardD]
    apply Nat.le_of_mul_le_mul_right (c := (k+1)*(l+1)) _ (by positivity)
    calc
      (G k (l+1)).card * (E.card.choose (k+1) * E.card.choose l) * ((k+1)*(l+1)) =
          ((l+1) * ((G k (l+1)).card * (E.card-k))) *
            (E.card.choose k * E.card.choose l) := by
              rw [show (G k (l+1)).card * (E.card.choose (k+1) * E.card.choose l) * ((k+1)*(l+1)) =
                (E.card.choose (k+1) * (k+1))*((G k (l+1)).card * E.card.choose l * (l+1)) by ring, choiceK]
              ring
      _ ≤ ((k+1) * ((G (k+1) l).card * (E.card-l))) *
            (E.card.choose k * E.card.choose l) := Nat.mul_le_mul_right _ htot
      _ = (G (k+1) l).card * (E.card.choose k * E.card.choose (l+1)) * ((k+1)*(l+1)) := by
              rw [show (G (k+1) l).card * (E.card.choose k * E.card.choose (l+1)) * ((k+1)*(l+1)) =
                (E.card.choose (l+1) * (l+1))*((G (k+1) l).card * E.card.choose k * (k+1)) by ring, choiceL]
              ring
  have posD (a b : ℕ) (ha : a ≤ E.card) (hb : b ≤ E.card) :
    (0 : ℚ) < (D a b).card := by
    exact_mod_cast (show 0 < (D a b).card by
      rw [cardD]
      exact Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb))
  change (↑(G k (l+1)).card : ℚ) / ↑(D k (l+1)).card ≤
    (↑(G (k+1) l).card : ℚ) / ↑(D (k+1) l).card
  apply (div_le_div_iff₀ (posD k (l+1) (by omega) (by omega))
    (posD (k+1) l (by omega) (by omega))).2
  exact_mod_cast hcross
