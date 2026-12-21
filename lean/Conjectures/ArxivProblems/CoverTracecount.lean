import Mathlib

theorem Conjectures.ArxivProblems.CoverTracecount : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (H : Finset (Finset (Fin n))) (B k : ℕ), 1 ≤ B → 2 ≤ k →
let tr := fun (A : Finset (Fin n)) (j : ℕ) => ((H.image (fun E => E ∩ A)).filter (fun E => E.card = j)).card
(∀ A, tr A 2 ≤ B * A.card) →
∀ A, tr A k ≤ A.card * (8 * k * B)^(k-1)) := by
  classical
  intro n H B k hB hk tr h
  let L (A : Finset (Fin n)) (j : ℕ) :=
    (H.image (fun E => E ∩ A)).filter (fun E => E.card = j)
  have eqL (X : Finset (Fin n)) (j : ℕ) : tr X j = (L X j).card := by
    unfold tr L
    apply congrArg Finset.card
    apply Finset.ext
    intro T
    simp only [Finset.mem_filter, Finset.mem_image]
    apply and_congr_left
    intro _
    apply exists_congr
    intro E
    apply and_congr_right
    intro _
    suffices ∀ U V : Finset (Fin n), (∀ x, x ∈ U ↔ x ∈ V) → (U = T ↔ V = T) by
      apply this
      intro x
      simp only [Finset.mem_inter]
    intro U V hh
    rw [Finset.ext hh]
  let P (A : Finset (Fin n)) := (L A k).biUnion (fun T => T.powersetCard 2)
  let d := 2*k
  have hd : 0 < d := by unfold d; omega
  let z : Fin d := ⟨0,hd⟩
  let C := (Finset.univ : Finset (Fin n → Fin d))
  let Z (T : Finset (Fin n)) := C.filter (fun f => ∀ x ∈ T, f x = z)
  have count (T : Finset (Fin n)) : d^T.card * (Z T).card = d^n := by
    let t (x : Fin n) : Finset (Fin d) := if x ∈ T then {z} else Finset.univ
    have he : Z T = Fintype.piFinset t := by
      ext f
      simp only [Z, C, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hf x
        by_cases hx : x ∈ T
        · simp [t, hx, hf x hx]
        · simp [t, hx]
      · intro hf x hx
        simpa [t, hx] using hf x
    rw [he, Fintype.card_piFinset]
    have ht (x : Fin n) : (t x).card = if x ∈ T then 1 else d := by
      by_cases hx : x ∈ T <;> simp [t,hx]
    simp only [ht]
    rw [Finset.prod_ite (fun _ => (1:ℕ)) (fun _ => d), ← Finset.sdiff_eq_filter]
    simp only [Finset.prod_const, one_pow, one_mul, Finset.card_sdiff_of_subset
      (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    rw [← pow_add, Nat.add_sub_of_le (by simpa using Finset.card_le_univ T)]
  have swap (X : Finset (Finset (Fin n))) (R : (Fin n → Fin d) → Finset (Finset (Fin n))) :
      (∑ T ∈ X, (C.filter (fun f => T ∈ R f)).card) =
      ∑ f ∈ C, (X.filter (fun T => T ∈ R f)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have sparse (A : Finset (Fin n)) : (P A).card ≤ 4*k*B*A.card := by
    let W (f : Fin n → Fin d) := A.filter (fun x => f x = z)
    have wc : d * (∑ f ∈ C, (W f).card) = A.card * d^n := by
      have eq : (∑ f ∈ C, (W f).card) = ∑ x ∈ A, (Z {x}).card := by
        simp only [W,Z,Finset.card_filter,Finset.mem_singleton,forall_eq]
        rw [Finset.sum_comm]
      rw [eq, Finset.mul_sum]
      calc
        _ = ∑ _x ∈ A, d^n := Finset.sum_congr rfl (fun x _ => by simpa using count {x})
        _ = _ := by simp
    let R (f : Fin n → Fin d) := L (W f) 2
    have clean (T : Finset (Fin n)) (hT : T ∈ P A) :
        k*d^n ≤ d^3 * (C.filter (fun f => T ∈ R f)).card := by
      obtain ⟨E,hE,hTE⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨hs,ht⟩ := Finset.mem_powersetCard.mp hTE
      obtain ⟨he,hkE⟩ := Finset.mem_filter.mp hE
      obtain ⟨D,hD,hDA⟩ := Finset.mem_image.mp he
      have inc : Z T ⊆ C.filter (fun f => T ∈ R f) ∪
          (E \ T).biUnion (fun x => Z (insert x T)) := by
        intro f hf
        have hft := (Finset.mem_filter.mp hf).2
        by_cases hb : ∃ x ∈ E \ T, f x = z
        · obtain ⟨x,hx,hfx⟩ := hb
          exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
            ⟨x,hx,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl|hy
              · exact hfx
              · exact hft y hy⟩⟩))
        · apply Finset.mem_union.mpr
          left
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D,hD,?_⟩,ht⟩⟩
          ext x
          simp only [W, Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨hx,ha,hz⟩
            by_contra hnt
            exact hb ⟨x,Finset.mem_sdiff.mpr ⟨hDA ▸ Finset.mem_inter.mpr ⟨hx,ha⟩,hnt⟩,hz⟩
          · intro hx
            have hy : x ∈ D ∩ A := hDA.symm ▸ hs hx
            exact ⟨(Finset.mem_inter.mp hy).1,(Finset.mem_inter.mp hy).2,hft x hx⟩
      have loss : d^3 * ((E \ T).biUnion (fun x => Z (insert x T))).card ≤ k*d^n := by
        refine (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans ?_
        rw [Finset.mul_sum]
        calc
          _ = ∑ _x ∈ E \ T, d^n := by
            apply Finset.sum_congr rfl
            intro x hx
            simpa [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, ht] using count (insert x T)
          _ ≤ _ := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hkE.le)
      have tot := Nat.mul_le_mul_left (d^3) ((Finset.card_le_card inc).trans
        (Finset.card_union_le _ _))
      have eq : d^3 * (Z T).card = 2*(k*d^n) := by
        have ct := count T
        rw [ht] at ct
        calc
          _ = d*(d^2*(Z T).card) := by ring
          _ = _ := by rw [ct]; unfold d; ring
      rw [eq, Nat.mul_add] at tot
      omega
    have big := Finset.sum_le_sum clean
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, swap (P A) R] at big
    have small : (∑ f ∈ C, ((P A).filter (fun T => T ∈ R f)).card) ≤
        B * ∑ f ∈ C, (W f).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f _ =>
        (Finset.card_le_card (show (P A).filter (fun T => T ∈ R f) ⊆ R f from
          fun _ ht => (Finset.mem_filter.mp ht).2)).trans ((eqL (W f) 2).symm.le.trans (h (W f)))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*d^n by positivity)
    refine big.trans ((Nat.mul_le_mul_left _ small).trans ?_)
    calc
      _ = d^2 * B * (d * ∑ f ∈ C, (W f).card) := by ring
      _ ≤ 4*k*B*A.card * (k*d^n) := by rw [wc]; unfold d; exact le_of_eq (by ring)
  intro A
  rw [eqL]
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · let I (x : Fin n) := (P A).filter (fun T => x ∈ T)
      have low : ∃ x ∈ A, (I x).card ≤ 8*k*B := by
        by_contra! hbad
        have hl := Finset.sum_lt_sum_of_nonempty ha hbad
        simp only [I, Finset.card_filter] at hl
        rw [Finset.sum_comm (s := A) (t := P A)] at hl
        have hu : (∑ T ∈ P A, ∑ x ∈ A, if x ∈ T then 1 else 0 : ℕ) ≤
            ∑ _T ∈ P A, (2:ℕ) := by
          apply Finset.sum_le_sum
          intro T hT
          obtain ⟨E,_,ht⟩ := Finset.mem_biUnion.mp hT
          rw [← Finset.card_filter]
          exact (Finset.card_le_card (show A.filter (fun x => x ∈ T) ⊆ T from
            fun _ hx => (Finset.mem_filter.mp hx).2)).trans (Finset.mem_powersetCard.mp ht).2.le
        have hh := hl.trans_le hu
        simp only [Finset.sum_const,smul_eq_mul] at hh
        have hs := Nat.mul_le_mul_right 2 (sparse A)
        nlinarith
      obtain ⟨x,hx,hdx⟩ := low
      let N := (I x).biUnion (fun T => T.erase x)
      have hn : N.card ≤ 8*k*B := by
        refine (Finset.card_biUnion_le (s := I x) (t := fun T => T.erase x)).trans ?_
        calc
          _ = ∑ _T ∈ I x, (1:ℕ) := by
            apply Finset.sum_congr rfl
            intro T hT
            obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hT
            obtain ⟨E,_,he⟩ := Finset.mem_biUnion.mp hp
            rw [Finset.card_erase_of_mem ht, (Finset.mem_powersetCard.mp he).2]
          _ ≤ _ := by simpa using hdx
      have incl : L A k ⊆ L (A.erase x) k ∪
          (N.powersetCard (k-1)).image (fun T => insert x T) := by
        intro T hT
        obtain ⟨he,ht⟩ := Finset.mem_filter.mp hT
        apply Finset.mem_union.mpr
        by_cases hxt : x ∈ T
        · right
          refine Finset.mem_image.mpr ⟨T.erase x, Finset.mem_powersetCard.mpr
            ⟨?_,by rw [Finset.card_erase_of_mem hxt,ht]⟩, Finset.insert_erase hxt⟩
          intro y hy
          obtain ⟨hne,hyt⟩ := Finset.mem_erase.mp hy
          refine Finset.mem_biUnion.mpr ⟨{y,x},Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩,by simp⟩,
            Finset.mem_erase.mpr ⟨hne,by simp⟩⟩
          · intro u hu
            simp only [Finset.mem_insert,Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact hyt
            · exact hxt
          · simp [hne]
        · left
          obtain ⟨E,hE,hEA⟩ := Finset.mem_image.mp he
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨E,hE,?_⟩,ht⟩
          ext y
          by_cases hy : y = x
          · subst y; simp [hxt]
          · rw [← hEA]; simp [hy]
      have hi := ih (A.erase x) (Finset.erase_ssubset hx)
      have bound : ((N.powersetCard (k-1)).image (fun T => insert x T)).card ≤
          (8*k*B)^(k-1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _)
      refine (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add hi bound).trans ?_))
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Finset.card_erase_add_one hx]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
      have he : L ∅ k = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro T ht
        obtain ⟨ht,hk'⟩ := Finset.mem_filter.mp ht
        obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp ht
        simp at hk'
        omega
      simp [he]
