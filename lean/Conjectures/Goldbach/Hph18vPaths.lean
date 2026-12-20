import Mathlib

theorem Conjectures.Goldbach.Hph18vPaths : (by
  classical
  exact
    ∀ (n : ℕ) (w : ℕ → ℕ → ℤ),
    (∀ i < n, w i (i+1) ≤ 1 ∧ w (i+1) i ≤ 0) →
    let ok := fun p : ℕ → ℤ => p 0 = 0 ∧ ∀ i ≤ n, ∀ j ≤ n, p j - p i ≤ w i j

    (∃ p : ℕ → ℤ, ok p) → ∀ a ≤ n, ∃ p : ℕ → ℤ, ok p ∧ ∀ b ≤ n,
      (∀ y : ℕ → ℤ, ok y → y b - y a ≤ p b - p a) ∧
      ∃ k ≤ n, ∃ f : ℕ → ℕ, f 0 = a ∧ f k = b ∧ (∀ i ≤ k, f i ≤ n) ∧
        (∑ i ∈ Finset.range k, w (f i) (f (i+1))) = p b - p a) := by
  classical
  dsimp only
  intro n w _ hex a ha
  let ok := fun p : ℕ → ℤ => p 0 = 0 ∧ ∀ i ≤ n, ∀ j ≤ n, p j - p i ≤ w i j
  let V := Finset.range (n+1)
  have mem (i : ℕ) : i ∈ V ↔ i ≤ n := by simp only [V,Finset.mem_range,Nat.lt_succ_iff]
  let score := fun p : ℕ → ℤ => ∑ i ∈ V, (p i - p a)
  let P := fun c : ℤ => ∃ p, ok p ∧ score p = c
  have hb : ∃ c : ℤ, ∀ z : ℤ, P z → z ≤ c := by
    refine ⟨∑ i ∈ V, w a i, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact Finset.sum_le_sum fun i hi => hp.2 a ha i ((mem i).mp hi)
  obtain ⟨q,hq⟩ := hex
  obtain ⟨_,⟨p,hp,rfl⟩,hbest⟩ := Int.exists_greatest_of_bdd (P:=P) hb
    ⟨score q, q, hq, rfl⟩
  let path := fun (b t : ℕ) => ∃ k ≤ t, ∃ f : ℕ → ℕ, f 0 = a ∧ f k = b ∧
    (∀ i ≤ k, f i ≤ n) ∧ (∑ i ∈ Finset.range k, w (f i) (f (i+1))) = p b - p a
  let R := fun t => V.filter (fun b => path b t)
  have ma (t : ℕ) : a ∈ R t := by
    refine Finset.mem_filter.mpr ⟨(mem a).mpr ha,0,Nat.zero_le _,fun _ => a,
      rfl,rfl,fun _ _ => ha,?_⟩
    simp
  have mono {t t' : ℕ} (h : t ≤ t') : R t ⊆ R t' := by
    intro i hi
    obtain ⟨hiv,k,hk,f,hf⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiv,k,hk.trans h,f,hf⟩
  have step (t i j : ℕ) (hi : i ∈ R t) (hj : j ≤ n) (he : p j - p i = w i j) :
      j ∈ R (t+1) := by
    obtain ⟨_,k,hk,f,h0,hi',hf,hs⟩ := Finset.mem_filter.mp hi
    let g := fun l => if l ≤ k then f l else j
    have hg (l : ℕ) (hl : l ≤ k) : g l = f l := ite_eq_left hl
    have hgj : g (k+1) = j := ite_eq_right (by omega)
    refine Finset.mem_filter.mpr ⟨(mem j).mpr hj,k+1,by omega,g,
      (hg 0 (by omega)).trans h0,hgj,?_,?_⟩
    · intro l hl
      by_cases hlk : l ≤ k
      · rw [hg l hlk]; exact hf l hlk
      · rw [show l = k+1 by omega,hgj]; exact hj
    · have hsum : (∑ l ∈ Finset.range k, w (g l) (g (l+1))) =
          ∑ l ∈ Finset.range k, w (f l) (f (l+1)) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlt := Finset.mem_range.mp hl
        rw [hg l (by omega),hg (l+1) (by omega)]
      rw [Finset.sum_range_succ,hsum,hs,hgj,hg k le_rfl,hi']
      omega
  have grow (t b : ℕ) (hb : b ≤ n) (hmiss : b ∉ R t) : (R t).card < (R (t+1)).card := by
    by_contra! hle
    have same := Finset.eq_of_subset_of_card_le (mono (Nat.le_succ t)) hle
    let z := fun i => if i ∈ R t then p i else p i + 1
    let u := fun i => z i - z 0
    have hu : ok u := by
      refine ⟨sub_self _,?_⟩
      intro i hi j hj
      have h := hp.2 i hi j hj
      have ht : i ∈ R t → p j - p i = w i j → j ∈ R t := by
        intro hir e
        rw [same]
        exact step t i j hir hj e
      dsimp only [u,z]
      split_ifs <;> grind
    have lt : score p < score u := by
      have hza : z a = p a := ite_eq_left (ma t)
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨b,(mem b).mpr hb,?_⟩
      · dsimp only [u]
        rw [hza]
        have : p i ≤ z i := by unfold z; split <;> omega
        omega
      · have hzb : z b = p b + 1 := ite_eq_right hmiss
        dsimp only [u]
        rw [hza,hzb]
        omega
    exact lt.not_ge (hbest _ ⟨u,hu,rfl⟩)
  refine ⟨p,hp,?_⟩
  intro b hb'
  have hit : b ∈ R n := by
    by_contra hmiss
    have card (t : ℕ) (ht : t ≤ n) : t+1 ≤ (R t).card := by
      induction t with
      | zero => exact Finset.card_pos.mpr ⟨a,ma 0⟩
      | succ t ih =>
        have h := grow t b hb' (fun h => hmiss (mono (by omega : t ≤ n) h))
        have := ih (by omega)
        omega
    have hm := card n le_rfl
    have hl := Finset.card_lt_card (show R n ⊂ V from
      ⟨Finset.filter_subset _ _,fun h => hmiss (h ((mem b).mpr hb'))⟩)
    simp only [V,Finset.card_range] at hl
    omega
  have cert := (Finset.mem_filter.mp hit).2
  refine ⟨?_,cert⟩
  obtain ⟨k,hk,f,h0,hk',hf,hs⟩ := cert
  intro y hy
  have hsum (t : ℕ) (ht : t ≤ k) :
      y (f t) - y a ≤ ∑ i ∈ Finset.range t, w (f i) (f (i+1)) := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hy.2 (f t) (hf _ (by omega)) (f (t+1)) (hf _ ht)
      have := ih (by omega)
      omega
  simpa only [hk',hs] using hsum k le_rfl
