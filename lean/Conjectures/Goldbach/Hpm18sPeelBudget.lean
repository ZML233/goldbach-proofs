import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
theorem Conjectures.Goldbach.Hpm18sPeelBudget :
by
  classical
  exact
    ∀ (I : Finset ℕ) (U : ℕ → Finset ℕ) (c : ℕ → ℕ) (k : ℕ),
    (∀ i ∈ I, i < k →
      ((U i).filter (fun e => ∃ j ∈ I, i < j ∧ e ∈ U j)).card ≤ 1) →
    let useCount := fun (W : Finset ℕ) (e : ℕ) => (W.filter (fun j => e ∈ U j)).card
    let ok := fun W : Finset ℕ => W ⊆ I ∧ ∀ e, useCount W e ≤ c e
    ∀ G : Finset ℕ, G ⊆ I.filter (fun i => i < k) →
    (∀ i ∈ I, i < k → (i ∈ G ↔ ∀ e ∈ U i, useCount (G.filter (fun j => j < i)) e < c e)) →
    ∃ W : Finset ℕ, ok W ∧ W.filter (fun i => i < k) = G ∧
      ∀ B : Finset ℕ, ok B → B.card ≤ W.card
:= by
  classical
  intro I U c k hone useCount ok G hGI hG
  let F := I.powerset.filter ok
  have memF (B : Finset ℕ) : B ∈ F ↔ ok B := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1,h⟩⟩
  have ok0 : ok ∅ := ⟨by simp, by simp [useCount]⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅,(memF _).mpr ok0⟩
  let H := F.filter (fun B => B.card = M.card)
  let weight (B : Finset ℕ) := ∑ i ∈ B, i
  have memH (B : Finset ℕ) : B ∈ H ↔ ok B ∧ B.card = M.card := by simp [H, memF]
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image H weight ⟨M,(memH _).mpr ⟨(memF _).mp hM,rfl⟩⟩
  obtain ⟨hw,hcard⟩ := (memH _).mp hW
  refine ⟨W,hw,?_,fun B hb => (hmax B ((memF B).mpr hb)).trans_eq hcard.symm⟩
  by_contra hneq
  let bad (i : ℕ) := i < k ∧ ¬ (i ∈ W ↔ i ∈ G)
  have ex : ∃ i, bad i := by
    by_contra! h
    apply hneq
    ext i
    by_cases hi : i < k
    · simpa [hi] using (show i ∈ W ↔ i ∈ G from by have := h i; simp [bad,hi] at this; exact this)
    · have hg : i ∉ G := fun hgi => hi (Finset.mem_filter.mp (hGI hgi)).2
      simp [hi,hg]
  let i := Nat.find ex
  obtain ⟨hik, hdiff⟩ := (show bad i from Nat.find_spec ex)
  have pre : W.filter (fun j => j < i) = G.filter (fun j => j < i) := by
    ext j
    by_cases hj : j < i
    · have h := Nat.find_min ex hj
      have hjk : j < k := hj.trans hik
      simpa [bad,hjk,hj] using h
    · simp [hj]
  have mono (A B : Finset ℕ) (h : A ⊆ B) (e : ℕ) : useCount A e ≤ useCount B e :=
    Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
      ⟨h (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)
  have countIns (i : ℕ) (B : Finset ℕ) (hin : i ∉ B) (e : ℕ) :
      useCount (insert i B) e = useCount B e + (if e ∈ U i then 1 else 0) := by
    dsimp [useCount]
    rw [Finset.filter_insert]
    by_cases he : e ∈ U i
    · simp [he, Finset.card_insert_of_notMem (show i ∉ B.filter (fun t => e ∈ U t) by simp [hin])]
    · simp [he]
  by_cases hiW : i ∈ W
  · have hiG : i ∉ G := fun hh => hdiff (iff_of_true hiW hh)
    have hfull := mt (hG i (hw.1 hiW) hik).mpr hiG
    push Not at hfull
    obtain ⟨e,he,hfull⟩ := hfull
    have hmon := mono (insert i (W.filter (fun j => j < i))) W
      (Finset.insert_subset hiW (Finset.filter_subset _ _)) e
    rw [countIns i _ (by simp),ite_eq_left he,pre] at hmon
    have hc := hw.2 e
    omega
  · have hiG : i ∈ G := by by_contra h; exact hdiff (iff_of_false hiW h)
    have hiI := (Finset.mem_filter.mp (hGI hiG)).1
    have hroom (e : ℕ) (he : e ∈ U i) : useCount (W.filter (fun j => j < i)) e < c e := by
      rw [pre]; exact (hG i hiI hik).mp hiG e he
    have later (e : ℕ) (he : e ∈ U i) (heq : useCount W e = c e) :
        ∃ j ∈ W, i < j ∧ e ∈ U j := by
      by_contra! hh
      have hsub : W.filter (fun t => e ∈ U t) ⊆
          (W.filter (fun t => t < i)).filter (fun t => e ∈ U t) := by
        intro j hj
        obtain ⟨hjW,hje⟩ := Finset.mem_filter.mp hj
        have hne : j ≠ i := fun eq => hiW (eq ▸ hjW)
        have hle : ¬ i < j := fun hjlt => hh j hjW hjlt hje
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjW,by omega⟩,hje⟩
      have hle := Finset.card_le_card hsub
      have hlt := hroom e he
      dsimp [useCount] at hlt heq
      omega
    by_cases hsat : ∃ e ∈ U i, useCount W e = c e
    · obtain ⟨e,he,heq⟩ := hsat
      obtain ⟨j,hjW,hij,hje⟩ := later e he heq
      let B := W.erase j
      have hBW : B ⊆ W := Finset.erase_subset _ _
      have hiB : i ∉ B := fun hh => hiW (hBW hh)
      have hb : ok (insert i B) := by
        refine ⟨Finset.insert_subset hiI (hBW.trans hw.1),?_⟩
        intro f
        rw [countIns i B hiB]
        have hm := (mono B W hBW f).trans (hw.2 f)
        by_cases hf : f ∈ U i
        · rw [ite_eq_left hf]
          by_contra! h
          have hfW := mono B W hBW f
          have hsat' : useCount W f = c f := by have := hw.2 f; omega
          obtain ⟨t,htW,hit,htf⟩ := later f hf hsat'
          have hfe : f = e := (Finset.card_le_one_iff.mp (hone i hiI hik))
            (Finset.mem_filter.mpr ⟨hf,⟨t,hw.1 htW,hit,htf⟩⟩)
            (Finset.mem_filter.mpr ⟨he,⟨j,hw.1 hjW,hij,hje⟩⟩)
          subst f
          have hEq : insert j B = W := Finset.insert_erase hjW
          have hjB : j ∉ B := Finset.notMem_erase _ _
          have hadd := countIns j B hjB e
          rw [hEq,ite_eq_left hje] at hadd
          omega
        · simpa [hf] using hm
      have hBcard : (insert i B).card = M.card := by
        rw [Finset.card_insert_of_notMem hiB, show B.card = W.card-1 from Finset.card_erase_of_mem hjW]
        have := Finset.card_pos.mpr ⟨j,hjW⟩
        omega
      have hwmin := hmin _ ((memH _).mpr ⟨hb,hBcard⟩)
      have hbweight : weight (insert i B) = i + weight B := Finset.sum_insert hiB
      have hwweight : weight B + j = weight W := Finset.sum_erase_add _ _ hjW
      omega
    · have hb : ok (insert i W) := by
        refine ⟨Finset.insert_subset hiI hw.1,?_⟩
        intro e
        rw [countIns i W hiW]
        have h := hw.2 e
        by_cases he : e ∈ U i
        · have hne : useCount W e ≠ c e := fun eq => hsat ⟨e,he,eq⟩
          simp only [ite_eq_left he]
          omega
        · simpa [he] using h
      have hc := hmax _ ((memF _).mpr hb)
      rw [Finset.card_insert_of_notMem hiW] at hc
      omega
