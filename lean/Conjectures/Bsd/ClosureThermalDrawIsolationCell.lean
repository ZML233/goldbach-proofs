import Mathlib

theorem Conjectures.Bsd.ClosureThermalDrawIsolationCell : (by classical exact ∀ {L : Type} [Lattice L] [BoundedOrder L] {ι : Type} [Fintype ι] (color : ι → NonemptyInterval L → ℝ), (∀ i (I : NonemptyInterval L), 0 ≤ color i I) → (∀ i (I : NonemptyInterval L) {x : L} (h : x ∈ I), color i ⟨(I.fst, x), h.1⟩ + color i ⟨(x, I.snd), h.2⟩ = color i I) → ∀ (cost : NonemptyInterval L → ℝ), (∀ I : NonemptyInterval L, 0 ≤ cost I) → (∀ (I : NonemptyInterval L) {x : L} (h : x ∈ I), cost ⟨(I.fst, x), h.1⟩ + cost ⟨(x, I.snd), h.2⟩ ≤ cost I) → cost ⟨(⊥, ⊤), bot_le⟩ ≤ 1 → (∑ i, color i ⟨(⊥, ⊤), bot_le⟩) = 1 → ∀ {e : ℝ}, 0 < e → e ≤ 1 → ∃ I : NonemptyInterval L, 0 < (∑ i, color i I) ∧ cost I ≤ 3 * (∑ i, color i I) ∧ ∀ J : NonemptyInterval L, J ≤ I → ∀ i, (color i I / (∑ k, color k I)) * (∑ k, color k J) ≤ color i J + e * (∑ k, color k I)) := by
  classical
  intro L lat bl ι fi c hc ha d hd hb htop hsum e he he1
  let m := fun I => ∑ i, c i I
  have hm (I) : 0 ≤ m I := Finset.sum_nonneg fun i _ => hc i I
  have ci (i) (I) : c i I ≤ m I :=
    Finset.single_le_sum (f := fun j => c j I) (fun j _ => hc j I) (Finset.mem_univ i)
  let u := fun I i => c i I / m I
  let v := fun I => ∑ i, u I i * c i I
  have hv (I) : v I ≤ m I := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_left (hc i I)
    rcases (hm I).eq_or_lt with h|h
    · simp [u,← h]
    exact (div_le_iff₀ h).mpr (by simpa using ci i I)
  let T : NonemptyInterval L := ⟨(⊥,⊤),bot_le⟩
  have mt : m T = 1 := hsum
  let F := fun I => (v I - d I) / m I
  let A := F '' {I | 0 < m I}
  have ba : BddAbove A := by
    refine ⟨1,?_⟩
    rintro _ ⟨I,hI,rfl⟩
    exact (div_le_iff₀ hI).mpr (by linarith [hv I,hd I])
  have ft : F T ∈ A := ⟨T,show 0 < m T by rw [mt];norm_num,rfl⟩
  let M := sSup A
  have low : -1 ≤ M := by
    have vt : 0 ≤ v T := Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hc i T) (hm T)) (hc i T)
    apply le_trans _ (le_csSup ba ft)
    unfold F
    rw [mt,div_one]
    change d T ≤ 1 at htop
    linarith
  obtain ⟨_,⟨I,hI,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem ft)
    (show M - e^2 < sSup A by unfold M; nlinarith)
  change 0 < m I at hI
  have near := (lt_div_iff₀ hI).mp hi
  have small : d I ≤ 3*m I := by
    have h1 : -2 ≤ M - e^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h1 hI.le,hv I]
  refine ⟨I,hI,small,?_⟩
  let b := fun J i => 2*u I i*c i J - (u I i)^2*m J
  let gap := fun J => M*m J + d J - ∑ i, b J i
  have uq (J) (i) : u J i * m J = c i J := by
    rcases (hm J).eq_or_lt with h|h
    · have hz : c i J = 0 := by linarith [hc i J,ci i J]
      rw [← h,mul_zero,hz]
    exact div_mul_cancel₀ _ h.ne'
  have diff (J) (i) : (u J i-u I i)^2*m J = u J i*c i J - b J i := by
    unfold b
    rw [← uq J i]
    ring
  have upper (J) : v J ≤ M*m J + d J := by
    rcases (hm J).eq_or_lt with h|h
    · rw [← h,mul_zero,zero_add]
      linarith [hv J,hd J]
    have hj : F J ≤ M := le_csSup ba (show F J ∈ A from ⟨J,h,rfl⟩)
    linarith [(div_le_iff₀ h).mp hj]
  have dg (J) : (∑ i, (u J i-u I i)^2*m J) ≤ gap J := by
    simp_rw [diff]
    rw [Finset.sum_sub_distrib]
    unfold gap; exact sub_le_sub (upper J) le_rfl
  have ng (J) : 0 ≤ gap J :=
    le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hm J)) (dg J)
  have split (K : NonemptyInterval L) (x : L) (h : x ∈ K) :
      let U : NonemptyInterval L := ⟨(K.fst,x),h.1⟩
      let V : NonemptyInterval L := ⟨(x,K.snd),h.2⟩
      gap U + gap V ≤ gap K ∧ m U + m V = m K := by
    intro U V
    have ma : m U + m V = m K := by
      unfold m
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => ha i K h
    have ba' : (∑ i,b U i) + ∑ i,b V i = ∑ i,b K i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hh : c i U + c i V = c i K := ha i K h
      unfold b
      rw [← hh,← ma]
      ring
    have db : d U + d V ≤ d K := hb K h
    refine ⟨?_,ma⟩
    unfold gap
    rw [← ba',← ma]
    linarith
  have gi : gap I < e^2*m I := by
    have eq : (∑ i,b I i) = v I := by
      apply Finset.sum_congr rfl
      intro i _
      have eqi := diff I i; simpa using (sub_eq_zero.mp (by simpa using eqi.symm : u I i * c i I - b I i = 0)).symm
    unfold gap
    rw [eq]
    linarith
  intro J hj i
  have l : I.fst ≤ J.fst := hj.1
  have r : J.snd ≤ I.snd := hj.2
  let K : NonemptyInterval L := ⟨(J.fst,I.snd),J.fst_le_snd.trans r⟩
  have h1 := split I J.fst ⟨l,J.fst_le_snd.trans r⟩
  have h2 := split K J.snd ⟨J.fst_le_snd,r⟩
  let U : NonemptyInterval L := ⟨(I.fst,J.fst),l⟩
  let V : NonemptyInterval L := ⟨(J.snd,I.snd),r⟩
  change gap U + gap K ≤ gap I ∧ m U + m K = m I at h1
  change gap J + gap V ≤ gap K ∧ m J + m V = m K at h2
  have gj : gap J ≤ gap I := by linarith [ng U,ng V]
  have mj : m J ≤ m I := by linarith [hm U,hm V]
  have one : (u J i-u I i)^2*m J ≤ gap J :=
    le_trans (Finset.single_le_sum (f := fun k => (u J k-u I k)^2*m J)
      (fun k _ => mul_nonneg (sq_nonneg _) (hm J)) (Finset.mem_univ i)) (dg J)
  change u I i * m J ≤ c i J + e * m I
  rw [← uq J i]
  apply le_of_mul_le_mul_left _ (show 0 < 2*e by positivity)
  linarith only [mul_nonneg (sq_nonneg (u J i-u I i+e)) (hm J),
    mul_le_mul_of_nonneg_left mj (sq_nonneg e),one,gj,gi]
