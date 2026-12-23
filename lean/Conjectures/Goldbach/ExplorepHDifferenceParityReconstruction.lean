import Mathlib

theorem Conjectures.Goldbach.ExplorepHDifferenceParityReconstruction : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let R := (Finset.range N).filter (fun x => 3 < x ∧ x+3 < N ∧ x.Prime ∧ (N-x).Prime)
    let U := (Finset.Ico 1 N).filter (fun d => Odd (R.filter (fun x => x+d ∈ R)).card)
    U.image (fun d => (N-d)/2) = R.filter (fun x => 2*x < N)) := by
  classical
  intro N h4 hEven
  dsimp only
  set R : Finset ℕ := (Finset.range N).filter (fun x => 3 < x ∧ x+3 < N ∧ x.Prime ∧ (N-x).Prime) with hR
  have memR : ∀ z : ℕ, z ∈ R ↔ 3 < z ∧ z+3 < N ∧ z.Prime ∧ (N-z).Prime := by
    intro z
    rw [hR]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h3, h3N, hp, hnp⟩
      exact ⟨h3, h3N, hp, hnp⟩
    · rintro ⟨h3, h3N, hp, hnp⟩
      exact ⟨by omega, h3, h3N, hp, hnp⟩
  have hRsymm : ∀ z ∈ R, N-z ∈ R := by
    intro z hz
    rw [memR] at hz ⊢
    rcases hz with ⟨h3, h3N, hp, hnp⟩
    refine ⟨by omega, by omega, hnp, ?_⟩
    have hEq : N - (N - z) = z := by omega
    rwa [hEq]
  set U : Finset ℕ := (Finset.Ico 1 N).filter (fun d => Odd (R.filter (fun x => x+d ∈ R)).card) with hU
  have parity : ∀ d : ℕ, d < N →
      (Odd ((R.filter (fun x => x+d ∈ R)).card) ↔
        ∃ x ∈ R, x+d ∈ R ∧ 2*x+d = N) := by
    intro d hdN
    set F : Finset ℕ := R.filter (fun x => x+d ∈ R) with hF
    have memF : ∀ x : ℕ, x ∈ F ↔ x ∈ R ∧ x+d ∈ R := by
      intro x
      rw [hF]
      simp only [Finset.mem_filter]
    let g : ℕ → ℕ := fun x => N - d - x
    let P : ℕ → Prop := fun x => 2*x+d = N
    have hxdN : ∀ x ∈ F, x+d < N := by
      intro x hx
      have hxdR : x+d ∈ R := ((memF x).mp hx).2
      have := (memR (x+d)).mp hxdR
      omega
    have hgF : ∀ x ∈ F, g x ∈ F := by
      intro x hxF
      have hx := (memF x).mp hxF
      have hxN := hxdN x hxF
      apply (memF (g x)).mpr
      constructor
      · have h1 : N - (x+d) ∈ R := hRsymm (x+d) hx.2
        have hEq : g x = N - (x+d) := by dsimp [g]; omega
        rwa [hEq]
      · have h1 : N - x ∈ R := hRsymm x hx.1
        have hEq : g x + d = N - x := by dsimp [g]; omega
        rwa [hEq]
    have hg_inv : ∀ x ∈ F, g (g x) = x := by
      intro x hxF
      have hxd := hxdN x hxF
      dsimp [g]
      omega
    have hfix : ∀ x ∈ F, g x = x ↔ P x := by
      intro x hxF
      have hxd := hxdN x hxF
      dsimp [g, P]
      omega
    have hsumNon : ∑ x ∈ F.filter (fun x => ¬ P x), (1 : ZMod 2) = 0 := by
      apply Finset.sum_involution (f := fun _ : ℕ => (1 : ZMod 2))
        (g := fun x _ => N - d - x)
      · intro x hx
        exact ZMod.natCast_self 2
      · intro x hx hne
        simp only [Finset.mem_filter] at hx
        intro hEq
        exact hx.2 ((hfix x hx.1).mp hEq)
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        refine ⟨hgF x hx.1, ?_⟩
        intro hPg
        have hPx : P x := by
          dsimp [P, g] at hPg ⊢
          omega
        exact hx.2 hPx
      · intro x hx
        simp only [Finset.mem_filter] at hx
        have hxd := hxdN x hx.1
        change N - d - (N - d - x) = x
        omega
    have hsumF : ∑ x ∈ F, (1 : ZMod 2) = ((F.filter P).card : ZMod 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not F P (fun _ : ℕ => (1 : ZMod 2))]
      rw [hsumNon, add_zero]
      simp
    have hcardSum : (F.card : ZMod 2) = ∑ x ∈ F, (1 : ZMod 2) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      simp
    have hcastSum : (F.card : ZMod 2) = ((F.filter P).card : ZMod 2) :=
      hcardSum.trans hsumF
    have hcardLe : (F.filter P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      dsimp [P] at hx hy
      omega
    constructor
    · intro hOdd
      have hcast : ((F.filter P).card : ZMod 2) = 1 := by
        rw [← hcastSum]
        exact ZMod.natCast_eq_one_iff_odd.mpr hOdd
      have hne : (F.filter P).card ≠ 0 := by
        intro hzero
        rw [hzero] at hcast
        norm_num at hcast
      have hEq : (F.filter P).card = 1 := by omega
      rw [Finset.card_eq_one] at hEq
      obtain ⟨z, hz⟩ := hEq
      have hzmem : z ∈ F.filter P := by rw [hz]; simp
      have hz' := Finset.mem_filter.mp hzmem
      dsimp [P] at hz'
      rcases (memF z).mp hz'.1 with ⟨hzR, hzdR⟩
      exact ⟨z, hzR, hzdR, hz'.2⟩
    · rintro ⟨z, hzR, hzdR, hzP⟩
      have hzF : z ∈ F := (memF z).mpr ⟨hzR, hzdR⟩
      have hzPf : P z := hzP
      have hzmem : z ∈ F.filter P := Finset.mem_filter.mpr ⟨hzF, hzPf⟩
      have hpos : 0 < (F.filter P).card := Finset.card_pos.mpr ⟨z, hzmem⟩
      have hEq : (F.filter P).card = 1 := by omega
      have hcast : (F.card : ZMod 2) = 1 := by
        rw [hcastSum]
        simp [hEq]
      exact ZMod.natCast_eq_one_iff_odd.mp hcast
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨d, hdU, hxd⟩ := hx
    rw [hU] at hdU
    simp only [Finset.mem_filter, Finset.mem_Ico] at hdU
    rcases hdU with ⟨⟨hd1, hdN⟩, hOdd⟩
    have hpar := (parity d hdN).mp hOdd
    rcases hpar with ⟨z, hzR, hzdR, hzN⟩
    have hz2 : 2*z < N := by
      have hlt : z+d < N := by
        have := (memR (z+d)).mp hzdR
        omega
      omega
    have hdiv : (N-d)/2 = z := by
      have hNd : N-d = 2*z := by omega
      rw [hNd]
      omega
    rw [← hxd, hdiv]
    exact Finset.mem_filter.mpr ⟨hzR, hz2⟩
  · intro hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxR, hx2⟩
    have hx3 : 3 < x := ((memR x).mp hxR).1
    let d : ℕ := N - 2*x
    have hd0 : 0 < d := by dsimp [d]; omega
    have hdN : d < N := by dsimp [d]; omega
    have hd1 : 1 ≤ d := by omega
    have hxdR : x+d ∈ R := by
      have hEq : x+d = N-x := by dsimp [d]; omega
      rw [hEq]
      exact hRsymm x hxR
    have hxP : 2*x+d = N := by dsimp [d]; omega
    have hOdd : Odd ((R.filter (fun x => x+d ∈ R)).card) := by
      apply (parity d hdN).mpr
      exact ⟨x, hxR, hxdR, hxP⟩
    have hdU : d ∈ U := by
      rw [hU]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hd1, hdN⟩, hOdd⟩
    rw [Finset.mem_image]
    refine ⟨d, hdU, ?_⟩
    have hNd : N-d = 2*x := by dsimp [d]; omega
    rw [hNd]
    omega
