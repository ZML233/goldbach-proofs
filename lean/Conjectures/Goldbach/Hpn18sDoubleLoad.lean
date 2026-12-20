import Mathlib
import Conjectures.Goldbach.Konig1931BipartiteMatchingVertexCover

open scoped BigOperators
open Finset

private theorem loadAccount (V A B : Finset ℕ) (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (hA : A ⊆ V) (hB : B ⊆ V)
    (hz : ∀ x ∈ A, ∀ y ∈ B, f x y = 0)
    (hrow : ∀ x ∈ V, (∑ y ∈ V, f x y) ≤ w x)
    (hcol : ∀ y ∈ V, (∑ x ∈ V, f x y) ≤ w y) :
    let wt := fun s : Finset ℕ => ∑ i ∈ s, w i
    let total := ∑ x ∈ V, ∑ y ∈ V, f x y
    wt A + wt B + total ≤ 2*wt V ∧
      (wt A + wt B + total = 2*wt V ↔
        (∀ x ∈ V, x ∉ A → (∑ y ∈ V, f x y) = w x) ∧
        (∀ y ∈ V, y ∉ B → (∑ x ∈ V, f x y) = w y) ∧
        ∀ x ∈ V, ∀ y ∈ V, 0 < f x y → x ∈ A ∨ y ∈ B) := by
  classical
  dsimp only
  let X := V \ A
  let Y := V \ B
  let Row := fun x => ∑ y ∈ V, f x y
  let Col := fun y => ∑ x ∈ V, f x y
  let wt := fun s : Finset ℕ => ∑ i ∈ s, w i
  let tot := ∑ x ∈ V, Row x
  let cr := ∑ y ∈ Y, ∑ x ∈ X, f x y
  have hsplit (U : Finset ℕ) (hu : U ⊆ V) (g : ℕ → ℕ) :
      (∑ i ∈ U, g i)+(∑ i ∈ V \ U, g i) = ∑ i ∈ V, g i := by
    rw [add_comm, sum_sdiff hu]
  have hWA : wt A+wt X = wt V := hsplit A hA w
  have hWB : wt B+wt Y = wt V := hsplit B hB w
  have ht : (∑ x ∈ X, Row x)+(∑ y ∈ Y, Col y) = tot+cr := by
    have hR := hsplit A hA Row
    have hR' : (∑ x ∈ A, Row x) = ∑ y ∈ Y, ∑ x ∈ A, f x y := by
      calc
        _ = ∑ x ∈ A, ∑ y ∈ Y, f x y := by
          apply sum_congr rfl
          intro x hx
          have hb := hsplit B hB (f x)
          have h0 : ∑ y ∈ B, f x y = 0 := sum_eq_zero fun y hy => hz x hx y hy
          rw [h0, zero_add] at hb
          exact hb.symm
        _ = _ := sum_comm
    have hC : (∑ y ∈ Y, Col y) = (∑ y ∈ Y, ∑ x ∈ A, f x y)+cr := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => (hsplit A hA (fun x => f x y)).symm
    change (∑ x ∈ A, Row x)+(∑ x ∈ X, Row x) = tot at hR
    rw [hR'] at hR
    rw [hC]
    omega
  have hx (x : ℕ) (hx : x ∈ X) : Row x ≤ w x := hrow x (mem_sdiff.mp hx).1
  have hy (y : ℕ) (hy : y ∈ Y) : Col y ≤ w y := hcol y (mem_sdiff.mp hy).1
  have hX : (∑ x ∈ X, Row x) ≤ wt X := sum_le_sum hx
  have hY : (∑ y ∈ Y, Col y) ≤ wt Y := sum_le_sum hy
  change wt A + wt B + tot ≤ 2*wt V ∧
    (wt A + wt B + tot = 2*wt V ↔
      (∀ x ∈ V, x ∉ A → Row x = w x) ∧
      (∀ y ∈ V, y ∉ B → Col y = w y) ∧
      ∀ x ∈ V, ∀ y ∈ V, 0 < f x y → x ∈ A ∨ y ∈ B)
  refine ⟨by omega,?_⟩
  constructor
  · intro h
    have eqX : (∑ x ∈ X, Row x) = wt X := by omega
    have eqY : (∑ y ∈ Y, Col y) = wt Y := by omega
    have eqC : cr = 0 := by omega
    refine ⟨fun x hxV hxA => (sum_eq_sum_iff_of_le hx).mp eqX x (mem_sdiff.mpr ⟨hxV,hxA⟩),
      fun y hyV hyB => (sum_eq_sum_iff_of_le hy).mp eqY y (mem_sdiff.mpr ⟨hyV,hyB⟩),?_⟩
    intro x hxV y hyV hf
    by_contra hn
    have hxX : x ∈ X := mem_sdiff.mpr ⟨hxV,fun h => hn (Or.inl h)⟩
    have hyY : y ∈ Y := mem_sdiff.mpr ⟨hyV,fun h => hn (Or.inr h)⟩
    have hle := (single_le_sum (f := fun x => f x y) (fun _ _ => Nat.zero_le _) hxX).trans
      (single_le_sum (f := fun y => ∑ x ∈ X, f x y) (fun _ _ => Nat.zero_le _) hyY)
    change f x y ≤ cr at hle
    omega
  · rintro ⟨hxS,hyS,hcross⟩
    have eqX : (∑ x ∈ X, Row x) = wt X :=
      sum_congr rfl fun x h => hxS x (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have eqY : (∑ y ∈ Y, Col y) = wt Y :=
      sum_congr rfl fun y h => hyS y (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have eqC : cr = 0 := by
      apply sum_eq_zero
      intro y hy
      apply sum_eq_zero
      intro x hx
      by_contra hn
      rcases hcross x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 (Nat.pos_of_ne_zero hn) with h | h
      · exact (mem_sdiff.mp hx).2 h
      · exact (mem_sdiff.mp hy).2 h
    omega

private theorem loadClone (V : Finset ℕ) (w : ℕ → ℕ) :
    let U := V.sigma (fun x => range (w x))
    ∃ q : Fin U.card → ℕ, (∀ u, q u ∈ V) ∧
      ∀ x ∈ V, ((univ : Finset (Fin U.card)).filter (fun u => q u = x)).card = w x := by
  classical
  dsimp only
  let U := V.sigma (fun x => range (w x))
  let e := U.equivFin.symm
  let q : Fin U.card → ℕ := fun u => (e u).val.1
  refine ⟨q,fun u => (mem_sigma.mp (e u).prop).1,?_⟩
  intro x hx
  rw [← card_range (w x)]
  apply card_bij (fun u _ => (e u).val.2)
  · intro u hu
    have he := (mem_filter.mp hu).2
    have hh := (mem_sigma.mp (e u).prop).2
    change (e u).val.2 ∈ range (w (q u)) at hh
    rwa [he] at hh
  · intro u hu v hv h
    apply e.injective
    apply Subtype.ext
    exact Sigma.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) (heq_of_eq h)
  · intro j hj
    let c : U := ⟨⟨x,j⟩, mem_sigma.mpr ⟨hx,hj⟩⟩
    refine ⟨e.symm c,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change (e (e.symm c)).val.1 = x
      rw [Equiv.apply_symm_apply]
    · change (e (e.symm c)).val.2 = j
      rw [Equiv.apply_symm_apply]

theorem Conjectures.Goldbach.Hpn18sDoubleLoad : (by
  classical
  exact
    ∀ (V : Finset ℕ) (E : ℕ → ℕ → Prop) (w : ℕ → ℕ),
    (∀ x ∈ V, ∀ y ∈ V, E x y → E y x) →
    let wt := fun S : Finset ℕ => ∑ i ∈ S, w i
    let ok := fun L R : Finset ℕ => L ⊆ V ∧ R ⊆ V ∧ ∀ x ∈ L, ∀ y ∈ R, ¬ E x y

    let best := fun L R => ok L R ∧ ∀ A B, ok A B → wt A + wt B ≤ wt L + wt R
    ∃ (L R : Finset ℕ) (f : ℕ → ℕ → ℕ), best L R ∧
      (∀ x ∈ V, ∀ y ∈ V, ¬ E x y → f x y = 0) ∧
      (∀ x ∈ V, (∑ y ∈ V, f x y) ≤ w x ∧ (∑ y ∈ V, f y x) ≤ w x) ∧
      wt L + wt R + (∑ x ∈ V, ∑ y ∈ V, f x y) = 2 * wt V ∧
      ∀ A B, ok A B →
        (best A B ↔ ((∀ x ∈ V, x ∉ A → (∑ y ∈ V, f x y) = w x) ∧
          (∀ y ∈ V, y ∉ B → (∑ x ∈ V, f x y) = w y) ∧
          ∀ x ∈ V, ∀ y ∈ V, 0 < f x y → x ∈ A ∨ y ∈ B))) := by
  classical
  intro V E w _
  dsimp only
  let wt := fun s : Finset ℕ => ∑ x ∈ s, w x
  let ok := fun L R : Finset ℕ => L ⊆ V ∧ R ⊆ V ∧ ∀ x ∈ L, ∀ y ∈ R, ¬ E x y
  let best := fun L R : Finset ℕ => ok L R ∧ ∀ A B, ok A B → wt A+wt B ≤ wt L+wt R
  let U := V.sigma (fun x => range (w x))
  obtain ⟨q,hq,hqcard⟩ := loadClone V w
  obtain ⟨M,S,T,hM,huniq,hcover,hMC⟩ :=
    Conjectures.Goldbach.Konig1931BipartiteMatchingVertexCover U.card U.card (fun u v => E (q u) (q v))
  let L := V.filter (fun x => ∃ u, q u = x ∧ u ∉ S)
  let R := V.filter (fun y => ∃ v, q v = y ∧ v ∉ T)
  let f := fun x y => (M.filter (fun uv => q uv.1=x ∧ q uv.2=y)).card
  let row := fun x => ∑ y ∈ V, f x y
  let col := fun y => ∑ x ∈ V, f x y
  let tot := ∑ x ∈ V, row x
  have hLR : ok L R := by
    refine ⟨filter_subset _ _,filter_subset _ _,?_⟩
    intro x hx y hy h
    obtain ⟨u,rfl,hu⟩ := (mem_filter.mp hx).2
    obtain ⟨v,rfl,hv⟩ := (mem_filter.mp hy).2
    rcases hcover u v h with h | h
    · exact hu h
    · exact hv h
  have hz (x y : ℕ) (h : ¬E x y) : f x y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro uv hmem
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp hmem
    exact h (h1 ▸ h2 ▸ hM uv hm)
  have hr (x : ℕ) : row x = (M.filter (fun uv => q uv.1=x)).card := by
    have h := card_eq_sum_card_fiberwise (s := M.filter (fun uv => q uv.1=x)) (t := V)
      (f := fun uv => q uv.2) (fun uv _ => hq uv.2)
    simpa only [row,f,filter_filter, and_comm] using h.symm
  have hc (y : ℕ) : col y = (M.filter (fun uv => q uv.2=y)).card := by
    have h := card_eq_sum_card_fiberwise (s := M.filter (fun uv => q uv.2=y)) (t := V)
      (f := fun uv => q uv.1) (fun uv _ => hq uv.1)
    simpa only [col,f,filter_filter,and_comm] using h.symm
  have ht : tot = M.card := by
    dsimp only [tot]
    simp_rw [hr]
    exact (card_eq_sum_card_fiberwise (s := M) (t := V) (f := fun uv => q uv.1) (fun uv _ => hq uv.1)).symm
  have hRow (x : ℕ) (hx : x ∈ V) : row x ≤ w x := by
    rw [hr, ← hqcard x hx]
    apply card_le_card_of_injOn Prod.fst
    · exact fun uv hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    · intro a ha b hb he
      by_contra hn
      exact (huniq a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).1 he
  have hCol (y : ℕ) (hy : y ∈ V) : col y ≤ w y := by
    rw [hc, ← hqcard y hy]
    apply card_le_card_of_injOn Prod.snd
    · exact fun uv hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    · intro a ha b hb he
      by_contra hn
      exact (huniq a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he
  have hwt (X : Finset ℕ) (hX : X ⊆ V) : wt X =
      ((univ : Finset (Fin U.card)).filter (fun u => q u ∈ X)).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_congr rfl fun x hx => (hqcard x (hX hx)).symm
  have hLS : wt (V \ L) ≤ S.card := by
    rw [hwt _ sdiff_subset]
    apply card_le_card
    intro u hu
    have hx := (mem_sdiff.mp (mem_filter.mp hu).2).2
    by_contra h
    exact hx (mem_filter.mpr ⟨hq u,u,rfl,h⟩)
  have hRT : wt (V \ R) ≤ T.card := by
    rw [hwt _ sdiff_subset]
    apply card_le_card
    intro v hv
    have hy := (mem_sdiff.mp (mem_filter.mp hv).2).2
    by_contra h
    exact hy (mem_filter.mpr ⟨hq v,v,rfl,h⟩)
  have hAccount (A B : Finset ℕ) (hAB : ok A B) :=
    loadAccount V A B w f hAB.1 hAB.2.1 (fun x hx y hy => hz x y (hAB.2.2 x hx y hy)) hRow hCol
  have hwtL : wt (V \ L) + wt L = wt V := sum_sdiff hLR.1
  have hwtR : wt (V \ R) + wt R = wt V := sum_sdiff hLR.2.1
  have hLReq : wt L + wt R + tot = 2*wt V := by
    have hAB := (hAccount L R hLR).1
    change wt L + wt R + tot ≤ 2*wt V at hAB
    omega
  have hbest : best L R := ⟨hLR, fun A B hAB => by
    have hl := (hAccount A B hAB).1
    change wt A+wt B+tot ≤ 2*wt V at hl
    omega⟩
  refine ⟨L,R,f,hbest,(fun x _ y _ => hz x y),fun x hx => ⟨hRow x hx,hCol x hx⟩, hLReq,?_⟩
  intro A B hAB
  refine Iff.trans ?_ (hAccount A B hAB).2
  change best A B ↔ wt A + wt B + tot = 2*wt V
  constructor
  · intro h
    have h1 := h.2 L R hLR
    have h2 := hbest.2 A B hAB
    omega
  · intro h
    refine ⟨hAB,?_⟩
    intro C D hCD
    have h1 := (hAccount C D hCD).1
    change wt C + wt D + tot ≤ 2*wt V at h1
    omega
