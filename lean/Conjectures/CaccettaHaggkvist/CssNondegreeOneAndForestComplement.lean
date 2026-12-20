import Mathlib

namespace CssNondegreeOneAux

section Directed

variable {V : Type}

private def Walk (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))

private def Cycle (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def Acyclic (B : V → V → Prop) : Prop :=
  ∀ v m, 0 < m → ¬ Walk B m v v

private lemma no_two_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2)
    {x y : V} (hxy : A x y) : ¬ A y x := by
  intro hyx
  have hne : x ≠ y := by
    intro h
    subst h
    exact hirr x hxy
  apply h2
  refine ⟨fun i => if i.val = 0 then x else y, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simpa using (by first | exact hxy | exact hyx)

private lemma no_three_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i)
    (h3 : ¬ Cycle A 3) {x y z : V} (hxy : A x y) (hyz : A y z) : ¬ A z x := by
  intro hzx
  have hxy_ne : x ≠ y := fun h => by subst h; exact hirr x hxy
  have hyz_ne : y ≠ z := fun h => by subst h; exact hirr y hyz
  have hzx_ne : z ≠ x := fun h => by subst h; exact hirr z hzx
  apply h3
  refine ⟨fun i => if i.val = 0 then x else if i.val = 1 then y else z, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i
    fin_cases i <;> simpa using (by first | exact hxy | exact hyz | exact hzx)

private lemma walk_rank_mono {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hf : ∀ i < m, B (f i) (f (i + 1))) : ∀ i ≤ m, rk (f 0) ≤ rk (f i) := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (ih (Nat.le_of_succ_le hi)) (hmono _ _ (hf k hi))

private lemma walk_rank_const_of_closed {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hclosed : f m = f 0) (hf : ∀ i < m, B (f i) (f (i + 1))) :
    ∀ i ≤ m, rk (f i) = rk (f 0) := by
  intro i hi
  have h1 : rk (f 0) ≤ rk (f i) := walk_rank_mono rk hmono hf i hi
  have h2 : rk (f i) ≤ rk (f m) := by
    have hshift : ∀ j ≤ m - i, rk (f i) ≤ rk (f (i + j)) := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ k ih =>
        have hik : i + k < m := by omega
        exact le_trans (ih (Nat.le_of_succ_le hj)) (hmono _ _ (hf (i + k) hik))
    have := hshift (m - i) le_rfl
    rwa [Nat.add_sub_of_le hi] at this
  rw [hclosed] at h2
  exact le_antisymm h2 h1

private lemma acyclic_three_layer {A : V → V → Prop} [DecidableEq V]
    (hirr : ∀ i, ¬ A i i) (v : V) (L R : Finset V) (FL FR Fback : Finset (V × V))
    (hvL : v ∉ L) (hvR : v ∉ R) (hLR : Disjoint L R)
    (hcov : ∀ x : V, x ∈ L ∨ x = v ∨ x ∈ R)
    (hFL_acyc : Acyclic (fun x y => x ∈ L ∧ y ∈ L ∧ A x y ∧ (x, y) ∉ FL))
    (hFR_acyc : Acyclic (fun x y => x ∈ R ∧ y ∈ R ∧ A x y ∧ (x, y) ∉ FR))
    (h_no_Rv : ∀ x ∈ R, ¬ A x v)
    (h_no_vL : ∀ x ∈ L, ¬ A v x)
    (h_RL_back : ∀ x ∈ R, ∀ y ∈ L, A x y → (x, y) ∈ Fback) :
    Acyclic (fun x y => A x y ∧ (x, y) ∉ FL ∪ FR ∪ Fback) := by
  classical
  let rk : V → ℕ := fun x => if x ∈ L then 0 else if x = v then 1 else 2
  have hrkL : ∀ x ∈ L, rk x = 0 := fun x hx => by simp [rk, hx]
  have hrkv : rk v = 1 := by simp [rk, hvL]
  have hrkR : ∀ x ∈ R, rk x = 2 := fun x hx => by
    have hxL : x ∉ L := Finset.disjoint_right.mp hLR hx
    have hxv : x ≠ v := fun h => hvR (h ▸ hx)
    simp [rk, hxL, hxv]
  have hmemL : ∀ x, rk x = 0 → x ∈ L := by
    intro x hx
    by_contra h
    rcases hcov x with hL | rfl | hR
    · exact h hL
    · rw [hrkv] at hx; norm_num at hx
    · rw [hrkR x hR] at hx; norm_num at hx
  have hmemv : ∀ x, rk x = 1 → x = v := by
    intro x hx
    rcases hcov x with hL | rfl | hR
    · rw [hrkL x hL] at hx; norm_num at hx
    · rfl
    · rw [hrkR x hR] at hx; norm_num at hx
  have hmemR : ∀ x, rk x = 2 → x ∈ R := by
    intro x hx
    rcases hcov x with hL | rfl | hR
    · rw [hrkL x hL] at hx; norm_num at hx
    · rw [hrkv] at hx; norm_num at hx
    · exact hR
  have hmono : ∀ x y, (A x y ∧ (x, y) ∉ FL ∪ FR ∪ Fback) → rk x ≤ rk y := by
    intro x y ⟨hxy, hnot⟩
    rcases hcov x with hxL | rfl | hxR
    · rw [hrkL x hxL]; exact Nat.zero_le _
    · rcases hcov y with hyL | rfl | hyR
      · exact False.elim (h_no_vL y hyL hxy)
      · exact le_rfl
      · rw [hrkv, hrkR y hyR]; decide
    · rcases hcov y with hyL | rfl | hyR
      · exfalso
        apply hnot
        exact Finset.mem_union_right _ (h_RL_back x hxR y hyL hxy)
      · exact False.elim (h_no_Rv x hxR hxy)
      · rw [hrkR x hxR, hrkR y hyR]
  intro u m hm ⟨f, hf0, hfm, hf⟩
  have hconst : ∀ i ≤ m, rk (f i) = rk u := by
    intro i hi
    have := walk_rank_const_of_closed rk hmono (hfm.trans hf0.symm) hf i hi
    rwa [hf0] at this
  rcases hcov u with huL | hu_v | huR
  · apply hFL_acyc u m hm
    refine ⟨f, hf0, hfm, fun i hi => ?_⟩
    have hiL : f i ∈ L := hmemL _ ((hconst i (Nat.le_of_lt hi)).trans (hrkL u huL))
    have hi1L : f (i + 1) ∈ L := hmemL _ ((hconst (i + 1) hi).trans (hrkL u huL))
    have ⟨hA, hnot⟩ := hf i hi
    exact ⟨hiL, hi1L, hA, fun hmem => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))⟩
  · subst hu_v
    have h0 := hf 0 hm
    have hv0 : f 0 = u := hf0
    have hv1 : f 1 = u := hmemv _ ((hconst 1 hm).trans hrkv)
    rw [hv0, hv1] at h0
    exact hirr u h0.1
  · apply hFR_acyc u m hm
    refine ⟨f, hf0, hfm, fun i hi => ?_⟩
    have hiR : f i ∈ R := hmemR _ ((hconst i (Nat.le_of_lt hi)).trans (hrkR u huR))
    have hi1R : f (i + 1) ∈ R := hmemR _ ((hconst (i + 1) hi).trans (hrkR u huR))
    have ⟨hA, hnot⟩ := hf i hi
    exact ⟨hiR, hi1R, hA, fun hmem => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))⟩

private lemma two_min_le_mul_add_one (a b : ℕ) : 2 * a ≤ a * b + 1 ∨ 2 * b ≤ a * b + 1 := by
  rcases a with _ | a
  · left; omega
  · rcases b with _ | b
    · right; omega
    · rcases a with _ | a
      · left; nlinarith
      · rcases b with _ | b
        · right; nlinarith
        · left; nlinarith

private lemma part1_aux [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (hnd : ∃ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 1) :
    ∃ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun u v => A u v ∧ (u, v) ∉ F)) ∧
      4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
  rcases hnd with ⟨v, hv_nd⟩
  let Nin : Finset V := Finset.univ.filter (fun u => A u v)
  let Nout : Finset V := Finset.univ.filter (fun u => A v u)
  let U : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)
  let NE_all : Finset (V × V) := Finset.univ.filter (fun p : V × V =>
    p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  have hv_Nin : v ∉ Nin := by simp [Nin, hirr]
  have hv_Nout : v ∉ Nout := by simp [Nout, hirr]
  have hNin_Nout : Disjoint Nin Nout := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Nin, Nout, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact no_two_cycle hirr h2 hx1 hx2
  have hno_Nout_Nin : ∀ x ∈ Nout, ∀ y ∈ Nin, ¬ A x y := by
    intro x hx y hy
    simp only [Nout, Nin, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact no_three_cycle hirr h3 hy hx
  have hNE_sub : ∀ S : Finset V,
      Finset.univ.filter (fun p : V × V =>
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) ⊆ NE_all := by
    intro S p hp
    simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv_nd with hU0 | hU1
  · have hU_empty : U = ∅ := Finset.card_eq_zero.mp hU0
    have hNin_ne : Nin ≠ Finset.univ := fun h => hv_Nin (h ▸ Finset.mem_univ v)
    have hNout_ne : Nout ≠ Finset.univ := fun h => hv_Nout (h ▸ Finset.mem_univ v)
    rcases hsub Nin hNin_ne with ⟨FinSet, hFin_sub, hFin_acyc, hFin_card⟩
    rcases hsub Nout hNout_ne with ⟨FoutSet, hFout_sub, hFout_acyc, hFout_card⟩
    refine ⟨FinSet ∪ FoutSet, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have := hFin_sub hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
        exact this.2.2
      · have := hFout_sub hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
        exact this.2.2
    · have hcov : ∀ x : V, x ∈ Nin ∨ x = v ∨ x ∈ Nout := by
        intro x
        by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · by_cases h1 : A x v
          · exact Or.inl (by simp [Nin, h1])
          · by_cases h2' : A v x
            · exact Or.inr (Or.inr (by simp [Nout, h2']))
            · exfalso
              have hxU : x ∈ U := by simp [U, hxv, h1, h2']
              rw [hU_empty] at hxU
              exact Finset.notMem_empty x hxU
      simpa using acyclic_three_layer hirr v Nin Nout FinSet FoutSet ∅ hv_Nin hv_Nout hNin_Nout
        hcov hFin_acyc hFout_acyc
        (fun x hx hxv => no_two_cycle hirr h2 (by simpa [Nout] using hx) hxv)
        (fun x hx hvx => no_two_cycle hirr h2 (by simpa [Nin] using hx) hvx)
        (fun x hx y hy hxy => False.elim (hno_Nout_Nin x hx y hy hxy))
    · let NE_in := Finset.univ.filter (fun p : V × V =>
        p.1 ∈ Nin ∧ p.2 ∈ Nin ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
      let NE_out := Finset.univ.filter (fun p : V × V =>
        p.1 ∈ Nout ∧ p.2 ∈ Nout ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
      have hdisj : Disjoint NE_in NE_out := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [NE_in, NE_out, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Finset.disjoint_left.mp hNin_Nout hp1.1 hp2.1
      have hunion_sub : NE_in ∪ NE_out ⊆ NE_all :=
        Finset.union_subset (hNE_sub Nin) (hNE_sub Nout)
      have hcard_le : NE_in.card + NE_out.card ≤ NE_all.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hunion_sub
      have hF_le : (FinSet ∪ FoutSet).card ≤ FinSet.card + FoutSet.card :=
        Finset.card_union_le FinSet FoutSet
      change 4 * (FinSet ∪ FoutSet).card ≤ NE_all.card
      change 4 * FinSet.card ≤ NE_in.card at hFin_card
      change 4 * FoutSet.card ≤ NE_out.card at hFout_card
      omega
  · rcases Finset.card_eq_one.mp hU1 with ⟨w, hUw⟩
    have hwU : w ∈ U := by
      change w ∈ Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)
      rw [hUw]
      exact Finset.mem_singleton_self w
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hwU
    rcases hwU with ⟨hwv, hvw_no, hwv_no⟩
    have hw_Nin : w ∉ Nin := by simp [Nin, hwv_no]
    have hw_Nout : w ∉ Nout := by simp [Nout, hvw_no]
    let P : Finset V := Nout.filter (fun x => A x w)
    let Q : Finset V := Nin.filter (fun y => A w y)
    let Cross1 : Finset (V × V) := P ×ˢ Q
    let Cross2 : Finset (V × V) := Q ×ˢ P
    let VW : Finset (V × V) := {(v, w), (w, v)}
    have hCross1_sub : Cross1 ⊆ NE_all := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hxP, hyQ⟩
      simp only [P, Q, Nout, Nin, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hyQ
      have hne : p.1 ≠ p.2 := by
        intro h
        have h1 : p.1 ∈ Nout := by simp [Nout, hxP.1]
        have h2' : p.1 ∈ Nin := by rw [h]; simp [Nin, hyQ.1]
        exact Finset.disjoint_left.mp hNin_Nout h2' h1
      have hno1 : ¬ A p.1 p.2 := no_three_cycle hirr h3 hyQ.1 hxP.1
      have hno2 : ¬ A p.2 p.1 := no_three_cycle hirr h3 hxP.2 hyQ.2
      simp [NE_all, hne, hno1, hno2]
    have hCross2_sub : Cross2 ⊆ NE_all := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hyQ, hxP⟩
      have h1 : (p.2, p.1) ∈ Cross1 := Finset.mem_product.mpr ⟨hxP, hyQ⟩
      have := hCross1_sub h1
      simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      exact ⟨this.1.symm, this.2.2, this.2.1⟩
    have hVW_sub : VW ⊆ NE_all := by
      intro p hp
      simp only [VW, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [NE_all, hwv.symm, hvw_no, hwv_no]
      · simp [NE_all, hwv, hvw_no, hwv_no]
    have hC1_C2 : Disjoint Cross1 Cross2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hxNout : p.1 ∈ Nout := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
      have hxNin : p.1 ∈ Nin := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
      exact Finset.disjoint_left.mp hNin_Nout hxNin hxNout
    have hVW_card : VW.card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact hwv (Prod.mk.inj h).1.symm
    have hCross_card : (Cross1 ∪ Cross2).card = 2 * (P.card * Q.card) := by
      rw [Finset.card_union_of_disjoint hC1_C2, Finset.card_product, Finset.card_product]
      ring
    rcases two_min_le_mul_add_one P.card Q.card with hPa | hQb
    · -- Option L: L = Nin ∪ {w}, R = Nout, Fback = P ×ˢ {w}
      let L : Finset V := insert w Nin
      let R : Finset V := Nout
      have hvL : v ∉ L := by simp [L, hwv.symm, hv_Nin]
      have hLR : Disjoint L R := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hw_Nout, hNin_Nout⟩
      have hL_ne : L ≠ Finset.univ := fun h => hvL (h ▸ Finset.mem_univ v)
      have hR_ne : R ≠ Finset.univ := fun h => hv_Nout (by change v ∈ R; rw [h]; exact Finset.mem_univ v)
      rcases hsub L hL_ne with ⟨FL, hFL_sub, hFL_acyc, hFL_card⟩
      rcases hsub R hR_ne with ⟨FR, hFR_sub, hFR_acyc, hFR_card⟩
      let Fback : Finset (V × V) := P ×ˢ {w}
      refine ⟨FL ∪ FR ∪ Fback, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · have := hFL_sub hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
            exact this.2.2
          · have := hFR_sub hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
            exact this.2.2
        · rcases Finset.mem_product.mp hp with ⟨hxP, hyw⟩
          rw [Finset.mem_singleton] at hyw
          simp only [P, Finset.mem_filter] at hxP
          simp [hyw, hxP.2]
      · have hcov : ∀ x : V, x ∈ L ∨ x = v ∨ x ∈ R := by
          intro x
          by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · by_cases h1 : A x v
            · exact Or.inl (Finset.mem_insert_of_mem (by simp [Nin, h1]))
            · by_cases h2' : A v x
              · exact Or.inr (Or.inr (by simp [R, Nout, h2']))
              · have hxU : x ∈ Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v) := by
                  simp [hxv, h1, h2']
                rw [hUw, Finset.mem_singleton] at hxU
                exact Or.inl (hxU ▸ Finset.mem_insert_self w Nin)
        exact acyclic_three_layer hirr v L R FL FR Fback hvL hv_Nout hLR hcov hFL_acyc hFR_acyc
          (fun x hx hxv => no_two_cycle hirr h2 (by simpa [R, Nout] using hx) hxv)
          (fun x hx hvx => by
            rcases Finset.mem_insert.mp hx with rfl | hxNin
            · exact hvw_no hvx
            · exact no_two_cycle hirr h2 (by simpa [Nin] using hxNin) hvx)
          (fun x hxR y hyL hxy => by
            rcases Finset.mem_insert.mp hyL with hyw | hyNin
            · rw [hyw] at hxy ⊢
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxR, hxy⟩, Finset.mem_singleton_self w⟩
            · exact False.elim (hno_Nout_Nin x hxR y hyNin hxy))
      · let NE_L := Finset.univ.filter (fun p : V × V =>
          p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
        let NE_R := Finset.univ.filter (fun p : V × V =>
          p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
        have hdisj_LR : Disjoint NE_L NE_R := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [NE_L, NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact Finset.disjoint_left.mp hLR hp1.1 hp2.1
        have hdisj_LR_C : Disjoint (NE_L ∪ NE_R) (Cross1 ∪ Cross2) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_union.mp hp2 with hp2 | hp2
          · have hxR : p.1 ∈ R := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyL : p.2 ∈ L := Finset.mem_insert_of_mem
              (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hp1.1 hxR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hyL hp1.2.1
          · have hxL : p.1 ∈ L := Finset.mem_insert_of_mem
              (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyR : p.2 ∈ R := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hp1.2.1 hyR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hxL hp1.1
        have hdisj_VW : Disjoint (NE_L ∪ NE_R ∪ (Cross1 ∪ Cross2)) VW := by
          rw [Finset.disjoint_right]
          intro p hpVW hp
          simp only [VW, Finset.mem_insert, Finset.mem_singleton] at hpVW
          rcases hpVW with rfl | rfl
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hvL hp.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hv_Nout hp.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hvL hp.2.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hv_Nout hp.2.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
        have hsub_all : NE_L ∪ NE_R ∪ (Cross1 ∪ Cross2) ∪ VW ⊆ NE_all :=
          Finset.union_subset
            (Finset.union_subset (Finset.union_subset (hNE_sub L) (hNE_sub R))
              (Finset.union_subset hCross1_sub hCross2_sub))
            hVW_sub
        have hcard_sum :
            NE_L.card + NE_R.card + 2 * (P.card * Q.card) + 2 ≤ NE_all.card := by
          have h1 := Finset.card_le_card hsub_all
          rw [Finset.card_union_of_disjoint hdisj_VW,
              Finset.card_union_of_disjoint hdisj_LR_C,
              Finset.card_union_of_disjoint hdisj_LR,
              hCross_card, hVW_card] at h1
          exact h1
        have hFback_card : Fback.card = P.card := by
          simp [Fback]
        have hF_le : (FL ∪ FR ∪ Fback).card ≤ FL.card + FR.card + P.card := by
          calc (FL ∪ FR ∪ Fback).card
              ≤ (FL ∪ FR).card + Fback.card := Finset.card_union_le _ _
            _ ≤ FL.card + FR.card + P.card := by
              rw [hFback_card]; exact Nat.add_le_add_right (Finset.card_union_le _ _) _
        change 4 * (FL ∪ FR ∪ Fback).card ≤ NE_all.card
        change 4 * FL.card ≤ NE_L.card at hFL_card
        change 4 * FR.card ≤ NE_R.card at hFR_card
        omega
    · -- Option R: L = Nin, R = Nout ∪ {w}, Fback = {w} ×ˢ Q
      let L : Finset V := Nin
      let R : Finset V := insert w Nout
      have hvR : v ∉ R := by simp [R, hwv.symm, hv_Nout]
      have hLR : Disjoint L R := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hw_Nin, hNin_Nout⟩
      have hL_ne : L ≠ Finset.univ := fun h => hv_Nin (by change v ∈ L; rw [h]; exact Finset.mem_univ v)
      have hR_ne : R ≠ Finset.univ := fun h => hvR (h ▸ Finset.mem_univ v)
      rcases hsub L hL_ne with ⟨FL, hFL_sub, hFL_acyc, hFL_card⟩
      rcases hsub R hR_ne with ⟨FR, hFR_sub, hFR_acyc, hFR_card⟩
      let Fback : Finset (V × V) := {w} ×ˢ Q
      refine ⟨FL ∪ FR ∪ Fback, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · have := hFL_sub hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
            exact this.2.2
          · have := hFR_sub hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
            exact this.2.2
        · rcases Finset.mem_product.mp hp with ⟨hxw, hyQ⟩
          rw [Finset.mem_singleton] at hxw
          simp only [Q, Finset.mem_filter] at hyQ
          simp [hxw, hyQ.2]
      · have hcov : ∀ x : V, x ∈ L ∨ x = v ∨ x ∈ R := by
          intro x
          by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · by_cases h1 : A x v
            · exact Or.inl (by simp [L, Nin, h1])
            · by_cases h2' : A v x
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (by simp [Nout, h2'])))
              · have hxU : x ∈ Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v) := by
                  simp [hxv, h1, h2']
                rw [hUw, Finset.mem_singleton] at hxU
                exact Or.inr (Or.inr (hxU ▸ Finset.mem_insert_self w Nout))
        exact acyclic_three_layer hirr v L R FL FR Fback hv_Nin hvR hLR hcov hFL_acyc hFR_acyc
          (fun x hx hxv => by
            rcases Finset.mem_insert.mp hx with rfl | hxNout
            · exact hwv_no hxv
            · exact no_two_cycle hirr h2 (by simpa [Nout] using hxNout) hxv)
          (fun x hx hvx => no_two_cycle hirr h2 (by simpa [L, Nin] using hx) hvx)
          (fun x hxR y hyL hxy => by
            rcases Finset.mem_insert.mp hxR with hxw | hxNout
            · rw [hxw] at hxy ⊢
              exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self w, Finset.mem_filter.mpr ⟨hyL, hxy⟩⟩
            · exact False.elim (hno_Nout_Nin x hxNout y hyL hxy))
      · let NE_L := Finset.univ.filter (fun p : V × V =>
          p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
        let NE_R := Finset.univ.filter (fun p : V × V =>
          p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
        have hdisj_LR : Disjoint NE_L NE_R := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [NE_L, NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact Finset.disjoint_left.mp hLR hp1.1 hp2.1
        have hdisj_LR_C : Disjoint (NE_L ∪ NE_R) (Cross1 ∪ Cross2) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_union.mp hp2 with hp2 | hp2
          · have hxR : p.1 ∈ R := Finset.mem_insert_of_mem
              (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyL : p.2 ∈ L := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hp1.1 hxR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hyL hp1.2.1
          · have hxL : p.1 ∈ L := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyR : p.2 ∈ R := Finset.mem_insert_of_mem
              (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hp1.2.1 hyR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              exact Finset.disjoint_left.mp hLR hxL hp1.1
        have hdisj_VW : Disjoint (NE_L ∪ NE_R ∪ (Cross1 ∪ Cross2)) VW := by
          rw [Finset.disjoint_right]
          intro p hpVW hp
          simp only [VW, Finset.mem_insert, Finset.mem_singleton] at hpVW
          rcases hpVW with rfl | rfl
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hv_Nin hp.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hvR hp.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hv_Nin hp.2.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hvR hp.2.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
        have hsub_all : NE_L ∪ NE_R ∪ (Cross1 ∪ Cross2) ∪ VW ⊆ NE_all :=
          Finset.union_subset
            (Finset.union_subset (Finset.union_subset (hNE_sub L) (hNE_sub R))
              (Finset.union_subset hCross1_sub hCross2_sub))
            hVW_sub
        have hcard_sum :
            NE_L.card + NE_R.card + 2 * (P.card * Q.card) + 2 ≤ NE_all.card := by
          have h1 := Finset.card_le_card hsub_all
          rw [Finset.card_union_of_disjoint hdisj_VW,
              Finset.card_union_of_disjoint hdisj_LR_C,
              Finset.card_union_of_disjoint hdisj_LR,
              hCross_card, hVW_card] at h1
          exact h1
        have hFback_card : Fback.card = Q.card := by
          simp [Fback]
        have hF_le : (FL ∪ FR ∪ Fback).card ≤ FL.card + FR.card + Q.card := by
          calc (FL ∪ FR ∪ Fback).card
              ≤ (FL ∪ FR).card + Fback.card := Finset.card_union_le _ _
            _ ≤ FL.card + FR.card + Q.card := by
              rw [hFback_card]; exact Nat.add_le_add_right (Finset.card_union_le _ _) _
        change 4 * (FL ∪ FR ∪ Fback).card ≤ NE_all.card
        change 4 * FL.card ≤ NE_L.card at hFL_card
        change 4 * FR.card ≤ NE_R.card at hFR_card
        omega

private lemma part2_sub [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hdeg : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 1) :
    ∀ S : Finset V,
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨∅, by simp, ?_, by simp⟩
      intro u m hm ⟨f, hf0, _, hf⟩
      exact Finset.notMem_empty (f 0) (hf 0 hm).1
    · let W := {x : V // x ∈ S}
      have : Nonempty W := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      let A' : W → W → Prop := fun x y => A x.val y.val
      have hirr' : ∀ i : W, ¬ A' i i := fun i => hirr i.val
      have h2' : ¬ Cycle A' 2 := fun ⟨f, hinj, hf⟩ =>
        h2 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have h3' : ¬ Cycle A' 3 := fun ⟨f, hinj, hf⟩ =>
        h3 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have hsub' : ∀ T : Finset W, T ≠ Finset.univ →
          ∃ F : Finset (W × W),
            F ⊆ Finset.univ.filter (fun p : W × W => p.1 ∈ T ∧ p.2 ∈ T ∧ A' p.1 p.2) ∧
            Acyclic (fun u v => u ∈ T ∧ v ∈ T ∧ A' u v ∧ (u, v) ∉ F) ∧
            4 * F.card ≤ (Finset.univ.filter (fun p : W × W =>
              p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card := by
        intro T hTne
        let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
        have hS'_sub : S' ⊆ S := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
          exact y.property
        have hS'_card : S'.card < k := by
          rw [← hcard, Finset.card_map]
          have hTlt : T.card < (Finset.univ : Finset W).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTne⟩)
          simpa [W, Finset.card_univ, Fintype.card_coe] using hTlt
        rcases ih S'.card hS'_card S' rfl with ⟨F0, hF0_sub, hF0_acyc, hF0_card⟩
        let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
        let F' : Finset (W × W) := Finset.univ.filter (fun p : W × W => emb p ∈ F0)
        have hF'_card : F'.card = F0.card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            have hq' := hF0_sub hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
            refine ⟨(⟨q.1, hS'_sub hq'.1⟩, ⟨q.2, hS'_sub hq'.2.1⟩), ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        have hNE'_card :
            (Finset.univ.filter (fun p : W × W =>
              p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
            (Finset.univ.filter (fun p : V × V =>
              p.1 ∈ S' ∧ p.2 ∈ S' ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            refine ⟨Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩,
                    Finset.mem_map.mpr ⟨p.2, hp.2.1, rfl⟩,
                    fun h => hp.2.2.1 (Subtype.ext h), hp.2.2.2.1, hp.2.2.2.2⟩
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rcases Finset.mem_map.mp hq.1 with ⟨x, hxT, hxq1⟩
            rcases Finset.mem_map.mp hq.2.1 with ⟨y, hyT, hyq2⟩
            refine ⟨(x, y), ?_, Prod.ext hxq1 hyq2⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
            change x.val = q.1 at hxq1
            change y.val = q.2 at hyq2
            refine ⟨hxT, hyT, fun h => hq.2.2.1 (by rw [← hxq1, ← hyq2, h]), ?_, ?_⟩
            · rw [hxq1, hyq2]; exact hq.2.2.2.1
            · rw [hxq1, hyq2]; exact hq.2.2.2.2
        refine ⟨F', ?_, ?_, ?_⟩
        · intro p hp
          have hp0 : emb p ∈ F0 := (Finset.mem_filter.mp hp).2
          have := hF0_sub hp0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, S', Finset.mem_map,
            Function.Embedding.coeFn_mk] at this ⊢
          rcases this.1 with ⟨x, hxT, hx⟩
          rcases this.2.1 with ⟨y, hyT, hy⟩
          exact ⟨Subtype.ext hx ▸ hxT, Subtype.ext hy ▸ hyT, this.2.2⟩
        · intro u m hm ⟨f, hf0, hfm, hf⟩
          apply hF0_acyc u.val m hm
          refine ⟨fun i => (f i).val, congrArg Subtype.val hf0, congrArg Subtype.val hfm,
            fun i hi => ?_⟩
          have ⟨h1, h2'', hA, hnot⟩ := hf i hi
          refine ⟨Finset.mem_map.mpr ⟨f i, h1, rfl⟩,
                  Finset.mem_map.mpr ⟨f (i + 1), h2'', rfl⟩,
                  hA, fun hmem => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
        · rw [hF'_card, hNE'_card]; exact hF0_card
      have hnd' : ∃ v : W,
          (Finset.univ.filter (fun w : W => w ≠ v ∧ ¬ A' v w ∧ ¬ A' w v)).card ≤ 1 := by
        rcases hdeg S hSne with ⟨v, hvS, hvnd⟩
        refine ⟨⟨v, hvS⟩, ?_⟩
        have hcard_eq :
            (Finset.univ.filter (fun w : W => w ≠ ⟨v, hvS⟩ ∧ ¬ A' ⟨v, hvS⟩ w ∧ ¬ A' w ⟨v, hvS⟩)).card =
            (S.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card := by
          apply Finset.card_bij (fun w _ => w.val)
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hw ⊢
            exact ⟨w.property, fun h => hw.1 (Subtype.ext h), hw.2.1, hw.2.2⟩
          · intro w1 _ w2 _ h; exact Subtype.ext h
          · intro w hw
            simp only [Finset.mem_filter] at hw
            refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
            exact ⟨fun h => hw.2.1 (congrArg Subtype.val h), hw.2.2.1, hw.2.2.2⟩
        rw [hcard_eq]; exact hvnd
      rcases part1_aux A' hirr' h2' h3' hsub' hnd' with ⟨F', ⟨hF'_sub, hF'_acyc⟩, hF'_card⟩
      let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
      let F : Finset (V × V) := F'.map emb
      have hNE_eq :
          (Finset.univ.filter (fun p : W × W =>
            p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
          (Finset.univ.filter (fun p : V × V =>
            p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        apply Finset.card_bij (fun p _ => emb p)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', emb] at hp ⊢
          exact ⟨p.1.property, p.2.property, fun h => hp.1 (Subtype.ext h), hp.2.1, hp.2.2⟩
        · intro p1 _ p2 _ h; exact emb.injective h
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.1⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
          exact ⟨fun h => hq.2.2.1 (congrArg Subtype.val h), hq.2.2.2.1, hq.2.2.2.2⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_map.mp hp with ⟨q, hqF, rfl⟩
        have hq := hF'_sub hqF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', emb] at hq ⊢
        exact ⟨q.1.property, q.2.property, hq⟩
      · intro u m hm ⟨f, hf0, hfm, hf⟩
        have huS : u ∈ S := hf0 ▸ (hf 0 hm).1
        have hfS : ∀ i ≤ m, f i ∈ S := by
          intro i hi
          by_cases hlt : i < m
          · exact (hf i hlt).1
          · have heq : i = m := by omega
            rw [heq, hfm]; exact huS
        let g : ℕ → W := fun i => if h : i ≤ m then ⟨f i, hfS i h⟩ else ⟨u, huS⟩
        apply hF'_acyc ⟨u, huS⟩ m hm
        refine ⟨g, ?_, ?_, fun i hi => ?_⟩
        · simp [g, hf0]
        · simp [g, hfm]
        · have hi1 : i + 1 ≤ m := hi
          have hi0 : i ≤ m := Nat.le_of_lt hi
          have ⟨_, _, hA, hnot⟩ := hf i hi
          simp only [g, hi0, hi1, dite_true, A']
          refine ⟨hA, fun hmem => hnot ?_⟩
          exact Finset.mem_map.mpr ⟨_, hmem, rfl⟩
      · rw [Finset.card_map, ← hNE_eq]
        exact hF'_card

end Directed

end CssNondegreeOneAux

theorem Conjectures.CaccettaHaggkvist.CssNondegreeOneAndForestComplement : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
      ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let NonEdges : Rel → ℕ := fun A =>
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
      F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    let NonDeg : Rel → V → ℕ := fun A v =>
      (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card
    let NonDegOn : Rel → Finset V → V → ℕ := fun A S v =>
      (S.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card
    let SubCss : Rel → Finset V → Prop := fun A S =>
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
      (((∀ S : Finset V, S ≠ Finset.univ → SubCss A S) →
        (∃ v : V, NonDeg A v ≤ 1) →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A) ∧
       ((∀ S : Finset V, S.Nonempty → ∃ v ∈ S, NonDegOn A S v ≤ 1) →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A))) := by
  classical
  intro V _ _
  dsimp only
  intro A hirr h2 h3
  constructor
  · intro hsub hnd
    exact CssNondegreeOneAux.part1_aux A hirr h2 h3 hsub hnd
  · intro hdeg
    rcases CssNondegreeOneAux.part2_sub A hirr h2 h3 hdeg Finset.univ with
      ⟨F, hF_sub, hF_acyc, hF_card⟩
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      have := hF_sub hp
      simpa using this
    · intro v m hm ⟨f, hf0, hfm, hf⟩
      exact hF_acyc v m hm ⟨f, hf0, hfm, fun i hi => ⟨Finset.mem_univ _, Finset.mem_univ _, hf i hi⟩⟩
    · simpa using hF_card
