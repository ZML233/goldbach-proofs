import Mathlib

namespace CssKostochkaAux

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
  have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
  apply h2
  refine ⟨fun i => if i.val = 0 then x else y, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simpa using (by first | exact hxy | exact hyx)

private lemma no_three_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i) (h3 : ¬ Cycle A 3)
    {x y z : V} (hxy : A x y) (hyz : A y z) : ¬ A z x := by
  intro hzx
  have hxy_ne : x ≠ y := fun h => hirr x (h ▸ hxy)
  have hyz_ne : y ≠ z := fun h => hirr y (h ▸ hyz)
  have hzx_ne : z ≠ x := fun h => hirr z (h ▸ hzx)
  apply h3
  refine ⟨fun i => if i.val = 0 then x else if i.val = 1 then y else z, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> simpa using (by first | exact hxy | exact hyz | exact hzx)

private lemma walk_rank_mono {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hf : ∀ i < m, B (f i) (f (i + 1))) : ∀ i ≤ m, rk (f 0) ≤ rk (f i) := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hi)) (hmono _ _ (hf k hi))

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
    intro x hx; by_contra h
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
      · exfalso; apply hnot; exact Finset.mem_union_right _ (h_RL_back x hxR y hyL hxy)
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
    have hv1 : f 1 = u := hmemv _ ((hconst 1 hm).trans hrkv)
    rw [hf0, hv1] at h0
    exact hirr u h0.1
  · apply hFR_acyc u m hm
    refine ⟨f, hf0, hfm, fun i hi => ?_⟩
    have hiR : f i ∈ R := hmemR _ ((hconst i (Nat.le_of_lt hi)).trans (hrkR u huR))
    have hi1R : f (i + 1) ∈ R := hmemR _ ((hconst (i + 1) hi).trans (hrkR u huR))
    have ⟨hA, hnot⟩ := hf i hi
    exact ⟨hiR, hi1R, hA, fun hmem => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))⟩

private lemma acyclic_layered {A : V → V → Prop}
    (rk : V → ℕ) (B : ℕ → Finset V) (F : Finset (V × V))
    (hmem : ∀ x, x ∈ B (rk x))
    (hback : ∀ x y, A x y → rk y < rk x → (x, y) ∈ F)
    (hlayer : ∀ r, Acyclic (fun x y => x ∈ B r ∧ y ∈ B r ∧ A x y ∧ (x, y) ∉ F)) :
    Acyclic (fun x y => A x y ∧ (x, y) ∉ F) := by
  have hmono : ∀ x y, (A x y ∧ (x, y) ∉ F) → rk x ≤ rk y := by
    intro x y ⟨hxy, hnot⟩
    by_contra hlt
    exact hnot (hback x y hxy (Nat.lt_of_not_ge hlt))
  intro u m hm ⟨f, hf0, hfm, hf⟩
  have hconst : ∀ i ≤ m, rk (f i) = rk u := by
    intro i hi
    have := walk_rank_const_of_closed rk hmono (hfm.trans hf0.symm) hf i hi
    rwa [hf0] at this
  apply hlayer (rk u) u m hm
  refine ⟨f, hf0, hfm, fun i hi => ?_⟩
  have h1 : f i ∈ B (rk u) := (hconst i (Nat.le_of_lt hi)) ▸ hmem (f i)
  have h2 : f (i + 1) ∈ B (rk u) := (hconst (i + 1) hi) ▸ hmem (f (i + 1))
  exact ⟨h1, h2, (hf i hi).1, (hf i hi).2⟩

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

-- Fast pure algebraic core (no 256-way branching!)
private lemma kostochka_p0_q0_pos (p0 p1 p2 q0 q1 q2 : ℕ)
    (h1 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 <
      2 * (2 * p0 + p1 + p2))
    (h2 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 <
      2 * (2 * q0 + q1 + q2))
    (h3 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 <
      2 * (p0 + p1 + q0 + q2))
    (h4 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 <
      2 * (p0 + p2 + q0 + q1 + 1)) :
    1 ≤ p0 ∧ 1 ≤ q0 ∧ p0 ≤ 3 ∧ q0 ≤ 3 := by
  have hp0_le : p0 ≤ 3 := by
    by_contra h
    have h4p : 4 ≤ p0 := by omega
    have := Nat.mul_le_mul_right (q0 + q1 + q2) h4p
    nlinarith
  have hq0_le : q0 ≤ 3 := by
    by_contra h
    have h4q : 4 ≤ q0 := by omega
    have := Nat.mul_le_mul_right (p0 + p1 + p2) h4q
    nlinarith
  have hnz : p0 ≠ 0 ∧ q0 ≠ 0 := by
    have hnot0 : ∀ a b c d e f : ℕ,
        a = 0 →
        a * d + a * (e + f) + d * (b + c) + b * e + c * f + 2 < 2 * (2 * a + b + c) →
        a * d + a * (e + f) + d * (b + c) + b * e + c * f + 2 < 2 * (2 * d + e + f) →
        a * d + a * (e + f) + d * (b + c) + b * e + c * f + 2 < 2 * (a + b + d + f) →
        a * d + a * (e + f) + d * (b + c) + b * e + c * f + 2 < 2 * (a + c + d + e + 1) →
        False := by
      intro a b c d e f ha g1 g2 g3 g4
      subst ha
      have hd : d ≤ 1 := by
        by_contra h
        have h2d : 2 ≤ d := by omega
        have := Nat.mul_le_mul_right (b + c) h2d
        nlinarith
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
      · by_cases hb : b = 0
        · subst hb
          by_cases hf : f = 0
          · subst hf; omega
          · by_cases hc : c = 0
            · subst hc; omega
            · have hf1 : 1 ≤ f := by omega
              have hc1 : 1 ≤ c := by omega
              zify at g1 g2 g3 g4 hf1 hc1; nlinarith
        · by_cases hc : c = 0
          · subst hc
            by_cases he : e = 0
            · subst he; omega
            · have he1 : 1 ≤ e := by omega
              have hb1 : 1 ≤ b := by omega
              zify at g1 g2 g3 g4 he1 hb1; nlinarith
          · have hb1 : 1 ≤ b := by omega
            have hc1 : 1 ≤ c := by omega
            by_cases he : e = 0
            · subst he
              by_cases hf : f = 0
              · subst hf; omega
              · have hf1 : 1 ≤ f := by omega
                zify at g1 g2 g3 g4 hb1 hc1 hf1; nlinarith
            · by_cases hf : f = 0
              · subst hf
                have he1 : 1 ≤ e := by omega
                zify at g1 g2 g3 g4 hb1 hc1 he1; nlinarith
              · have he1 : 1 ≤ e := by omega
                have hf1 : 1 ≤ f := by omega
                zify at g1 g2 g3 g4 hb1 hc1 he1 hf1; nlinarith
      · by_cases he : e = 0
        · subst he
          by_cases hf : f = 0
          · subst hf; omega
          · have hf1 : 1 ≤ f := by omega
            zify at g1 g2 g3 g4 hf1; nlinarith
        · by_cases hf : f = 0
          · subst hf
            have he1 : 1 ≤ e := by omega
            zify at g1 g2 g3 g4 he1; nlinarith
          · have he1 : 1 ≤ e := by omega
            have hf1 : 1 ≤ f := by omega
            zify at g1 g2 g3 g4 he1 hf1; nlinarith
    refine ⟨fun hp0 => hnot0 p0 p1 p2 q0 q1 q2 hp0 h1 h2 h3 h4, fun hq0 => ?_⟩
    exact hnot0 q0 q2 q1 p0 p2 p1 hq0
      (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨Nat.pos_of_ne_zero hnz.1, Nat.pos_of_ne_zero hnz.2, hp0_le, hq0_le⟩

private lemma kostochka_caseA_alg (p0 p1 p2 q0 q1 q2 ab bb : ℕ)
    (h1 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 + 2 * bb <
      2 * (2 * p0 + p1 + p2))
    (h2 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 + 2 * ab <
      2 * (2 * q0 + q1 + q2))
    (h3 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 3 <
      2 * (p0 + p1 + q0 + q2))
    (h4 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 3 <
      2 * (p0 + p2 + q0 + q1)) :
    p1 = 0 ∧ p2 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ ab = 0 ∧ bb = 0 ∧ p0 = 2 ∧ q0 = 2 := by
  have ⟨hp1', hq1', hp3, hq3⟩ := kostochka_p0_q0_pos p0 p1 p2 q0 q1 q2
    (by omega) (by omega) (by omega) (by omega)
  -- Adding h1 + h2 gives strong bound on (p0-2)*(q0-2) + (p0-1)*(q1+q2) + (q0-1)*(p1+p2) + ...
  interval_cases p0 <;> interval_cases q0
  · exfalso; nlinarith -- (1,1)
  · exfalso; nlinarith -- (1,2)
  · exfalso; nlinarith -- (1,3)
  · exfalso; nlinarith -- (2,1)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> nlinarith -- (2,2)
  · exfalso; nlinarith -- (2,3)
  · exfalso; nlinarith -- (3,1)
  · exfalso; nlinarith -- (3,2)
  · exfalso; nlinarith -- (3,3)

private lemma kostochka_caseB_alg (p0 p1 p2 q0 q1 q2 ab bb : ℕ)
    (h1 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 + 2 * bb + p1 <
      2 * (2 * p0 + p1 + p2))
    (h2 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 + 2 * ab + q2 <
      2 * (2 * q0 + q1 + q2))
    (h3 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 <
      2 * (p0 + p1 + q0 + q2))
    (h4 : p0 * q0 + p0 * (q1 + q2) + q0 * (p1 + p2) + p1 * q1 + p2 * q2 + 2 + p1 + q2 <
      2 * (p0 + p2 + q0 + q1 + 1)) :
    p1 = 0 ∧ p2 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ ab = 0 ∧ bb = 0 ∧ p0 = q0 ∧ 1 ≤ p0 ∧ p0 ≤ 3 := by
  have ⟨hp1', hq1', hp3, hq3⟩ := kostochka_p0_q0_pos p0 p1 p2 q0 q1 q2
    (by omega) (by omega) (by omega) (by omega)
  interval_cases p0 <;> interval_cases q0
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, by omega, by omega⟩ <;> nlinarith -- (1,1)
  · exfalso; nlinarith -- (1,2)
  · exfalso; nlinarith -- (1,3)
  · exfalso; nlinarith -- (2,1)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, by omega, by omega⟩ <;> nlinarith -- (2,2)
  · exfalso; nlinarith -- (2,3)
  · exfalso; nlinarith -- (3,1)
  · exfalso; nlinarith -- (3,2)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, by omega, by omega⟩ <;> omega -- (3,3)

private lemma part1_le1 [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (v : V) (hv_nd : (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 1) :
    ∃ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun u v => A u v ∧ (u, v) ∉ F)) ∧
      4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
  let Nin : Finset V := Finset.univ.filter (fun u => A u v)
  let Nout : Finset V := Finset.univ.filter (fun u => A v u)
  let U : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)
  let NE_all : Finset (V × V) := Finset.univ.filter (fun p : V × V =>
    p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  have hv_Nin : v ∉ Nin := by simp [Nin, hirr]
  have hv_Nout : v ∉ Nout := by simp [Nout, hirr]
  have hNin_Nout : Disjoint Nin Nout := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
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
      · have := hFin_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
      · have := hFout_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
    · have hcov : ∀ x : V, x ∈ Nin ∨ x = v ∨ x ∈ Nout := by
        intro x
        by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · by_cases h1 : A x v
          · exact Or.inl (by simp [Nin, h1])
          · by_cases h2' : A v x
            · exact Or.inr (Or.inr (by simp [Nout, h2']))
            · exfalso; have hxU : x ∈ U := by simp [U, hxv, h1, h2']
              rw [hU_empty] at hxU; exact Finset.notMem_empty x hxU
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
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [NE_in, NE_out, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Finset.disjoint_left.mp hNin_Nout hp1.1 hp2.1
      have hcard_le : NE_in.card + NE_out.card ≤ NE_all.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (hNE_sub Nin) (hNE_sub Nout))
      have hF_le := Finset.card_union_le FinSet FoutSet
      change 4 * (FinSet ∪ FoutSet).card ≤ NE_all.card
      change 4 * FinSet.card ≤ NE_in.card at hFin_card
      change 4 * FoutSet.card ≤ NE_out.card at hFout_card
      omega
  · rcases Finset.card_eq_one.mp hU1 with ⟨w, hUw⟩
    have hwU : w ∈ U := by
      change w ∈ Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)
      rw [hUw]; exact Finset.mem_singleton_self w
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
      simp [NE_all, hne, no_three_cycle hirr h3 hyQ.1 hxP.1, no_three_cycle hirr h3 hxP.2 hyQ.2]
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
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact Finset.disjoint_left.mp hNin_Nout
        (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
        (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
    have hVW_card : VW.card = 2 := by
      rw [Finset.card_pair]; intro h; exact hwv (Prod.mk.inj h).1.symm
    have hCross_card : (Cross1 ∪ Cross2).card = 2 * (P.card * Q.card) := by
      rw [Finset.card_union_of_disjoint hC1_C2, Finset.card_product, Finset.card_product]; ring
    rcases two_min_le_mul_add_one P.card Q.card with hPa | hQb
    · let L : Finset V := insert w Nin
      let R : Finset V := Nout
      have hvL : v ∉ L := by simp [L, hwv.symm, hv_Nin]
      have hLR : Disjoint L R := Finset.disjoint_insert_left.mpr ⟨hw_Nout, hNin_Nout⟩
      rcases hsub L (fun h => hvL (h ▸ Finset.mem_univ v)) with ⟨FL, hFL_sub, hFL_acyc, hFL_card⟩
      rcases hsub R (fun h => hv_Nout (by change v ∈ R; rw [h]; exact Finset.mem_univ v)) with ⟨FR, hFR_sub, hFR_acyc, hFR_card⟩
      let Fback : Finset (V × V) := P ×ˢ {w}
      refine ⟨FL ∪ FR ∪ Fback, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · have := hFL_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
          · have := hFR_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
        · rcases Finset.mem_product.mp hp with ⟨hxP, hyw⟩
          rw [Finset.mem_singleton] at hyw; simp only [P, Finset.mem_filter] at hxP; simp [hyw, hxP.2]
      · have hcov : ∀ x : V, x ∈ L ∨ x = v ∨ x ∈ R := by
          intro x; by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · by_cases h1 : A x v
            · exact Or.inl (Finset.mem_insert_of_mem (by simp [Nin, h1]))
            · by_cases h2' : A v x
              · exact Or.inr (Or.inr (by simp [R, Nout, h2']))
              · have hxU : x ∈ Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v) := by simp [hxv, h1, h2']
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
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [NE_L, NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact Finset.disjoint_left.mp hLR hp1.1 hp2.1
        have hdisj_LR_C : Disjoint (NE_L ∪ NE_R) (Cross1 ∪ Cross2) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_union.mp hp2 with hp2 | hp2
          · have hxR : p.1 ∈ R := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyL : p.2 ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp1.1 hxR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hyL hp1.2.1
          · have hxL : p.1 ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyR : p.2 ∈ R := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp1.2.1 hyR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hxL hp1.1
        have hdisj_VW : Disjoint (NE_L ∪ NE_R ∪ (Cross1 ∪ Cross2)) VW := by
          rw [Finset.disjoint_right]; intro p hpVW hp
          simp only [VW, Finset.mem_insert, Finset.mem_singleton] at hpVW
          rcases hpVW with rfl | rfl
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hvL hp.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hv_Nout hp.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hvL hp.2.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hv_Nout hp.2.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
        have hcard_sum : NE_L.card + NE_R.card + 2 * (P.card * Q.card) + 2 ≤ NE_all.card := by
          have h1 := Finset.card_le_card (Finset.union_subset
            (Finset.union_subset (Finset.union_subset (hNE_sub L) (hNE_sub R))
              (Finset.union_subset hCross1_sub hCross2_sub)) hVW_sub)
          rw [Finset.card_union_of_disjoint hdisj_VW, Finset.card_union_of_disjoint hdisj_LR_C,
              Finset.card_union_of_disjoint hdisj_LR, hCross_card, hVW_card] at h1
          exact h1
        have hF_le : (FL ∪ FR ∪ Fback).card ≤ FL.card + FR.card + P.card := by
          calc (FL ∪ FR ∪ Fback).card ≤ (FL ∪ FR).card + Fback.card := Finset.card_union_le _ _
            _ ≤ FL.card + FR.card + P.card := by simp [Fback]; exact Finset.card_union_le _ _
        change 4 * (FL ∪ FR ∪ Fback).card ≤ NE_all.card
        change 4 * FL.card ≤ NE_L.card at hFL_card
        change 4 * FR.card ≤ NE_R.card at hFR_card
        omega
    · let L : Finset V := Nin
      let R : Finset V := insert w Nout
      have hvR : v ∉ R := by simp [R, hwv.symm, hv_Nout]
      have hLR : Disjoint L R := Finset.disjoint_insert_right.mpr ⟨hw_Nin, hNin_Nout⟩
      rcases hsub L (fun h => hv_Nin (by change v ∈ L; rw [h]; exact Finset.mem_univ v)) with ⟨FL, hFL_sub, hFL_acyc, hFL_card⟩
      rcases hsub R (fun h => hvR (h ▸ Finset.mem_univ v)) with ⟨FR, hFR_sub, hFR_acyc, hFR_card⟩
      let Fback : Finset (V × V) := {w} ×ˢ Q
      refine ⟨FL ∪ FR ∪ Fback, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · have := hFL_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
          · have := hFR_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
        · rcases Finset.mem_product.mp hp with ⟨hxw, hyQ⟩
          rw [Finset.mem_singleton] at hxw; simp only [Q, Finset.mem_filter] at hyQ; simp [hxw, hyQ.2]
      · have hcov : ∀ x : V, x ∈ L ∨ x = v ∨ x ∈ R := by
          intro x; by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · by_cases h1 : A x v
            · exact Or.inl (by simp [L, Nin, h1])
            · by_cases h2' : A v x
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (by simp [Nout, h2'])))
              · have hxU : x ∈ Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v) := by simp [hxv, h1, h2']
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
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [NE_L, NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact Finset.disjoint_left.mp hLR hp1.1 hp2.1
        have hdisj_LR_C : Disjoint (NE_L ∪ NE_R) (Cross1 ∪ Cross2) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_union.mp hp2 with hp2 | hp2
          · have hxR : p.1 ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyL : p.2 ∈ L := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp1.1 hxR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hyL hp1.2.1
          · have hxL : p.1 ∈ L := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
            have hyR : p.2 ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
            rcases Finset.mem_union.mp hp1 with hp1 | hp1
            · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp1.2.1 hyR
            · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hxL hp1.1
        have hdisj_VW : Disjoint (NE_L ∪ NE_R ∪ (Cross1 ∪ Cross2)) VW := by
          rw [Finset.disjoint_right]; intro p hpVW hp
          simp only [VW, Finset.mem_insert, Finset.mem_singleton] at hpVW
          rcases hpVW with rfl | rfl
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hv_Nin hp.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hvR hp.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          · rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hv_Nin hp.2.1
              · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hvR hp.2.1
            · rcases Finset.mem_union.mp hp with hp | hp
              · exact hv_Nin (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
              · exact hv_Nout (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
        have hcard_sum : NE_L.card + NE_R.card + 2 * (P.card * Q.card) + 2 ≤ NE_all.card := by
          have h1 := Finset.card_le_card (Finset.union_subset
            (Finset.union_subset (Finset.union_subset (hNE_sub L) (hNE_sub R))
              (Finset.union_subset hCross1_sub hCross2_sub)) hVW_sub)
          rw [Finset.card_union_of_disjoint hdisj_VW, Finset.card_union_of_disjoint hdisj_LR_C,
              Finset.card_union_of_disjoint hdisj_LR, hCross_card, hVW_card] at h1
          exact h1
        have hF_le : (FL ∪ FR ∪ Fback).card ≤ FL.card + FR.card + Q.card := by
          calc (FL ∪ FR ∪ Fback).card ≤ (FL ∪ FR).card + Fback.card := Finset.card_union_le _ _
            _ ≤ FL.card + FR.card + Q.card := by simp [Fback]; exact Finset.card_union_le _ _
        change 4 * (FL ∪ FR ∪ Fback).card ≤ NE_all.card
        change 4 * FL.card ≤ NE_L.card at hFL_card
        change 4 * FR.card ≤ NE_R.card at hFR_card
        omega

-- Helper: a 3-layer partition (L, {v}, R) succeeds if 2 * |Fback| ≤ |CrossLR| + 2 (with 2 non-neighbors of v)
private lemma three_layer_bound [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (v u w : V) (L R : Finset V) (Fback : Finset (V × V))
    (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
    (hvu_no : ¬ A v u) (huv_no : ¬ A u v) (hvw_no : ¬ A v w) (hwv_no : ¬ A w v)
    (hvL : v ∉ L) (hvR : v ∉ R) (hLR : Disjoint L R)
    (hcov : ∀ x : V, x ∈ L ∨ x = v ∨ x ∈ R)
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (hFback_arc : ∀ p ∈ Fback, A p.1 p.2)
    (h_no_Rv : ∀ x ∈ R, ¬ A x v)
    (h_no_vL : ∀ x ∈ L, ¬ A v x)
    (h_RL_back : ∀ x ∈ R, ∀ y ∈ L, A x y → (x, y) ∈ Fback)
    (hfail : ∀ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun x y => A x y ∧ (x, y) ∉ F)) →
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
        4 * F.card) :
    (Finset.univ.filter (fun p : V × V => p.1 ∈ R ∧ p.2 ∈ L ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card + 2 <
      2 * Fback.card := by
  classical
  rcases hsub L (fun h => hvL (h ▸ Finset.mem_univ v)) with ⟨FL, hFL_sub, hFL_acyc, hFL_card⟩
  rcases hsub R (fun h => hvR (h ▸ Finset.mem_univ v)) with ⟨FR, hFR_sub, hFR_acyc, hFR_card⟩
  let F : Finset (V × V) := FL ∪ FR ∪ Fback
  have hF_sub : F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · have := hFL_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
      · have := hFR_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFback_arc p hp⟩
  have hF_acyc : Acyclic (fun x y => A x y ∧ (x, y) ∉ F) :=
    acyclic_three_layer hirr v L R FL FR Fback hvL hvR hLR hcov hFL_acyc hFR_acyc h_no_Rv h_no_vL h_RL_back
  have hlt := hfail F ⟨hF_sub, hF_acyc⟩
  let NE_all := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let NE_L := Finset.univ.filter (fun p : V × V => p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let NE_R := Finset.univ.filter (fun p : V × V => p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let C1 := Finset.univ.filter (fun p : V × V => p.1 ∈ R ∧ p.2 ∈ L ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let C2 := Finset.univ.filter (fun p : V × V => p.1 ∈ L ∧ p.2 ∈ R ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let VUW : Finset (V × V) := {(v, u), (u, v), (v, w), (w, v)}
  have hC2_card : C2.card = C1.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.2, hp.2.2.1⟩
    · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
    · intro q hq; simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [C2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2], rfl⟩
  have hVUW_card : VUW.card = 4 := by
    have h1 : (v, u) ≠ (u, v) := fun h => huv (Prod.mk.inj h).1.symm
    have h2 : (v, u) ≠ (v, w) := fun h => huw (Prod.mk.inj h).2
    have h3 : (v, u) ≠ (w, v) := fun h => hwv (Prod.mk.inj h).1.symm
    have h4 : (u, v) ≠ (v, w) := fun h => huv (Prod.mk.inj h).1
    have h5 : (u, v) ≠ (w, v) := fun h => huw (Prod.mk.inj h).1
    have h6 : (v, w) ≠ (w, v) := fun h => hwv (Prod.mk.inj h).1.symm
    simp [VUW, h1, h2, h3, h4, h5, h6]
  have hsub_all : NE_L ∪ NE_R ∪ C1 ∪ C2 ∪ VUW ⊆ NE_all := by
    intro p hp
    simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2.2
          · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2.2
        · simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨fun h => Finset.disjoint_left.mp hLR (h ▸ hp.2.1) hp.1, hp.2.2⟩
      · simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨fun h => Finset.disjoint_left.mp hLR hp.1 (h ▸ hp.2.1), hp.2.2⟩
    · simp only [VUW, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨huv.symm, hvu_no, huv_no⟩
      · exact ⟨huv, huv_no, hvu_no⟩
      · exact ⟨hwv.symm, hvw_no, hwv_no⟩
      · exact ⟨hwv, hwv_no, hvw_no⟩
  have hd1 : Disjoint NE_L NE_R := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [NE_L, NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact Finset.disjoint_left.mp hLR hp1.1 hp2.1
  have hd2 : Disjoint (NE_L ∪ NE_R) C1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases Finset.mem_union.mp hp1 with hp1 | hp1
    · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp1.1 hp2.1
    · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp2.2.1 hp1.2.1
  have hd3 : Disjoint (NE_L ∪ NE_R ∪ C1) C2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases Finset.mem_union.mp hp1 with hp1 | hp1
    · rcases Finset.mem_union.mp hp1 with hp1 | hp1
      · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp1.2.1 hp2.2.1
      · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp2.1 hp1.1
    · simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact Finset.disjoint_left.mp hLR hp2.1 hp1.1
  have hd4 : Disjoint (NE_L ∪ NE_R ∪ C1 ∪ C2) VUW := by
    rw [Finset.disjoint_right]; intro p hpV hp
    have hnot : p.1 ≠ v ∧ p.2 ≠ v := by
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · simp only [NE_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨fun h => hvL (h ▸ hp.1), fun h => hvL (h ▸ hp.2.1)⟩
          · simp only [NE_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨fun h => hvR (h ▸ hp.1), fun h => hvR (h ▸ hp.2.1)⟩
        · simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨fun h => hvR (h ▸ hp.1), fun h => hvL (h ▸ hp.2.1)⟩
      · simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨fun h => hvL (h ▸ hp.1), fun h => hvR (h ▸ hp.2.1)⟩
    simp only [VUW, Finset.mem_insert, Finset.mem_singleton] at hpV
    rcases hpV with rfl | rfl | rfl | rfl
    · exact hnot.1 rfl
    · exact hnot.2 rfl
    · exact hnot.1 rfl
    · exact hnot.2 rfl
  have hcard_le : NE_L.card + NE_R.card + 2 * C1.card + 4 ≤ NE_all.card := by
    have h := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hC2_card, hVUW_card] at h
    omega
  have hF_le : F.card ≤ FL.card + FR.card + Fback.card := by
    calc F.card ≤ (FL ∪ FR).card + Fback.card := Finset.card_union_le _ _
      _ ≤ FL.card + FR.card + Fback.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  change NE_all.card < 4 * F.card at hlt
  change 4 * FL.card ≤ NE_L.card at hFL_card
  change 4 * FR.card ≤ NE_R.card at hFR_card
  change C1.card + 2 < 2 * Fback.card
  omega

set_option maxHeartbeats 800000 in
private lemma part1_eq2_ordered [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (hfail : ∀ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun x y => A x y ∧ (x, y) ∉ F)) →
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
        4 * F.card)
    (v u w : V) (huw : u ≠ w) (hUw : Finset.univ.filter (fun x => x ≠ v ∧ ¬ A v x ∧ ¬ A x v) = {u, w})
    (hno_wu : ¬ A w u) : False := by
  classical
  have huU : u ∈ Finset.univ.filter (fun x => x ≠ v ∧ ¬ A v x ∧ ¬ A x v) := by rw [hUw]; simp
  have hwU : w ∈ Finset.univ.filter (fun x => x ≠ v ∧ ¬ A v x ∧ ¬ A x v) := by rw [hUw]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huU hwU
  rcases huU with ⟨huv, hvu_no, huv_no⟩
  rcases hwU with ⟨hwv, hvw_no, hwv_no⟩
  let Nin : Finset V := Finset.univ.filter (fun x => A x v)
  let Nout : Finset V := Finset.univ.filter (fun x => A v x)
  have hv_Nin : v ∉ Nin := by simp [Nin, hirr]
  have hv_Nout : v ∉ Nout := by simp [Nout, hirr]
  have hu_Nin : u ∉ Nin := by simp [Nin, huv_no]
  have hw_Nin : w ∉ Nin := by simp [Nin, hwv_no]
  have hu_Nout : u ∉ Nout := by simp [Nout, hvu_no]
  have hw_Nout : w ∉ Nout := by simp [Nout, hvw_no]
  have hNin_Nout : Disjoint Nin Nout := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Nin, Nout, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact no_two_cycle hirr h2 hx1 hx2
  have hno_Nout_Nin : ∀ x ∈ Nout, ∀ y ∈ Nin, ¬ A x y := by
    intro x hx y hy
    simp only [Nout, Nin, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact no_three_cycle hirr h3 hy hx
  have hpart : ∀ x : V, x ∈ Nin ∨ x = v ∨ x = u ∨ x = w ∨ x ∈ Nout := by
    intro x
    by_cases hxv : x = v
    · exact Or.inr (Or.inl hxv)
    · by_cases h1 : A x v
      · exact Or.inl (by simp [Nin, h1])
      · by_cases h2' : A v x
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [Nout, h2']))))
        · have hxU : x ∈ Finset.univ.filter (fun z => z ≠ v ∧ ¬ A v z ∧ ¬ A z v) := by simp [hxv, h1, h2']
          rw [hUw, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  let Pu : Finset V := Nout.filter (fun x => A x u)
  let Pw : Finset V := Nout.filter (fun x => A x w)
  let Qu : Finset V := Nin.filter (fun y => A u y)
  let Qw : Finset V := Nin.filter (fun y => A w y)
  let P0 : Finset V := Pu ∩ Pw
  let P1 : Finset V := Pu \ Pw
  let P2 : Finset V := Pw \ Pu
  let Q0 : Finset V := Qu ∩ Qw
  let Q1 : Finset V := Qu \ Qw
  let Q2 : Finset V := Qw \ Qu
  have hPu_card : Pu.card = P0.card + P1.card := (Finset.card_inter_add_card_sdiff Pu Pw).symm
  have hPw_card : Pw.card = P0.card + P2.card := by
    rw [← Finset.card_inter_add_card_sdiff Pw Pu, Finset.inter_comm]
  have hQu_card : Qu.card = Q0.card + Q1.card := (Finset.card_inter_add_card_sdiff Qu Qw).symm
  have hQw_card : Qw.card = Q0.card + Q2.card := by
    rw [← Finset.card_inter_add_card_sdiff Qw Qu, Finset.inter_comm]
  let C : Finset (V × V) := (Pu ×ˢ Qu) ∪ (Pw ×ˢ Qw)
  have hC_card : C.card = P0.card * Q0.card + P0.card * (Q1.card + Q2.card) +
      Q0.card * (P1.card + P2.card) + P1.card * Q1.card + P2.card * Q2.card := by
    have hinter : (Pu ×ˢ Qu) ∩ (Pw ×ˢ Qw) = P0 ×ˢ Q0 := by
      ext p; simp [P0, Q0, and_assoc, and_left_comm, and_comm]
    have h1 := Finset.card_union_add_card_inter (Pu ×ˢ Qu) (Pw ×ˢ Qw)
    rw [hinter, Finset.card_product, Finset.card_product, Finset.card_product,
        hPu_card, hPw_card, hQu_card, hQw_card] at h1
    change C.card + P0.card * Q0.card =
      (P0.card + P1.card) * (Q0.card + Q1.card) + (P0.card + P2.card) * (Q0.card + Q2.card) at h1
    linarith
  have hC_ne : ∀ p ∈ C, p.1 ∈ Nout ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      simp only [Pu, Qu, Finset.mem_filter] at hx hy
      exact ⟨hx.1, hy.1, hno_Nout_Nin p.1 hx.1 p.2 hy.1, no_three_cycle hirr h3 hx.2 hy.2⟩
    · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      simp only [Pw, Qw, Finset.mem_filter] at hx hy
      exact ⟨hx.1, hy.1, hno_Nout_Nin p.1 hx.1 p.2 hy.1, no_three_cycle hirr h3 hx.2 hy.2⟩
  -- Bad vertices in Nout \ P0 (having an arc into P0) and Nin \ Q0 (having an arc from Q0)
  let Bbad : Finset V := (Nout \ P0).filter (fun b => ∃ x ∈ P0, A b x)
  let Abad : Finset V := (Nin \ Q0).filter (fun a => ∃ y ∈ Q0, A y a)
  -- For any b ∈ Bbad with b ∉ Pu ∪ Pw (Wait: we only need b ∈ Nout \ (Pu ∪ Pw)!)
  -- Actually let's define Bbad on Nout \ (Pu ∪ Pw) and Abad on Nin \ (Qu ∪ Qw)!
  -- Because when p1=p2=q1=q2=0, Pu ∪ Pw = P0 and Qu ∪ Qw = Q0!
  let Bbad' : Finset V := (Nout \ (Pu ∪ Pw)).filter (fun b => ∃ x ∈ P0, A b x)
  let Abad' : Finset V := (Nin \ (Qu ∪ Qw)).filter (fun a => ∃ y ∈ Q0, A y a)
  have hBbad'_ne : ∀ b ∈ Bbad', ¬ A b u ∧ ¬ A u b ∧ ¬ A b w ∧ ¬ A w b := by
    intro b hb
    simp only [Bbad', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
    rcases hb with ⟨⟨hbN, hbPu, hbPw⟩, x, hxP0, hbx⟩
    have hnbu : ¬ A b u := fun h => hbPu (Finset.mem_filter.mpr ⟨hbN, h⟩)
    have hnbw : ¬ A b w := fun h => hbPw (Finset.mem_filter.mpr ⟨hbN, h⟩)
    have hxPu : x ∈ Pu := (Finset.mem_inter.mp hxP0).1
    have hxPw : x ∈ Pw := (Finset.mem_inter.mp hxP0).2
    have hxu : A x u := (Finset.mem_filter.mp hxPu).2
    have hxw : A x w := (Finset.mem_filter.mp hxPw).2
    exact ⟨hnbu, no_three_cycle hirr h3 hbx hxu, hnbw, no_three_cycle hirr h3 hbx hxw⟩
  have hAbad'_ne : ∀ a ∈ Abad', ¬ A a u ∧ ¬ A u a ∧ ¬ A a w ∧ ¬ A w a := by
    intro a ha
    simp only [Abad', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or] at ha
    rcases ha with ⟨⟨haN, haQu, haQw⟩, y, hyQ0, hya⟩
    have hnua : ¬ A u a := fun h => haQu (Finset.mem_filter.mpr ⟨haN, h⟩)
    have hnwa : ¬ A w a := fun h => haQw (Finset.mem_filter.mpr ⟨haN, h⟩)
    have hyQu : y ∈ Qu := (Finset.mem_inter.mp hyQ0).1
    have hyQw : y ∈ Qw := (Finset.mem_inter.mp hyQ0).2
    have huy : A u y := (Finset.mem_filter.mp hyQu).2
    have hwy : A w y := (Finset.mem_filter.mp hyQw).2
    exact ⟨no_three_cycle hirr h3 huy hya, hnua, no_three_cycle hirr h3 hwy hya, hnwa⟩
  -- Partition 1: L1 = Nin ∪ {u, w}, R1 = Nout
  let L1 : Finset V := insert u (insert w Nin)
  have h1_raw : (Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card + 2 <
      2 * (Pu ×ˢ {u} ∪ Pw ×ˢ {w}).card := by
    apply three_layer_bound A hirr v u w L1 Nout (Pu ×ˢ {u} ∪ Pw ×ˢ {w}) huv hwv huw
      hvu_no huv_no hvw_no hwv_no
      (by simp [L1, huv.symm, hwv.symm, hv_Nin]) hv_Nout
      (by rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]; exact ⟨hu_Nout, hw_Nout, hNin_Nout⟩)
      (fun x => by rcases hpart x with h | h | h | h | h <;> simp [L1, h])
      hsub
      (fun p hp => by
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hy; exact hy ▸ (Finset.mem_filter.mp hx).2
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hy; exact hy ▸ (Finset.mem_filter.mp hx).2)
      (fun x hx hxv => no_two_cycle hirr h2 (by simpa [Nout] using hx) hxv)
      (fun x hx hvx => by
        simp only [L1, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxNin
        · exact hvu_no hvx
        · exact hvw_no hvx
        · exact no_two_cycle hirr h2 (by simpa [Nin] using hxNin) hvx)
      (fun x hxR y hyL hxy => by
        simp only [L1, Finset.mem_insert] at hyL
        rcases hyL with hyu | hyw | hyNin
        · rw [hyu] at hxy ⊢
          exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxR, hxy⟩, Finset.mem_singleton_self u⟩)
        · rw [hyw] at hxy ⊢
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxR, hxy⟩, Finset.mem_singleton_self w⟩)
        · exact False.elim (hno_Nout_Nin x hxR y hyNin hxy))
      hfail
  have h1_back : (Pu ×ˢ {u} ∪ Pw ×ˢ {w}).card ≤ 2 * P0.card + P1.card + P2.card := by
    have := Finset.card_union_le (Pu ×ˢ {u}) (Pw ×ˢ {w})
    simp only [Finset.card_product, Finset.card_singleton, mul_one] at this
    omega
  -- Partition 2: L2 = Nin, R2 = Nout ∪ {u, w}
  let R2 : Finset V := insert u (insert w Nout)
  have h2_raw : (Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card + 2 <
      2 * ({u} ×ˢ Qu ∪ {w} ×ˢ Qw).card := by
    apply three_layer_bound A hirr v u w Nin R2 ({u} ×ˢ Qu ∪ {w} ×ˢ Qw) huv hwv huw
      hvu_no huv_no hvw_no hwv_no
      hv_Nin (by simp [R2, huv.symm, hwv.symm, hv_Nout])
      (by rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]; exact ⟨hu_Nin, hw_Nin, hNin_Nout⟩)
      (fun x => by rcases hpart x with h | h | h | h | h <;> simp [R2, h])
      hsub
      (fun p hp => by
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hx; exact hx ▸ (Finset.mem_filter.mp hy).2
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hx; exact hx ▸ (Finset.mem_filter.mp hy).2)
      (fun x hx hxv => by
        simp only [R2, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxNout
        · exact huv_no hxv
        · exact hwv_no hxv
        · exact no_two_cycle hirr h2 (by simpa [Nout] using hxNout) hxv)
      (fun x hx hvx => no_two_cycle hirr h2 (by simpa [Nin] using hx) hvx)
      (fun x hxR y hyL hxy => by
        simp only [R2, Finset.mem_insert] at hxR
        rcases hxR with hxu | hxw | hxNout
        · rw [hxu] at hxy ⊢
          exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, Finset.mem_filter.mpr ⟨hyL, hxy⟩⟩)
        · rw [hxw] at hxy ⊢
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self w, Finset.mem_filter.mpr ⟨hyL, hxy⟩⟩)
        · exact False.elim (hno_Nout_Nin x hxNout y hyL hxy))
      hfail
  have h2_back : ({u} ×ˢ Qu ∪ {w} ×ˢ Qw).card ≤ 2 * Q0.card + Q1.card + Q2.card := by
    have := Finset.card_union_le ({u} ×ˢ Qu) ({w} ×ˢ Qw)
    simp only [Finset.card_product, Finset.card_singleton, one_mul] at this
    omega
  -- Partition 3: L3 = Nin ∪ {u}, R3 = Nout ∪ {w} (no w -> u arc since hno_wu!)
  let L3 : Finset V := insert u Nin
  let R3 : Finset V := insert w Nout
  have h3_raw : (Finset.univ.filter (fun p : V × V => p.1 ∈ R3 ∧ p.2 ∈ L3 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card + 2 <
      2 * (Pu ×ˢ {u} ∪ {w} ×ˢ Qw).card := by
    apply three_layer_bound A hirr v u w L3 R3 (Pu ×ˢ {u} ∪ {w} ×ˢ Qw) huv hwv huw
      hvu_no huv_no hvw_no hwv_no
      (by simp [L3, huv.symm, hv_Nin]) (by simp [R3, hwv.symm, hv_Nout])
      (by rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]; exact ⟨by simp [R3, huw, hu_Nout], hw_Nin, hNin_Nout⟩)
      (fun x => by rcases hpart x with h | h | h | h | h <;> simp [L3, R3, h])
      hsub
      (fun p hp => by
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hy; exact hy ▸ (Finset.mem_filter.mp hx).2
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hx; exact hx ▸ (Finset.mem_filter.mp hy).2)
      (fun x hx hxv => by
        simp only [R3, Finset.mem_insert] at hx
        rcases hx with rfl | hxNout
        · exact hwv_no hxv
        · exact no_two_cycle hirr h2 (by simpa [Nout] using hxNout) hxv)
      (fun x hx hvx => by
        simp only [L3, Finset.mem_insert] at hx
        rcases hx with rfl | hxNin
        · exact hvu_no hvx
        · exact no_two_cycle hirr h2 (by simpa [Nin] using hxNin) hvx)
      (fun x hxR y hyL hxy => by
        simp only [R3, L3, Finset.mem_insert] at hxR hyL
        rcases hxR with hxw | hxNout
        · rcases hyL with hyu | hyNin
          · rw [hxw, hyu] at hxy; exact False.elim (hno_wu hxy)
          · rw [hxw] at hxy ⊢
            exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self w, Finset.mem_filter.mpr ⟨hyNin, hxy⟩⟩)
        · rcases hyL with hyu | hyNin
          · rw [hyu] at hxy ⊢
            exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxNout, hxy⟩, Finset.mem_singleton_self u⟩)
          · exact False.elim (hno_Nout_Nin x hxNout y hyNin hxy))
      hfail
  have h3_back : (Pu ×ˢ {u} ∪ {w} ×ˢ Qw).card ≤ P0.card + P1.card + Q0.card + Q2.card := by
    have := Finset.card_union_le (Pu ×ˢ {u}) ({w} ×ˢ Qw)
    simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul] at this
    omega
  -- Common lower bounds for C ∪ Bbad'×{u,w} in Part 1 and C ∪ {u,w}×Abad' in Part 2
  have hC_sub_1 : C ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
    intro p hp; have := hC_ne p hp
    simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨this.1, Or.inr (Or.inr this.2.1), this.2.2⟩
  have hC_sub_2 : C ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
    intro p hp; have := hC_ne p hp
    simp only [R2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨Or.inr (Or.inr this.1), this.2.1, this.2.2⟩
  have hC_sub_3 : C ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R3 ∧ p.2 ∈ L3 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
    intro p hp; have := hC_ne p hp
    simp only [R3, L3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨Or.inr this.1, Or.inr this.2.1, this.2.2⟩
  -- Deduce p1 = p2 = q1 = q2 = 0, Abad' = ∅, Bbad' = ∅, P0.card = Q0.card ∈ {1,2,3}
  have hzeros : P1.card = 0 ∧ P2.card = 0 ∧ Q1.card = 0 ∧ Q2.card = 0 ∧
      Abad'.card = 0 ∧ Bbad'.card = 0 ∧ P0.card = Q0.card := by
    let L4 : Finset V := insert w Nin
    let R4 : Finset V := insert u Nout
    by_cases huwA : A u w
    · -- Case B: A u w
      have h4_raw : (Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card + 2 <
          2 * (Pw ×ˢ {w} ∪ {u} ×ˢ Qu ∪ {(u, w)}).card := by
        apply three_layer_bound A hirr v u w L4 R4 (Pw ×ˢ {w} ∪ {u} ×ˢ Qu ∪ {(u, w)}) huv hwv huw
          hvu_no huv_no hvw_no hwv_no
          (by simp [L4, hwv.symm, hv_Nin]) (by simp [R4, huv.symm, hv_Nout])
          (by rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]; exact ⟨by simp [R4, huw.symm, hw_Nout], hu_Nin, hNin_Nout⟩)
          (fun x => by rcases hpart x with h | h | h | h | h <;> simp [L4, R4, h])
          hsub
          (fun p hp => by
            rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_union.mp hp with hp | hp
              · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hy; exact hy ▸ (Finset.mem_filter.mp hx).2
              · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hx; exact hx ▸ (Finset.mem_filter.mp hy).2
            · rw [Finset.mem_singleton] at hp; rw [hp]; exact huwA)
          (fun x hx hxv => by
            simp only [R4, Finset.mem_insert] at hx
            rcases hx with rfl | hxNout
            · exact huv_no hxv
            · exact no_two_cycle hirr h2 (by simpa [Nout] using hxNout) hxv)
          (fun x hx hvx => by
            simp only [L4, Finset.mem_insert] at hx
            rcases hx with rfl | hxNin
            · exact hvw_no hvx
            · exact no_two_cycle hirr h2 (by simpa [Nin] using hxNin) hvx)
          (fun x hxR y hyL hxy => by
            simp only [R4, L4, Finset.mem_insert] at hxR hyL
            rcases hxR with hxu | hxNout
            · rcases hyL with hyw | hyNin
              · rw [hxu, hyw]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
              · rw [hxu] at hxy ⊢
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, Finset.mem_filter.mpr ⟨hyNin, hxy⟩⟩))
            · rcases hyL with hyw | hyNin
              · rw [hyw] at hxy ⊢
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxNout, hxy⟩, Finset.mem_singleton_self w⟩))
              · exact False.elim (hno_Nout_Nin x hxNout y hyNin hxy))
          hfail
      have h4_back : (Pw ×ˢ {w} ∪ {u} ×ˢ Qu ∪ {(u, w)}).card ≤ P0.card + P2.card + Q0.card + Q1.card + 1 := by
        have h1 := Finset.card_union_le (Pw ×ˢ {w} ∪ {u} ×ˢ Qu) {(u, w)}
        have h2 := Finset.card_union_le (Pw ×ˢ {w}) ({u} ×ˢ Qu)
        simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul] at h1 h2
        omega
      -- Extra non-edges in Case B:
      -- P1 × {w} (non-edges since A x u, A u w => ¬ A w x, and x ∉ Pw => ¬ A x w)
      -- {u} × Q2 (non-edges since A u w, A w y => ¬ A y u, and y ∉ Qu => ¬ A u y)
      have hP1w : ∀ x ∈ P1, x ∈ Nout ∧ ¬ A x w ∧ ¬ A w x := by
        intro x hx
        simp only [P1, Pu, Pw, Finset.mem_sdiff, Finset.mem_filter] at hx
        exact ⟨hx.1.1, fun h => hx.2 ⟨hx.1.1, h⟩, no_three_cycle hirr h3 hx.1.2 huwA⟩
      have huQ2 : ∀ y ∈ Q2, y ∈ Nin ∧ ¬ A u y ∧ ¬ A y u := by
        intro y hy
        simp only [Q2, Qw, Qu, Finset.mem_sdiff, Finset.mem_filter] at hy
        exact ⟨hy.1.1, fun h => hy.2 ⟨hy.1.1, h⟩, no_three_cycle hirr h3 huwA hy.1.2⟩
      have h1_ne : C.card + 2 * Bbad'.card + P1.card ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        let E1 := Bbad' ×ˢ ({u, w} : Finset V)
        let E2 := P1 ×ˢ ({w} : Finset V)
        have hE1_sub : E1 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hb, hz⟩
          have hne := hBbad'_ne p.1 hb
          have hbN : p.1 ∈ Nout := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with hzu | hzw
          · rw [hzu]; simp [L1, hbN, hne.1, hne.2.1]
          · rw [hzw]; simp [L1, hbN, hne.2.2.1, hne.2.2.2]
        have hE2_sub : E2 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hx, hzw⟩
          rw [Finset.mem_singleton] at hzw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hzw]
          have h := hP1w p.1 hx; simp [L1, h.1, h.2.1, h.2.2]
        have hdCE1 : Disjoint C E1 := by
          rw [Finset.disjoint_left]; intro p hpC hpE
          have hyNin := (hC_ne p hpC).2.1
          have hz := (Finset.mem_product.mp hpE).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h] at hyNin
          · exact hu_Nin hyNin
          · exact hw_Nin hyNin
        have hdCE2 : Disjoint (C ∪ E1) E2 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_product.mp hp2 with ⟨hxP1, hzw⟩
          rw [Finset.mem_singleton] at hzw
          rcases Finset.mem_union.mp hp1 with hpC | hpE1
          · exact hw_Nin (hzw ▸ (hC_ne p hpC).2.1)
          · have hb := (Finset.mem_product.mp hpE1).1
            simp only [Bbad', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at hb
            exact hb.1.2 (Or.inl (Finset.mem_sdiff.mp hxP1).1)
        have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hC_sub_1 hE1_sub) hE2_sub)
        rw [Finset.card_union_of_disjoint hdCE2, Finset.card_union_of_disjoint hdCE1] at hle
        have hE1c : E1.card = 2 * Bbad'.card := by
          rw [Finset.card_product, Finset.card_pair huw]; ring
        have hE2c : E2.card = P1.card := by simp [E2]
        omega
      have h2_ne : C.card + 2 * Abad'.card + Q2.card ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        let E1 := ({u, w} : Finset V) ×ˢ Abad'
        let E2 := ({u} : Finset V) ×ˢ Q2
        have hE1_sub : E1 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hz, ha⟩
          have hne := hAbad'_ne p.2 ha
          have haN : p.2 ∈ Nin := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with hzu | hzw
          · rw [hzu]; simp [R2, haN, hne.1, hne.2.1]
          · rw [hzw]; simp [R2, haN, hne.2.2.1, hne.2.2.2]
        have hE2_sub : E2 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hzu, hy⟩
          rw [Finset.mem_singleton] at hzu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hzu]
          have h := huQ2 p.2 hy; simp [R2, h.1, h.2.1, h.2.2]
        have hdCE1 : Disjoint C E1 := by
          rw [Finset.disjoint_left]; intro p hpC hpE
          have hxNout := (hC_ne p hpC).1
          have hz := (Finset.mem_product.mp hpE).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h] at hxNout
          · exact hu_Nout hxNout
          · exact hw_Nout hxNout
        have hdCE2 : Disjoint (C ∪ E1) E2 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_product.mp hp2 with ⟨hzu, hyQ2⟩
          rw [Finset.mem_singleton] at hzu
          rcases Finset.mem_union.mp hp1 with hpC | hpE1
          · exact hu_Nout (hzu ▸ (hC_ne p hpC).1)
          · have ha := (Finset.mem_product.mp hpE1).2
            simp only [Abad', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at ha
            exact ha.1.2 (Or.inr (Finset.mem_sdiff.mp hyQ2).1)
        have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hC_sub_2 hE1_sub) hE2_sub)
        rw [Finset.card_union_of_disjoint hdCE2, Finset.card_union_of_disjoint hdCE1] at hle
        have hE1c : E1.card = 2 * Abad'.card := by
          rw [Finset.card_product, Finset.card_pair huw]
        have hE2c : E2.card = Q2.card := by simp [E2]
        omega
      have h3_ne : C.card ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ R3 ∧ p.2 ∈ L3 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card :=
        Finset.card_le_card hC_sub_3
      have h4_ne : C.card + P1.card + Q2.card ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        let E1 := P1 ×ˢ ({w} : Finset V)
        let E2 := ({u} : Finset V) ×ˢ Q2
        have hC4 : C ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; have := hC_ne p hp
          simp only [R4, L4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨Or.inr this.1, Or.inr this.2.1, this.2.2⟩
        have hE1_sub : E1 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hx, hzw⟩
          rw [Finset.mem_singleton] at hzw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hzw]
          have h := hP1w p.1 hx; simp [R4, L4, h.1, h.2.1, h.2.2]
        have hE2_sub : E2 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hzu, hy⟩
          rw [Finset.mem_singleton] at hzu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hzu]
          have h := huQ2 p.2 hy; simp [R4, L4, h.1, h.2.1, h.2.2]
        have hdCE1 : Disjoint C E1 := by
          rw [Finset.disjoint_left]; intro p hpC hpE
          exact hw_Nin ((Finset.mem_singleton.mp (Finset.mem_product.mp hpE).2) ▸ (hC_ne p hpC).2.1)
        have hdCE2 : Disjoint (C ∪ E1) E2 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have hzu := Finset.mem_singleton.mp (Finset.mem_product.mp hp2).1
          rcases Finset.mem_union.mp hp1 with hpC | hpE1
          · exact hu_Nout (hzu ▸ (hC_ne p hpC).1)
          · exact hu_Nout (hzu ▸ (hP1w p.1 (Finset.mem_product.mp hpE1).1).1)
        have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hC4 hE1_sub) hE2_sub)
        rw [Finset.card_union_of_disjoint hdCE2, Finset.card_union_of_disjoint hdCE1] at hle
        simp only [E1, E2, Finset.card_product, Finset.card_singleton, mul_one, one_mul] at hle
        omega
      have hB := kostochka_caseB_alg P0.card P1.card P2.card Q0.card Q1.card Q2.card Abad'.card Bbad'.card
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1⟩
    · -- Case A: ¬ A u w (and ¬ A w u)
      have h4_raw : (Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card + 2 <
          2 * (Pw ×ˢ {w} ∪ {u} ×ˢ Qu).card := by
        apply three_layer_bound A hirr v u w L4 R4 (Pw ×ˢ {w} ∪ {u} ×ˢ Qu) huv hwv huw
          hvu_no huv_no hvw_no hwv_no
          (by simp [L4, hwv.symm, hv_Nin]) (by simp [R4, huv.symm, hv_Nout])
          (by rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]; exact ⟨by simp [R4, huw.symm, hw_Nout], hu_Nin, hNin_Nout⟩)
          (fun x => by rcases hpart x with h | h | h | h | h <;> simp [L4, R4, h])
          hsub
          (fun p hp => by
            rcases Finset.mem_union.mp hp with hp | hp
            · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hy; exact hy ▸ (Finset.mem_filter.mp hx).2
            · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [Finset.mem_singleton] at hx; exact hx ▸ (Finset.mem_filter.mp hy).2)
          (fun x hx hxv => by
            simp only [R4, Finset.mem_insert] at hx
            rcases hx with rfl | hxNout
            · exact huv_no hxv
            · exact no_two_cycle hirr h2 (by simpa [Nout] using hxNout) hxv)
          (fun x hx hvx => by
            simp only [L4, Finset.mem_insert] at hx
            rcases hx with rfl | hxNin
            · exact hvw_no hvx
            · exact no_two_cycle hirr h2 (by simpa [Nin] using hxNin) hvx)
          (fun x hxR y hyL hxy => by
            simp only [R4, L4, Finset.mem_insert] at hxR hyL
            rcases hxR with hxu | hxNout
            · rcases hyL with hyw | hyNin
              · rw [hxu, hyw] at hxy; exact False.elim (huwA hxy)
              · rw [hxu] at hxy ⊢
                exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, Finset.mem_filter.mpr ⟨hyNin, hxy⟩⟩)
            · rcases hyL with hyw | hyNin
              · rw [hyw] at hxy ⊢
                exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxNout, hxy⟩, Finset.mem_singleton_self w⟩)
              · exact False.elim (hno_Nout_Nin x hxNout y hyNin hxy))
          hfail
      have h4_back : (Pw ×ˢ {w} ∪ {u} ×ˢ Qu).card ≤ P0.card + P2.card + Q0.card + Q1.card := by
        have := Finset.card_union_le (Pw ×ˢ {w}) ({u} ×ˢ Qu)
        simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul] at this
        omega
      have h1_ne : C.card + 2 * Bbad'.card ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        let E1 := Bbad' ×ˢ ({u, w} : Finset V)
        have hE1_sub : E1 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ Nout ∧ p.2 ∈ L1 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hb, hz⟩
          have hne := hBbad'_ne p.1 hb
          have hbN : p.1 ∈ Nout := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with hzu | hzw
          · rw [hzu]; simp [L1, hbN, hne.1, hne.2.1]
          · rw [hzw]; simp [L1, hbN, hne.2.2.1, hne.2.2.2]
        have hdCE1 : Disjoint C E1 := by
          rw [Finset.disjoint_left]; intro p hpC hpE
          have hyNin := (hC_ne p hpC).2.1
          have hz := (Finset.mem_product.mp hpE).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h] at hyNin
          · exact hu_Nin hyNin
          · exact hw_Nin hyNin
        have hle := Finset.card_le_card (Finset.union_subset hC_sub_1 hE1_sub)
        rw [Finset.card_union_of_disjoint hdCE1, Finset.card_product, Finset.card_pair huw] at hle
        omega
      have h2_ne : C.card + 2 * Abad'.card ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        let E1 := ({u, w} : Finset V) ×ˢ Abad'
        have hE1_sub : E1 ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R2 ∧ p.2 ∈ Nin ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; rcases Finset.mem_product.mp hp with ⟨hz, ha⟩
          have hne := hAbad'_ne p.2 ha
          have haN : p.2 ∈ Nin := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with hzu | hzw
          · rw [hzu]; simp [R2, haN, hne.1, hne.2.1]
          · rw [hzw]; simp [R2, haN, hne.2.2.1, hne.2.2.2]
        have hdCE1 : Disjoint C E1 := by
          rw [Finset.disjoint_left]; intro p hpC hpE
          have hxNout := (hC_ne p hpC).1
          have hz := (Finset.mem_product.mp hpE).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h] at hxNout
          · exact hu_Nout hxNout
          · exact hw_Nout hxNout
        have hle := Finset.card_le_card (Finset.union_subset hC_sub_2 hE1_sub)
        rw [Finset.card_union_of_disjoint hdCE1, Finset.card_product, Finset.card_pair huw] at hle
        omega
      have h3_ne : C.card + 1 ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ R3 ∧ p.2 ∈ L3 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        have hwu_mem : (w, u) ∈ Finset.univ.filter (fun p : V × V => p.1 ∈ R3 ∧ p.2 ∈ L3 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          simp [R3, L3, hno_wu, huwA]
        have hwu_notC : (w, u) ∉ C := fun h => hw_Nout (hC_ne _ h).1
        have hle := Finset.card_le_card (Finset.insert_subset hwu_mem hC_sub_3)
        rw [Finset.card_insert_of_notMem hwu_notC] at hle
        exact hle
      have h4_ne : C.card + 1 ≤
          (Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        have hC4 : C ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          intro p hp; have := hC_ne p hp
          simp only [R4, L4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨Or.inr this.1, Or.inr this.2.1, this.2.2⟩
        have huw_mem : (u, w) ∈ Finset.univ.filter (fun p : V × V => p.1 ∈ R4 ∧ p.2 ∈ L4 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1) := by
          simp [R4, L4, hno_wu, huwA]
        have huw_notC : (u, w) ∉ C := fun h => hu_Nout (hC_ne _ h).1
        have hle := Finset.card_le_card (Finset.insert_subset huw_mem hC4)
        rw [Finset.card_insert_of_notMem huw_notC] at hle
        exact hle
      have hA := kostochka_caseA_alg P0.card P1.card P2.card Q0.card Q1.card Q2.card Abad'.card Bbad'.card
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, by omega⟩
  -- Now P1 = P2 = Q1 = Q2 = ∅, Abad' = ∅, Bbad' = ∅, P0.card = Q0.card!
  rcases hzeros with ⟨hP1, hP2, hQ1, hQ2, hAbad, hBbad, hPQ_eq⟩
  have hPu_eq : Pu = P0 := by
    have := Finset.card_eq_zero.mp hP1; exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this |> fun h => Finset.subset_inter Finset.Subset.rfl h) Finset.inter_subset_left
  have hPw_eq : Pw = P0 := by
    have := Finset.card_eq_zero.mp hP2; exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this |> fun h => Finset.subset_inter h Finset.Subset.rfl) Finset.inter_subset_right
  have hQu_eq : Qu = Q0 := by
    have := Finset.card_eq_zero.mp hQ1; exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this |> fun h => Finset.subset_inter Finset.Subset.rfl h) Finset.inter_subset_left
  have hQw_eq : Qw = Q0 := by
    have := Finset.card_eq_zero.mp hQ2; exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this |> fun h => Finset.subset_inter h Finset.Subset.rfl) Finset.inter_subset_right
  have hno_Bbad : ∀ b ∈ Nout \ P0, ∀ x ∈ P0, ¬ A b x := by
    intro b hb x hx hbx
    have hmem : b ∈ Bbad' := by
      simp only [Bbad', hPu_eq, hPw_eq, Finset.union_idempotent, Finset.mem_filter]
      exact ⟨hb, x, hx, hbx⟩
    rw [Finset.card_eq_zero.mp hBbad] at hmem; exact Finset.notMem_empty b hmem
  have hno_Abad : ∀ a ∈ Nin \ Q0, ∀ y ∈ Q0, ¬ A y a := by
    intro a ha y hy hya
    have hmem : a ∈ Abad' := by
      simp only [Abad', hQu_eq, hQw_eq, Finset.union_idempotent, Finset.mem_filter]
      exact ⟨ha, y, hy, hya⟩
    rw [Finset.card_eq_zero.mp hAbad] at hmem; exact Finset.notMem_empty a hmem
  -- 6-block sandwich ordering:
  -- 0: B0 = Nin \ Q0, 1: B1 = P0, 2: B2 = {u, w}, 3: B3 = Q0, 4: B4 = {v}, 5: B5 = Nout \ P0
  let B0 : Finset V := Nin \ Q0
  let B1 : Finset V := P0
  let B2 : Finset V := {u, w}
  let B3 : Finset V := Q0
  let B4 : Finset V := {v}
  let B5 : Finset V := Nout \ P0
  have hv_B0 : v ∉ B0 := fun h => hv_Nin (Finset.mem_sdiff.mp h).1
  have hv_B1 : v ∉ B1 := fun h => hv_Nout (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1
  have hv_B2 : v ∉ B2 := by simp [B2, huv.symm, hwv.symm]
  have hv_B3 : v ∉ B3 := fun h => hv_Nin (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1
  have hv_B5 : v ∉ B5 := fun h => hv_Nout (Finset.mem_sdiff.mp h).1
  rcases hsub B0 (fun h => hv_B0 (h ▸ Finset.mem_univ v)) with ⟨F0, hF0_sub, hF0_acyc, hF0_card⟩
  rcases hsub B1 (fun h => hv_B1 (h ▸ Finset.mem_univ v)) with ⟨F1, hF1_sub, hF1_acyc, hF1_card⟩
  rcases hsub B2 (fun h => hv_B2 (h ▸ Finset.mem_univ v)) with ⟨F2, hF2_sub, hF2_acyc, hF2_card⟩
  rcases hsub B3 (fun h => hv_B3 (h ▸ Finset.mem_univ v)) with ⟨F3, hF3_sub, hF3_acyc, hF3_card⟩
  rcases hsub B5 (fun h => hv_B5 (h ▸ Finset.mem_univ v)) with ⟨F5, hF5_sub, hF5_acyc, hF5_card⟩
  let Fback : Finset (V × V) := {v} ×ˢ P0
  let F : Finset (V × V) := F0 ∪ F1 ∪ F2 ∪ F3 ∪ F5 ∪ Fback
  have hF_sub : F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · rcases Finset.mem_union.mp hp with hp | hp
            · have := hF0_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
            · have := hF1_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
          · have := hF2_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
        · have := hF3_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
      · have := hF5_sub hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
    · rcases Finset.mem_product.mp hp with ⟨hv', hxP0⟩
      rw [Finset.mem_singleton] at hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hv']
      have hxN : p.2 ∈ Nout := (Finset.mem_filter.mp (Finset.mem_inter.mp hxP0).1).1
      simp only [Nout, Finset.mem_filter, Finset.mem_univ, true_and] at hxN; exact hxN
  let rk : V → ℕ := fun x =>
    if x ∈ B0 then 0 else if x ∈ B1 then 1 else if x ∈ B2 then 2 else if x ∈ B3 then 3 else if x = v then 4 else 5
  let Bs : ℕ → Finset V := fun r =>
    match r with | 0 => B0 | 1 => B1 | 2 => B2 | 3 => B3 | 4 => B4 | _ => B5
  have hB1_Nout : B1 ⊆ Nout := fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  have hB3_Nin : B3 ⊆ Nin := fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  have hrk0 : ∀ x ∈ B0, rk x = 0 := fun x hx => by simp [rk, hx]
  have hrk1 : ∀ x ∈ B1, rk x = 1 := fun x hx => by
    have h0 : x ∉ B0 := fun h => Finset.disjoint_left.mp hNin_Nout (Finset.mem_sdiff.mp h).1 (hB1_Nout hx)
    simp [rk, h0, hx]
  have hrk2 : ∀ x ∈ B2, rk x = 2 := fun x hx => by
    simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxu | hxw
    · rw [hxu]
      have h0 : u ∉ B0 := fun h => hu_Nin (Finset.mem_sdiff.mp h).1
      have h1 : u ∉ B1 := fun h => hu_Nout (hB1_Nout h)
      have hu2 : u ∈ B2 := by simp [B2]
      simp only [rk, h0, h1, hu2, ↓reduceIte]
    · rw [hxw]
      have h0 : w ∉ B0 := fun h => hw_Nin (Finset.mem_sdiff.mp h).1
      have h1 : w ∉ B1 := fun h => hw_Nout (hB1_Nout h)
      have hw2 : w ∈ B2 := by simp [B2]
      simp only [rk, h0, h1, hw2, ↓reduceIte]
  have hrk3 : ∀ x ∈ B3, rk x = 3 := fun x hx => by
    have h0 : x ∉ B0 := fun h => (Finset.mem_sdiff.mp h).2 hx
    have h1 : x ∉ B1 := fun h => Finset.disjoint_left.mp hNin_Nout (hB3_Nin hx) (hB1_Nout h)
    have h2' : x ∉ B2 := by
      simp only [B2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu_Nin (h ▸ hB3_Nin hx), fun h => hw_Nin (h ▸ hB3_Nin hx)⟩
    simp [rk, h0, h1, h2', hx]
  have hrk4 : rk v = 4 := by simp [rk, hv_B0, hv_B1, hv_B2, hv_B3]
  have hrk5 : ∀ x ∈ B5, rk x = 5 := fun x hx => by
    have hxN : x ∈ Nout := (Finset.mem_sdiff.mp hx).1
    have h0 : x ∉ B0 := fun h => Finset.disjoint_left.mp hNin_Nout (Finset.mem_sdiff.mp h).1 hxN
    have h1 : x ∉ B1 := (Finset.mem_sdiff.mp hx).2
    have h2' : x ∉ B2 := by
      simp only [B2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu_Nout (h ▸ hxN), fun h => hw_Nout (h ▸ hxN)⟩
    have h3' : x ∉ B3 := fun h => Finset.disjoint_left.mp hNin_Nout (hB3_Nin h) hxN
    have h4' : x ≠ v := fun h => hv_Nout (h ▸ hxN)
    simp [rk, h0, h1, h2', h3', h4']
  have hcov6 : ∀ x : V, x ∈ B0 ∨ x ∈ B1 ∨ x ∈ B2 ∨ x ∈ B3 ∨ x = v ∨ x ∈ B5 := by
    intro x
    rcases hpart x with hNin | rfl | rfl | rfl | hNout
    · by_cases hQ : x ∈ Q0
      · exact Or.inr (Or.inr (Or.inr (Or.inl hQ)))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hNin, hQ⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inl (by simp [B2])))
    · exact Or.inr (Or.inr (Or.inl (by simp [B2])))
    · by_cases hP : x ∈ P0
      · exact Or.inr (Or.inl hP)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hNout, hP⟩)))))
  have hmem_rk : ∀ x : V, x ∈ Bs (rk x) := by
    intro x
    rcases hcov6 x with h | h | h | h | hxv | h
    · rw [hrk0 x h]; exact h
    · rw [hrk1 x h]; exact h
    · rw [hrk2 x h]; exact h
    · rw [hrk3 x h]; exact h
    · rw [hxv, hrk4]; exact Finset.mem_singleton_self v
    · rw [hrk5 x h]; exact h
  have hF_acyc : Acyclic (fun x y => A x y ∧ (x, y) ∉ F) := by
    apply acyclic_layered rk Bs F hmem_rk
    · intro x y hxy hlt
      rcases hcov6 x with hx0 | hx1 | hx2 | hx3 | rfl | hx5
      · rw [hrk0 x hx0] at hlt; omega
      · rw [hrk1 x hx1] at hlt
        rcases hcov6 y with hy0 | hy1 | hy2 | hy3 | rfl | hy5
        · exact False.elim (hno_Nout_Nin x (hB1_Nout hx1) y (Finset.mem_sdiff.mp hy0).1 hxy)
        · rw [hrk1 y hy1] at hlt; omega
        · rw [hrk2 y hy2] at hlt; omega
        · rw [hrk3 y hy3] at hlt; omega
        · rw [hrk4] at hlt; omega
        · rw [hrk5 y hy5] at hlt; omega
      · rw [hrk2 x hx2] at hlt
        simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hcov6 y with hy0 | hy1 | hy2 | hy3 | rfl | hy5
        · exfalso
          rcases hx2 with rfl | rfl
          · have : y ∈ Qu := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy0).1, hxy⟩
            rw [hQu_eq] at this; exact (Finset.mem_sdiff.mp hy0).2 this
          · have : y ∈ Qw := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy0).1, hxy⟩
            rw [hQw_eq] at this; exact (Finset.mem_sdiff.mp hy0).2 this
        · exfalso
          rcases hx2 with rfl | rfl
          · exact no_two_cycle hirr h2 (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).1).2 hxy
          · exact no_two_cycle hirr h2 (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).2).2 hxy
        · rw [hrk2 y hy2] at hlt; omega
        · rw [hrk3 y hy3] at hlt; omega
        · rw [hrk4] at hlt; omega
        · rw [hrk5 y hy5] at hlt; omega
      · rw [hrk3 x hx3] at hlt
        rcases hcov6 y with hy0 | hy1 | hy2 | hy3 | rfl | hy5
        · exact False.elim (hno_Abad y hy0 x hx3 hxy)
        · exfalso
          have hmemC : (y, x) ∈ C := Finset.mem_union_left _ (Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hx3).1⟩)
          exact (hC_ne (y, x) hmemC).2.2.2 hxy
        · exfalso
          simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hy2
          rcases hy2 with rfl | rfl
          · exact no_two_cycle hirr h2 (Finset.mem_filter.mp (Finset.mem_inter.mp hx3).1).2 hxy
          · exact no_two_cycle hirr h2 (Finset.mem_filter.mp (Finset.mem_inter.mp hx3).2).2 hxy
        · rw [hrk3 y hy3] at hlt; omega
        · rw [hrk4] at hlt; omega
        · rw [hrk5 y hy5] at hlt; omega
      · rw [hrk4] at hlt
        rcases hcov6 y with hy0 | hy1 | hy2 | hy3 | hyv | hy5
        · exact False.elim (no_two_cycle hirr h2 (by simpa [Nin] using (Finset.mem_sdiff.mp hy0).1) hxy)
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self x, hy1⟩)
        · exfalso
          simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hy2
          rcases hy2 with rfl | rfl
          · exact hvu_no hxy
          · exact hvw_no hxy
        · exact False.elim (no_two_cycle hirr h2 (by simpa [Nin] using hB3_Nin hy3) hxy)
        · rw [hyv] at hxy; exact False.elim (hirr x hxy)
        · rw [hrk5 y hy5] at hlt; omega
      · rw [hrk5 x hx5] at hlt
        rcases hcov6 y with hy0 | hy1 | hy2 | hy3 | rfl | hy5
        · exact False.elim (hno_Nout_Nin x (Finset.mem_sdiff.mp hx5).1 y (Finset.mem_sdiff.mp hy0).1 hxy)
        · exact False.elim (hno_Bbad x hx5 y hy1 hxy)
        · exfalso
          simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hy2
          rcases hy2 with rfl | rfl
          · have : x ∈ Pu := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx5).1, hxy⟩
            rw [hPu_eq] at this; exact (Finset.mem_sdiff.mp hx5).2 this
          · have : x ∈ Pw := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx5).1, hxy⟩
            rw [hPw_eq] at this; exact (Finset.mem_sdiff.mp hx5).2 this
        · exact False.elim (hno_Nout_Nin x (Finset.mem_sdiff.mp hx5).1 y (hB3_Nin hy3) hxy)
        · exact False.elim (no_two_cycle hirr h2 (by simpa [Nout] using (Finset.mem_sdiff.mp hx5).1) hxy)
        · rw [hrk5 y hy5] at hlt; omega
    · intro r
      match r with
      | 0 => exact fun u m hm ⟨f, hf0, hfm, hf⟩ => hF0_acyc u m hm ⟨f, hf0, hfm, fun i hi =>
          ⟨(hf i hi).1, (hf i hi).2.1, (hf i hi).2.2.1, fun hm' => (hf i hi).2.2.2 (by simp [F, hm'])⟩⟩
      | 1 => exact fun u m hm ⟨f, hf0, hfm, hf⟩ => hF1_acyc u m hm ⟨f, hf0, hfm, fun i hi =>
          ⟨(hf i hi).1, (hf i hi).2.1, (hf i hi).2.2.1, fun hm' => (hf i hi).2.2.2 (by simp [F, hm'])⟩⟩
      | 2 => exact fun u m hm ⟨f, hf0, hfm, hf⟩ => hF2_acyc u m hm ⟨f, hf0, hfm, fun i hi =>
          ⟨(hf i hi).1, (hf i hi).2.1, (hf i hi).2.2.1, fun hm' => (hf i hi).2.2.2 (by simp [F, hm'])⟩⟩
      | 3 => exact fun u m hm ⟨f, hf0, hfm, hf⟩ => hF3_acyc u m hm ⟨f, hf0, hfm, fun i hi =>
          ⟨(hf i hi).1, (hf i hi).2.1, (hf i hi).2.2.1, fun hm' => (hf i hi).2.2.2 (by simp [F, hm'])⟩⟩
      | 4 =>
        intro u m hm ⟨f, _, _, hf⟩
        have h0 := hf 0 hm
        have h1 : f 0 = v := Finset.mem_singleton.mp h0.1
        have h2' : f 1 = v := Finset.mem_singleton.mp h0.2.1
        rw [h1, h2'] at h0; exact hirr v h0.2.2.1
      | r + 5 => exact fun u m hm ⟨f, hf0, hfm, hf⟩ => hF5_acyc u m hm ⟨f, hf0, hfm, fun i hi =>
          ⟨(hf i hi).1, (hf i hi).2.1, (hf i hi).2.2.1, fun hm' => (hf i hi).2.2.2 (by simp [F, hm'])⟩⟩
  -- Count non-edges: NE(B0), NE(B1), NE(B2), NE(B3), NE(B5), P0×Q0, Q0×P0, VUW are pairwise disjoint!
  have hlt := hfail F ⟨hF_sub, hF_acyc⟩
  let NE_all := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let NE_of : Finset V → Finset (V × V) := fun S =>
    Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let X1 : Finset (V × V) := P0 ×ˢ Q0
  let X2 : Finset (V × V) := Q0 ×ˢ P0
  let VUW : Finset (V × V) := {(v, u), (u, v), (v, w), (w, v)}
  have hX1_sub : X1 ⊆ NE_all := by
    intro p hp; rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hmemC : p ∈ C := Finset.mem_union_left _ (Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩)
    have h := hC_ne p hmemC
    simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun he => Finset.disjoint_left.mp hNin_Nout (he ▸ h.2.1) h.1, h.2.2⟩
  have hX2_sub : X2 ⊆ NE_all := by
    intro p hp; rcases Finset.mem_product.mp hp with ⟨hy, hx⟩
    have h1 : (p.2, p.1) ∈ X1 := Finset.mem_product.mpr ⟨hx, hy⟩
    have h := hX1_sub h1
    simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  have hVUW_sub : VUW ⊆ NE_all := by
    intro p hp; simp only [VUW, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨huv.symm, hvu_no, huv_no⟩
    · exact ⟨huv, huv_no, hvu_no⟩
    · exact ⟨hwv.symm, hvw_no, hwv_no⟩
    · exact ⟨hwv, hwv_no, hvw_no⟩
  have hNE_of_sub : ∀ S, NE_of S ⊆ NE_all := fun S p hp => by
    simp only [NE_of, NE_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2.2
  -- Use rk to prove all 8 sets are pairwise disjoint!
  have hpair_rk : ∀ p : V × V,
      (p ∈ NE_of B0 → rk p.1 = 0 ∧ rk p.2 = 0) ∧
      (p ∈ NE_of B1 → rk p.1 = 1 ∧ rk p.2 = 1) ∧
      (p ∈ NE_of B2 → rk p.1 = 2 ∧ rk p.2 = 2) ∧
      (p ∈ NE_of B3 → rk p.1 = 3 ∧ rk p.2 = 3) ∧
      (p ∈ NE_of B5 → rk p.1 = 5 ∧ rk p.2 = 5) ∧
      (p ∈ X1 → rk p.1 = 1 ∧ rk p.2 = 3) ∧
      (p ∈ X2 → rk p.1 = 3 ∧ rk p.2 = 1) ∧
      (p ∈ VUW → (rk p.1 = 4 ∧ rk p.2 = 2) ∨ (rk p.1 = 2 ∧ rk p.2 = 4)) := by
    intro p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; simp only [NE_of, Finset.mem_filter] at h; exact ⟨hrk0 _ h.2.1, hrk0 _ h.2.2.1⟩
    · intro h; simp only [NE_of, Finset.mem_filter] at h; exact ⟨hrk1 _ h.2.1, hrk1 _ h.2.2.1⟩
    · intro h; simp only [NE_of, Finset.mem_filter] at h; exact ⟨hrk2 _ h.2.1, hrk2 _ h.2.2.1⟩
    · intro h; simp only [NE_of, Finset.mem_filter] at h; exact ⟨hrk3 _ h.2.1, hrk3 _ h.2.2.1⟩
    · intro h; simp only [NE_of, Finset.mem_filter] at h; exact ⟨hrk5 _ h.2.1, hrk5 _ h.2.2.1⟩
    · intro h; rcases Finset.mem_product.mp h with ⟨h1, h2'⟩; exact ⟨hrk1 _ h1, hrk3 _ h2'⟩
    · intro h; rcases Finset.mem_product.mp h with ⟨h1, h2'⟩; exact ⟨hrk3 _ h1, hrk1 _ h2'⟩
    · intro h; simp only [VUW, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hrk4, hrk2 u (by simp [B2])⟩
      · exact Or.inr ⟨hrk2 u (by simp [B2]), hrk4⟩
      · exact Or.inl ⟨hrk4, hrk2 w (by simp [B2])⟩
      · exact Or.inr ⟨hrk2 w (by simp [B2]), hrk4⟩
  have hsum_NE : (NE_of B0).card + (NE_of B1).card + (NE_of B2).card + (NE_of B3).card +
      (NE_of B5).card + X1.card + X2.card + VUW.card ≤ NE_all.card := by
    have hdisj : ∀ (S T : Finset (V × V)), (∀ p ∈ S, p ∈ T → False) → Disjoint S T :=
      fun S T h => Finset.disjoint_left.mpr h
    have d1 : Disjoint (NE_of B0) (NE_of B1) := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).1 h1; have := (hpair_rk p).2.1 h2; omega
    have d2 : Disjoint (NE_of B0 ∪ NE_of B1) (NE_of B2) := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).2.2.1 h2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (hpair_rk p).1 h; omega
      · have := (hpair_rk p).2.1 h; omega
    have d3 : Disjoint (NE_of B0 ∪ NE_of B1 ∪ NE_of B2) (NE_of B3) := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).2.2.2.1 h2
      simp only [Finset.mem_union] at h1
      rcases h1 with (h | h) | h
      · have := (hpair_rk p).1 h; omega
      · have := (hpair_rk p).2.1 h; omega
      · have := (hpair_rk p).2.2.1 h; omega
    have d4 : Disjoint (NE_of B0 ∪ NE_of B1 ∪ NE_of B2 ∪ NE_of B3) (NE_of B5) := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).2.2.2.2.1 h2
      simp only [Finset.mem_union] at h1
      rcases h1 with ((h | h) | h) | h
      · have := (hpair_rk p).1 h; omega
      · have := (hpair_rk p).2.1 h; omega
      · have := (hpair_rk p).2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.1 h; omega
    have d5 : Disjoint (NE_of B0 ∪ NE_of B1 ∪ NE_of B2 ∪ NE_of B3 ∪ NE_of B5) X1 := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).2.2.2.2.2.1 h2
      simp only [Finset.mem_union] at h1
      rcases h1 with (((h | h) | h) | h) | h
      · have := (hpair_rk p).1 h; omega
      · have := (hpair_rk p).2.1 h; omega
      · have := (hpair_rk p).2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.2.1 h; omega
    have d6 : Disjoint (NE_of B0 ∪ NE_of B1 ∪ NE_of B2 ∪ NE_of B3 ∪ NE_of B5 ∪ X1) X2 := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).2.2.2.2.2.2.1 h2
      simp only [Finset.mem_union] at h1
      rcases h1 with ((((h | h) | h) | h) | h) | h
      · have := (hpair_rk p).1 h; omega
      · have := (hpair_rk p).2.1 h; omega
      · have := (hpair_rk p).2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.2.2.1 h; omega
    have d7 : Disjoint (NE_of B0 ∪ NE_of B1 ∪ NE_of B2 ∪ NE_of B3 ∪ NE_of B5 ∪ X1 ∪ X2) VUW := hdisj _ _ fun p h1 h2 => by
      have := (hpair_rk p).2.2.2.2.2.2.2 h2
      simp only [Finset.mem_union] at h1
      rcases h1 with (((((h | h) | h) | h) | h) | h) | h
      · have := (hpair_rk p).1 h; omega
      · have := (hpair_rk p).2.1 h; omega
      · have := (hpair_rk p).2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.2.2.1 h; omega
      · have := (hpair_rk p).2.2.2.2.2.2.1 h; omega
    have hsub8 : NE_of B0 ∪ NE_of B1 ∪ NE_of B2 ∪ NE_of B3 ∪ NE_of B5 ∪ X1 ∪ X2 ∪ VUW ⊆ NE_all :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset (hNE_of_sub B0) (hNE_of_sub B1))
          (hNE_of_sub B2)) (hNE_of_sub B3)) (hNE_of_sub B5)) hX1_sub) hX2_sub) hVUW_sub
    have hc := Finset.card_le_card hsub8
    rw [Finset.card_union_of_disjoint d7, Finset.card_union_of_disjoint d6,
        Finset.card_union_of_disjoint d5, Finset.card_union_of_disjoint d4,
        Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1] at hc
    exact hc
  have hVUW_card : VUW.card = 4 := by
    have h1 : (v, u) ≠ (u, v) := fun h => huv (Prod.mk.inj h).1.symm
    have h2 : (v, u) ≠ (v, w) := fun h => huw (Prod.mk.inj h).2
    have h3 : (v, u) ≠ (w, v) := fun h => hwv (Prod.mk.inj h).1.symm
    have h4 : (u, v) ≠ (v, w) := fun h => huv (Prod.mk.inj h).1
    have h5 : (u, v) ≠ (w, v) := fun h => huw (Prod.mk.inj h).1
    have h6 : (v, w) ≠ (w, v) := fun h => hwv (Prod.mk.inj h).1.symm
    simp [VUW, h1, h2, h3, h4, h5, h6]
  have hX1c : X1.card = P0.card * P0.card := by simp [X1, hPQ_eq]
  have hX2c : X2.card = P0.card * P0.card := by simp [X2, hPQ_eq]
  have hFbackc : Fback.card = P0.card := by simp [Fback]
  have hF_le : F.card ≤ F0.card + F1.card + F2.card + F3.card + F5.card + P0.card := by
    have h1 := Finset.card_union_le (F0 ∪ F1 ∪ F2 ∪ F3 ∪ F5) Fback
    have h2 := Finset.card_union_le (F0 ∪ F1 ∪ F2 ∪ F3) F5
    have h3 := Finset.card_union_le (F0 ∪ F1 ∪ F2) F3
    have h4 := Finset.card_union_le (F0 ∪ F1) F2
    have h5 := Finset.card_union_le F0 F1
    change F.card ≤ (F0 ∪ F1 ∪ F2 ∪ F3 ∪ F5).card + Fback.card at h1
    omega
  change NE_all.card < 4 * F.card at hlt
  change 4 * F0.card ≤ (NE_of B0).card at hF0_card
  change 4 * F1.card ≤ (NE_of B1).card at hF1_card
  change 4 * F2.card ≤ (NE_of B2).card at hF2_card
  change 4 * F3.card ≤ (NE_of B3).card at hF3_card
  change 4 * F5.card ≤ (NE_of B5).card at hF5_card
  have hquad : 2 * P0.card ≤ P0.card * P0.card + 2 := by nlinarith
  omega

private lemma part1_aux [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (hnd : ∃ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 2) :
    ∃ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun u v => A u v ∧ (u, v) ∉ F)) ∧
      4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
  rcases hnd with ⟨v, hv_nd⟩
  by_cases h1 : (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 1
  · exact part1_le1 A hirr h2 h3 hsub v h1
  · have hcard2 : (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card = 2 := by omega
    rcases Finset.card_eq_two.mp hcard2 with ⟨u, w, huw, hUw⟩
    by_contra hnone
    have hfail : ∀ F : Finset (V × V),
        (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
         Acyclic (fun x y => A x y ∧ (x, y) ∉ F)) →
        (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
          4 * F.card := by
      intro F hF; by_contra hle; exact hnone ⟨F, hF, Nat.le_of_not_lt hle⟩
    by_cases hwu : A w u
    · have hnuw : ¬ A u w := no_two_cycle hirr h2 hwu
      have hUw' : Finset.univ.filter (fun x => x ≠ v ∧ ¬ A v x ∧ ¬ A x v) = {w, u} := by
        rw [hUw, Finset.pair_comm]
      exact part1_eq2_ordered A hirr h2 h3 hsub hfail v w u huw.symm hUw' hnuw
    · exact part1_eq2_ordered A hirr h2 h3 hsub hfail v u w huw hUw hwu

private lemma part2_sub [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hdeg : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 2) :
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
      intro u m hm ⟨f, _, _, hf⟩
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
          intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
        have hS'_card : S'.card < k := by
          rw [← hcard, Finset.card_map]
          have hTlt : T.card < (Finset.univ : Finset W).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTne⟩)
          simpa [W, Finset.card_univ, Fintype.card_coe] using hTlt
        rcases ih S'.card hS'_card S' rfl with ⟨F0, hF0_sub, hF0_acyc, hF0_card⟩
        let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
        let F' : Finset (W × W) := Finset.univ.filter (fun p : W × W => emb p ∈ F0)
        have hF'_card : F'.card = F0.card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            have hq' := hF0_sub hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
            exact ⟨(⟨q.1, hS'_sub hq'.1⟩, ⟨q.2, hS'_sub hq'.2.1⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
        have hNE'_card :
            (Finset.univ.filter (fun p : W × W =>
              p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
            (Finset.univ.filter (fun p : V × V =>
              p.1 ∈ S' ∧ p.2 ∈ S' ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩, Finset.mem_map.mpr ⟨p.2, hp.2.1, rfl⟩,
              fun h => hp.2.2.1 (Subtype.ext h), hp.2.2.2.1, hp.2.2.2.2⟩
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rcases Finset.mem_map.mp hq.1 with ⟨x, hxT, hxq1⟩
            rcases Finset.mem_map.mp hq.2.1 with ⟨y, hyT, hyq2⟩
            refine ⟨(x, y), ?_, Prod.ext hxq1 hyq2⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
            change x.val = q.1 at hxq1; change y.val = q.2 at hyq2
            refine ⟨hxT, hyT, fun h => hq.2.2.1 (by rw [← hxq1, ← hyq2, h]), ?_, ?_⟩
            · rw [hxq1, hyq2]; exact hq.2.2.2.1
            · rw [hxq1, hyq2]; exact hq.2.2.2.2
        refine ⟨F', ?_, ?_, ?_⟩
        · intro p hp
          have := hF0_sub (Finset.mem_filter.mp hp).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, S', Finset.mem_map,
            Function.Embedding.coeFn_mk] at this ⊢
          rcases this.1 with ⟨x, hxT, hx⟩; rcases this.2.1 with ⟨y, hyT, hy⟩
          exact ⟨Subtype.ext hx ▸ hxT, Subtype.ext hy ▸ hyT, this.2.2⟩
        · intro u m hm ⟨f, hf0, hfm, hf⟩
          apply hF0_acyc u.val m hm
          refine ⟨fun i => (f i).val, congrArg Subtype.val hf0, congrArg Subtype.val hfm,
            fun i hi => ?_⟩
          have ⟨h1, h2'', hA, hnot⟩ := hf i hi
          exact ⟨Finset.mem_map.mpr ⟨f i, h1, rfl⟩, Finset.mem_map.mpr ⟨f (i + 1), h2'', rfl⟩,
            hA, fun hmem => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
        · rw [hF'_card, hNE'_card]; exact hF0_card
      have hnd' : ∃ v : W,
          (Finset.univ.filter (fun w : W => w ≠ v ∧ ¬ A' v w ∧ ¬ A' w v)).card ≤ 2 := by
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
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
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
        refine ⟨g, by simp [g, hf0], by simp [g, hfm], fun i hi => ?_⟩
        have hi1 : i + 1 ≤ m := hi; have hi0 : i ≤ m := Nat.le_of_lt hi
        have ⟨_, _, hA, hnot⟩ := hf i hi
        simp only [g, hi0, hi1, dite_true, A']
        exact ⟨hA, fun hmem => hnot (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
      · rw [Finset.card_map, ← hNE_eq]; exact hF'_card

end Directed

end CssKostochkaAux

theorem Conjectures.CaccettaHaggkvist.CssKostochkaNondegreeThree : (by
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
        (∃ v : V, NonDeg A v ≤ 2) →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A) ∧
       ((∀ S : Finset V, S.Nonempty → ∃ v ∈ S, NonDegOn A S v ≤ 2) →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A))) := by
  classical
  intro V _ _
  dsimp only
  intro A hirr h2 h3
  constructor
  · intro hsub hnd
    exact CssKostochkaAux.part1_aux A hirr h2 h3 hsub hnd
  · intro hdeg
    rcases CssKostochkaAux.part2_sub A hirr h2 h3 hdeg Finset.univ with
      ⟨F, hF_sub, hF_acyc, hF_card⟩
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro p hp; simpa using hF_sub hp
    · intro v m hm ⟨f, hf0, hfm, hf⟩
      exact hF_acyc v m hm ⟨f, hf0, hfm, fun i hi => ⟨Finset.mem_univ _, Finset.mem_univ _, hf i hi⟩⟩
    · simpa using hF_card
