import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpl18sEndpointTransportAux

private def walkWeight {q : ℕ} (w : Fin q → Fin q → ℤ) : List (Fin q) → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => w x y + walkWeight w (y :: rest)

private lemma walkWeight_append_cons {q : ℕ} (w : Fin q → Fin q → ℤ) :
    ∀ (L₁ : List (Fin q)) (x : Fin q) (L₂ : List (Fin q)),
      walkWeight w (L₁ ++ x :: L₂) = walkWeight w (L₁ ++ [x]) + walkWeight w (x :: L₂)
  | [], _, _ => by simp [walkWeight]
  | [_], _, _ => by simp [walkWeight]
  | u :: v :: rest, x, L₂ => by
    change w u v + walkWeight w ((v :: rest) ++ x :: L₂) =
      (w u v + walkWeight w ((v :: rest) ++ [x])) + walkWeight w (x :: L₂)
    rw [walkWeight_append_cons w (v :: rest) x L₂]
    ring

private lemma walkWeight_append_singleton {q : ℕ} (w : Fin q → Fin q → ℤ)
    (L : List (Fin q)) (hL : L ≠ []) (y : Fin q) :
    walkWeight w (L ++ [y]) = walkWeight w L + w (L.getLast hL) y := by
  have hsplit : L = L.dropLast ++ [L.getLast hL] := (List.dropLast_append_getLast hL).symm
  conv_lhs => rw [hsplit, List.append_assoc]
  rw [show [L.getLast hL] ++ [y] = L.getLast hL :: [y] from rfl]
  rw [walkWeight_append_cons]
  rw [← hsplit]
  simp [walkWeight]

private lemma exists_dup_split {α : Type*} :
    ∀ (L : List α), ¬ L.Nodup → ∃ A x B C, L = A ++ x :: B ++ x :: C
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    by_cases ha : a ∈ t
    · rcases List.mem_iff_append.mp ha with ⟨B, C, rfl⟩
      exact ⟨[], a, B, C, by simp⟩
    · have ht : ¬ t.Nodup := fun htn => h (List.nodup_cons.mpr ⟨ha, htn⟩)
      rcases exists_dup_split t ht with ⟨A, x, B, C, rfl⟩
      exact ⟨a :: A, x, B, C, by simp⟩

private def cyclePerm {α : Type*} [DecidableEq α] : List α → Equiv.Perm α
  | [] => 1
  | [_] => 1
  | x :: y :: rest => Equiv.swap x y * cyclePerm (y :: rest)

private lemma cyclePerm_of_not_mem {α : Type*} [DecidableEq α] :
    ∀ (L : List α) {z : α}, z ∉ L → cyclePerm L z = z
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: rest, z, hz => by
    have hzx : z ≠ x := fun h => hz (by simp [h])
    have hzy : z ≠ y := fun h => hz (by simp [h])
    have hz' : z ∉ y :: rest := fun h => hz (List.mem_cons_of_mem x h)
    simp only [cyclePerm, Equiv.Perm.mul_apply, cyclePerm_of_not_mem (y :: rest) hz']
    exact Equiv.swap_apply_of_ne_of_ne hzx hzy

private lemma cyclePerm_getLast {α : Type*} [DecidableEq α] :
    ∀ (x : α) (rest : List α), (x :: rest).Nodup →
      cyclePerm (x :: rest) ((x :: rest).getLast (List.cons_ne_nil _ _)) = x
  | x, [], _ => rfl
  | x, y :: r, hnodup => by
    have hnodup' : (y :: r).Nodup := (List.nodup_cons.mp hnodup).2
    have hih := cyclePerm_getLast y r hnodup'
    simp only [List.getLast_cons_cons, cyclePerm, Equiv.Perm.mul_apply, hih, Equiv.swap_apply_right]

private def adjDiff {α : Type*} (g : α → α → ℤ) : List α → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (g x y - g x x) + adjDiff g (y :: rest)

private lemma sum_cyclePerm_diff {α : Type*} [Fintype α] [DecidableEq α] (g : α → α → ℤ) :
    ∀ (x : α) (rest : List α), (x :: rest).Nodup →
      ∑ j : α, (g j (cyclePerm (x :: rest) j) - g j j) =
        adjDiff g (x :: rest) +
          (g ((x :: rest).getLast (List.cons_ne_nil _ _)) x -
            g ((x :: rest).getLast (List.cons_ne_nil _ _))
              ((x :: rest).getLast (List.cons_ne_nil _ _)))
  | x, [], _ => by simp [cyclePerm, adjDiff]
  | x, y :: r, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hxnotmem, hnodup'⟩
    have hih := sum_cyclePerm_diff g y r hnodup'
    let σ₁ := cyclePerm (y :: r)
    let σ := cyclePerm (x :: y :: r)
    let z := (y :: r).getLast (List.cons_ne_nil _ _)
    have hzmem : z ∈ y :: r := List.getLast_mem (List.cons_ne_nil _ _)
    have hxz : x ≠ z := fun h => hxnotmem (h ▸ hzmem)
    have hσ₁x : σ₁ x = x := cyclePerm_of_not_mem (y :: r) hxnotmem
    have hσ₁z : σ₁ z = y := cyclePerm_getLast y r hnodup'
    have hσx : σ x = y := by
      change Equiv.swap x y (σ₁ x) = y
      rw [hσ₁x, Equiv.swap_apply_left]
    have hσz : σ z = x := by
      change Equiv.swap x y (σ₁ z) = x
      rw [hσ₁z, Equiv.swap_apply_right]
    have hdiff :
        (∑ j : α, (g j (σ j) - g j j)) - (∑ j : α, (g j (σ₁ j) - g j j)) =
          (g x y - g x x) + (g z x - g z y) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : α, (g j (σ j) - g j j) - (g j (σ₁ j) - g j j) =
          (if j = x then g x y - g x x else 0) + (if j = z then g z x - g z y else 0) := by
        intro j
        by_cases hjx : j = x
        · subst hjx; simp [hxz, hσx, hσ₁x]
        · by_cases hjz : j = z
          · subst hjz; simp [hxz.symm, hσz, hσ₁z]
          · have hne_x : σ₁ j ≠ x := fun h => hjx (σ₁.injective (h.trans hσ₁x.symm))
            have hne_y : σ₁ j ≠ y := fun h => hjz (σ₁.injective (h.trans hσ₁z.symm))
            have hσj : σ j = σ₁ j := by
              change Equiv.swap x y (σ₁ j) = σ₁ j
              exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
            simp [hjx, hjz, hσj]
      simp [hterm, Finset.sum_add_distrib]
    change ∑ j : α, (g j (σ j) - g j j) = (g x y - g x x) + adjDiff g (y :: r) + (g z x - g z z)
    have hih' : ∑ j : α, (g j (σ₁ j) - g j j) = adjDiff g (y :: r) + (g z y - g z z) := hih
    linarith

private lemma walk_decompose {q n : ℕ} (a b : Fin n → Fin q) (c : Fin q → Fin q → ℕ)
    (hc0 : ∀ i, c i i = 0) (hcsym : ∀ i j, c i j = c j i)
    (hctri : ∀ i j k, c i k ≤ c i j + c j k)
    (s : Equiv.Perm (Fin n)) :
    let w : Fin q → Fin q → ℤ := fun x y =>
      if ∃ i : Fin n, b (s i) = x ∧ a i = y then -(c x y : ℤ) else (c x y : ℤ)
    let g : Fin n → Fin n → ℤ := fun i j => (c (a i) (b (s j)) : ℤ)
    ∀ (rest : List (Fin q)) (u : Fin q),
      (c u ((u :: rest).getLast (List.cons_ne_nil _ _)) : ℤ) ≤ walkWeight w (u :: rest) ∨
      ∃ (i₀ : Fin n) (I : List (Fin n)),
        ((i₀ :: I).map (fun i => b (s i))).Sublist (u :: rest).dropLast ∧
        (c u (b (s i₀)) : ℤ) + adjDiff g (i₀ :: I) -
          (c (a ((i₀ :: I).getLast (List.cons_ne_nil _ _)))
             (b (s ((i₀ :: I).getLast (List.cons_ne_nil _ _)))) : ℤ) +
          (c (a ((i₀ :: I).getLast (List.cons_ne_nil _ _)))
             ((u :: rest).getLast (List.cons_ne_nil _ _)) : ℤ) ≤
          walkWeight w (u :: rest) := by
  classical
  intro w g rest
  induction rest with
  | nil =>
    intro u
    left
    simp [walkWeight, hc0]
  | cons y r ih =>
    intro u
    have hdrop : (u :: y :: r).dropLast = u :: (y :: r).dropLast := rfl
    have hlast : (u :: y :: r).getLast (List.cons_ne_nil _ _) =
        (y :: r).getLast (List.cons_ne_nil _ _) := rfl
    have hweight : walkWeight w (u :: y :: r) = w u y + walkWeight w (y :: r) := rfl
    rw [hdrop, hlast, hweight]
    by_cases hback : ∃ i : Fin n, b (s i) = u ∧ a i = y
    · rcases hback with ⟨i, hbi, hai⟩
      have hw : w u y = -(c (a i) (b (s i)) : ℤ) := by
        simp only [w, show ∃ j : Fin n, b (s j) = u ∧ a j = y from ⟨i, hbi, hai⟩, ↓reduceIte]
        rw [← hbi, ← hai, hcsym]
      rcases ih y with hleft | ⟨i₀, I, hsub, hbound⟩
      · right
        refine ⟨i, [], ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, hbi]
          exact List.Sublist.cons_cons u (List.nil_sublist _)
        · simp only [List.getLast_singleton, adjDiff, hw, hbi, hai, hc0, Nat.cast_zero]
          linarith
      · right
        refine ⟨i, i₀ :: I, ?_, ?_⟩
        · simp only [List.map_cons, hbi]
          exact List.Sublist.cons_cons u hsub
        · simp only [List.getLast_cons_cons, adjDiff, g, hw, hbi, hai, hc0, Nat.cast_zero]
          linarith
    · have hw : w u y = (c u y : ℤ) := by
        simp only [w, hback, ↓reduceIte]
      rcases ih y with hleft | ⟨i₀, I, hsub, hbound⟩
      · left
        have htri : (c u ((y :: r).getLast (List.cons_ne_nil _ _)) : ℤ) ≤
            (c u y : ℤ) + (c y ((y :: r).getLast (List.cons_ne_nil _ _)) : ℤ) := by
          exact_mod_cast hctri u y ((y :: r).getLast (List.cons_ne_nil _ _))
        linarith
      · right
        refine ⟨i₀, I, List.Sublist.cons u hsub, ?_⟩
        have htri : (c u (b (s i₀)) : ℤ) ≤ (c u y : ℤ) + (c y (b (s i₀)) : ℤ) := by
          exact_mod_cast hctri u y (b (s i₀))
        linarith

private lemma simple_cycle_nonneg {q n : ℕ} (a b : Fin n → Fin q) (c : Fin q → Fin q → ℕ)
    (hc0 : ∀ i, c i i = 0) (hcsym : ∀ i j, c i j = c j i)
    (hctri : ∀ i j k, c i k ≤ c i j + c j k)
    (s : Equiv.Perm (Fin n))
    (hs_min : ∀ t : Equiv.Perm (Fin n),
      ∑ i : Fin n, (c (a i) (b (s i)) : ℤ) ≤ ∑ i : Fin n, (c (a i) (b (t i)) : ℤ)) :
    let w : Fin q → Fin q → ℤ := fun x y =>
      if ∃ i : Fin n, b (s i) = x ∧ a i = y then -(c x y : ℤ) else (c x y : ℤ)
    ∀ (u : Fin q) (rest : List (Fin q)), (u :: rest).Nodup →
      0 ≤ walkWeight w ((u :: rest) ++ [u]) := by
  classical
  intro w u rest hnodup
  have hdec := walk_decompose a b c hc0 hcsym hctri s (rest ++ [u]) u
  have hlast : (u :: (rest ++ [u])).getLast (List.cons_ne_nil _ _) = u :=
    List.getLast_append_singleton (u :: rest)
  have hdrop : (u :: (rest ++ [u])).dropLast = u :: rest := by
    rw [show u :: (rest ++ [u]) = (u :: rest) ++ [u] from rfl]
    exact List.dropLast_concat
  rw [hlast, hdrop] at hdec
  rcases hdec with hleft | ⟨i₀, I, hsub, hbound⟩
  · rw [hc0] at hleft
    exact_mod_cast hleft
  · have hmap_nodup : ((i₀ :: I).map (fun i => b (s i))).Nodup := hnodup.sublist hsub
    have hI_nodup : (i₀ :: I).Nodup := List.Nodup.of_map _ hmap_nodup
    let g : Fin n → Fin n → ℤ := fun i j => (c (a i) (b (s j)) : ℤ)
    let σ := cyclePerm (i₀ :: I)
    have hsum_eq := sum_cyclePerm_diff g i₀ I hI_nodup
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, (g j (σ j) - g j j) := by
      rw [Finset.sum_sub_distrib]
      have hmin := hs_min (s * σ)
      simp only [Equiv.Perm.mul_apply] at hmin
      exact sub_nonneg.mpr hmin
    let last := (i₀ :: I).getLast (List.cons_ne_nil _ _)
    have htri : (c (a last) (b (s i₀)) : ℤ) ≤ (c (a last) u : ℤ) + (c u (b (s i₀)) : ℤ) := by
      exact_mod_cast hctri (a last) u (b (s i₀))
    change 0 ≤ walkWeight w (u :: (rest ++ [u]))
    have hsum_eq' : ∑ j : Fin n, (g j (σ j) - g j j) =
        adjDiff g (i₀ :: I) + ((c (a last) (b (s i₀)) : ℤ) - (c (a last) (b (s last)) : ℤ)) := hsum_eq
    linarith

private lemma cycle_nonneg {q : ℕ} (w : Fin q → Fin q → ℤ)
    (hsimple : ∀ (u : Fin q) (rest : List (Fin q)), (u :: rest).Nodup →
      0 ≤ walkWeight w ((u :: rest) ++ [u])) :
    ∀ (k : ℕ) (u : Fin q) (rest : List (Fin q)), (u :: rest).length ≤ k →
      0 ≤ walkWeight w ((u :: rest) ++ [u]) := by
  intro k
  induction k with
  | zero =>
    intro u rest hlen
    simp at hlen
  | succ k ih =>
    intro u rest hlen
    by_cases hnd : (u :: rest).Nodup
    · exact hsimple u rest hnd
    · rcases exists_dup_split (u :: rest) hnd with ⟨A, x, B, C, heq⟩
      have hlen_split : (u :: rest).length = A.length + B.length + C.length + 2 := by
        rw [heq]; simp; omega
      have hB_len : (x :: B).length ≤ k := by simp; omega
      have hB_nonneg : 0 ≤ walkWeight w ((x :: B) ++ [x]) := ih x B hB_len
      cases A with
      | nil =>
        simp only [List.nil_append] at heq
        have hxu : u = x := by
          have := congrArg List.head? heq
          simpa using this
        subst hxu
        have hrest : rest = B ++ u :: C := by
          have := congrArg List.tail heq
          simpa using this
        subst hrest
        have hC_len : (u :: C).length ≤ k := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hC_nonneg : 0 ≤ walkWeight w ((u :: C) ++ [u]) := ih u C hC_len
        have hdecomp : walkWeight w ((u :: (B ++ u :: C)) ++ [u]) =
            walkWeight w ((u :: B) ++ [u]) + walkWeight w ((u :: C) ++ [u]) := by
          have h1 : (u :: (B ++ u :: C)) ++ [u] = (u :: B) ++ u :: (C ++ [u]) := by simp
          rw [h1, walkWeight_append_cons w (u :: B) u (C ++ [u])]
          rfl
        rw [hdecomp]
        linarith
      | cons a A' =>
        simp only [List.cons_append] at heq
        have hau : u = a := by
          have := congrArg List.head? heq
          simpa using this
        subst hau
        have hrest : rest = A' ++ x :: B ++ x :: C := by
          have := congrArg List.tail heq
          simpa using this
        subst hrest
        have hAC_len : (u :: (A' ++ x :: C)).length ≤ k := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hAC_nonneg : 0 ≤ walkWeight w ((u :: (A' ++ x :: C)) ++ [u]) :=
          ih u (A' ++ x :: C) hAC_len
        have h1 : walkWeight w ((u :: (A' ++ x :: B ++ x :: C)) ++ [u]) =
            walkWeight w ((u :: A') ++ [x]) + walkWeight w ((x :: B) ++ [x]) +
              walkWeight w (x :: (C ++ [u])) := by
          have hs1 : (u :: (A' ++ x :: B ++ x :: C)) ++ [u] =
              (u :: A') ++ x :: (B ++ x :: (C ++ [u])) := by simp
          have hs2 : x :: (B ++ x :: (C ++ [u])) = (x :: B) ++ x :: (C ++ [u]) := by simp
          rw [hs1, walkWeight_append_cons w (u :: A') x (B ++ x :: (C ++ [u])), hs2,
              walkWeight_append_cons w (x :: B) x (C ++ [u])]
          ring
        have h2 : walkWeight w ((u :: (A' ++ x :: C)) ++ [u]) =
            walkWeight w ((u :: A') ++ [x]) + walkWeight w (x :: (C ++ [u])) := by
          have hs : (u :: (A' ++ x :: C)) ++ [u] = (u :: A') ++ x :: (C ++ [u]) := by simp
          rw [hs, walkWeight_append_cons w (u :: A') x (C ++ [u])]
        linarith

private lemma shorten_walk {q : ℕ} (w : Fin q → Fin q → ℤ)
    (hcyc : ∀ (u : Fin q) (rest : List (Fin q)), 0 ≤ walkWeight w ((u :: rest) ++ [u])) :
    ∀ (k : ℕ) (P : List (Fin q)) (hP : P ≠ []), P.length ≤ k →
      ∃ (P' : List (Fin q)) (hP' : P' ≠ []),
        P'.Nodup ∧ P'.getLast hP' = P.getLast hP ∧ walkWeight w P' ≤ walkWeight w P := by
  intro k
  induction k with
  | zero =>
    intro P hP hlen
    cases P with
    | nil => exact absurd rfl hP
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro P hP hlen
    by_cases hnd : P.Nodup
    · exact ⟨P, hP, hnd, rfl, le_rfl⟩
    · rcases exists_dup_split P hnd with ⟨A, x, B, C, hPeq⟩
      let P₁ := A ++ x :: C
      have hP₁_ne : P₁ ≠ [] := by simp [P₁]
      have hP₁_len : P₁.length ≤ k := by
        have : P.length = A.length + B.length + C.length + 2 := by rw [hPeq]; simp; omega
        simp only [P₁, List.length_append, List.length_cons]
        omega
      have hlast_eq : P₁.getLast hP₁_ne = P.getLast hP := by
        have h1 : P = (A ++ x :: B) ++ (x :: C) := by simp [hPeq]
        have hxc : x :: C ≠ [] := List.cons_ne_nil _ _
        calc P₁.getLast hP₁_ne
            = (x :: C).getLast hxc := List.getLast_append_of_ne_nil hP₁_ne hxc
          _ = P.getLast hP := by simp [h1]
      have hw_le : walkWeight w P₁ ≤ walkWeight w P := by
        have hB_nonneg : 0 ≤ walkWeight w ((x :: B) ++ [x]) := hcyc x B
        have h1 : walkWeight w P =
            walkWeight w (A ++ [x]) + walkWeight w ((x :: B) ++ [x]) + walkWeight w (x :: C) := by
          have hs1 : P = A ++ x :: (B ++ x :: C) := by rw [hPeq]; simp
          have hs2 : x :: (B ++ x :: C) = (x :: B) ++ x :: C := by simp
          rw [hs1, walkWeight_append_cons w A x (B ++ x :: C), hs2,
              walkWeight_append_cons w (x :: B) x C]
          ring
        have h2 : walkWeight w P₁ = walkWeight w (A ++ [x]) + walkWeight w (x :: C) :=
          walkWeight_append_cons w A x C
        linarith
      rcases ih P₁ hP₁_ne hP₁_len with ⟨P', hP', hnd', hlast', hw'⟩
      exact ⟨P', hP', hnd', hlast'.trans hlast_eq, le_trans hw' hw_le⟩

private def bfDist {q : ℕ} [NeZero q] (w : Fin q → Fin q → ℤ) : ℕ → Fin q → ℤ
  | 0, _ => 0
  | k + 1, y => min (bfDist w k y)
      (Finset.univ.inf' Finset.univ_nonempty (fun x => bfDist w k x + w x y))

private lemma bfDist_step_le {q : ℕ} [NeZero q] (w : Fin q → Fin q → ℤ) (k : ℕ) (y : Fin q) :
    bfDist w (k + 1) y ≤ bfDist w k y :=
  min_le_left _ _

private lemma bfDist_mono {q : ℕ} [NeZero q] (w : Fin q → Fin q → ℤ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (y : Fin q) : bfDist w k₂ y ≤ bfDist w k₁ y := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (bfDist_step_le w _ y) ih

private lemma bfDist_le_edge {q : ℕ} [NeZero q] (w : Fin q → Fin q → ℤ)
    (k : ℕ) (x y : Fin q) : bfDist w (k + 1) y ≤ bfDist w k x + w x y :=
  le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ x))

private lemma bfDist_le_walk {q : ℕ} [NeZero q] (w : Fin q → Fin q → ℤ) :
    ∀ (k : ℕ) (P : List (Fin q)) (hP : P ≠ []), P.length ≤ k + 1 →
      bfDist w k (P.getLast hP) ≤ walkWeight w P := by
  intro k
  induction k with
  | zero =>
    intro P hP hlen
    cases P with
    | nil => exact absurd rfl hP
    | cons a t =>
      cases t with
      | nil => simp [bfDist, walkWeight]
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro P hP hlen
    cases hPdrop : P.dropLast with
    | nil =>
      have hlen1 : P.length = 1 := by
        have := List.length_dropLast (xs := P)
        rw [hPdrop] at this
        simp only [List.length_nil] at this
        have hpos : 0 < P.length := List.length_pos_of_ne_nil hP
        omega
      cases P with
      | nil => exact absurd rfl hP
      | cons a t =>
        cases t with
        | nil =>
          calc bfDist w (k + 1) a ≤ bfDist w 0 a := bfDist_mono w (Nat.zero_le _) a
            _ = walkWeight w [a] := by simp [bfDist, walkWeight]
        | cons _ _ => simp at hlen1
    | cons u rest =>
      have hP₀_ne : P.dropLast ≠ [] := by rw [hPdrop]; exact List.cons_ne_nil _ _
      have hPeq : P = P.dropLast ++ [P.getLast hP] := (List.dropLast_append_getLast hP).symm
      have hP₀_len : P.dropLast.length ≤ k + 1 := by
        have := List.length_dropLast (xs := P)
        omega
      have hih := ih P.dropLast hP₀_ne hP₀_len
      have hw : walkWeight w P =
          walkWeight w P.dropLast + w (P.dropLast.getLast hP₀_ne) (P.getLast hP) := by
        conv_lhs => rw [hPeq]
        exact walkWeight_append_singleton w P.dropLast hP₀_ne (P.getLast hP)
      rw [hw]
      exact le_trans (bfDist_le_edge w k (P.dropLast.getLast hP₀_ne) (P.getLast hP))
        (Int.add_le_add_right hih _)

private lemma exists_walk_bfDist {q : ℕ} [NeZero q] (w : Fin q → Fin q → ℤ) :
    ∀ (k : ℕ) (y : Fin q),
      ∃ (P : List (Fin q)) (hP : P ≠ []), P.getLast hP = y ∧ walkWeight w P ≤ bfDist w k y := by
  intro k
  induction k with
  | zero =>
    intro y
    exact ⟨[y], List.cons_ne_nil _ _, rfl, by simp [bfDist, walkWeight]⟩
  | succ k ih =>
    intro y
    let m := Finset.univ.inf' Finset.univ_nonempty (fun x => bfDist w k x + w x y)
    change ∃ (P : List (Fin q)) (hP : P ≠ []), P.getLast hP = y ∧ walkWeight w P ≤ min (bfDist w k y) m
    by_cases hle : bfDist w k y ≤ m
    · rw [min_eq_left hle]
      exact ih y
    · rw [min_eq_right (le_of_not_ge hle)]
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x => bfDist w k x + w x y) with
        ⟨x, _, hmx⟩
      rcases ih x with ⟨P, hP, hlast, hw⟩
      refine ⟨P ++ [y], List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil _ _),
        List.getLast_append_singleton P, ?_⟩
      rw [walkWeight_append_singleton w P hP y, hlast]
      change walkWeight w P + w x y ≤ Finset.univ.inf' Finset.univ_nonempty (fun x => bfDist w k x + w x y)
      rw [hmx]
      exact Int.add_le_add_right hw _

end Hpl18sEndpointTransportAux

open Hpl18sEndpointTransportAux in
theorem Conjectures.Goldbach.Hpl18sEndpointTransport : (by
  classical
  exact
    ∀ (q n : ℕ) (a b : Fin n → Fin q) (c : Fin q → Fin q → ℕ),
    (∀ i, c i i = 0) → (∀ i j, c i j = c j i) →
    (∀ i j k, c i k ≤ c i j + c j k) →
    let ok := fun F : Fin q → ℤ => ∀ i j, F j - F i ≤ (c i j : ℤ)
    let W := fun F : Fin q → ℤ => ∑ i : Fin n, (F (b i) - F (a i))
    let C := fun s : Equiv.Perm (Fin n) => ∑ i : Fin n, (c (a i) (b (s i)) : ℤ)
    ∃ s : Equiv.Perm (Fin n), ∃ F : Fin q → ℤ, ok F ∧ W F = C s ∧
      (∀ t : Equiv.Perm (Fin n), C s ≤ C t) ∧ (∀ G : Fin q → ℤ, ok G → W G ≤ W F)) := by
  classical
  intro q n a b c hc0 hcsym hctri ok W C
  -- Weak duality: for any ok G and any permutation t, W G ≤ C t
  have hweak : ∀ (G : Fin q → ℤ) (t : Equiv.Perm (Fin n)), ok G → W G ≤ C t := by
    intro G t hG
    have hW : W G = ∑ i : Fin n, (G (b (t i)) - G (a i)) := by
      simp only [W, Finset.sum_sub_distrib]
      congr 1
      exact (Equiv.sum_comp t (fun j => G (b j))).symm
    rw [hW]
    exact Finset.sum_le_sum fun i _ => hG (a i) (b (t i))
  -- Handle q = 0 separately
  cases q with
  | zero =>
    refine ⟨1, Fin.elim0, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · cases n with
      | zero => simp [W, C]
      | succ _ => exact Fin.elim0 (a 0)
    · intro t
      cases n with
      | zero => simp [C]
      | succ _ => exact Fin.elim0 (a 0)
    · intro G hG
      cases n with
      | zero => simp [W]
      | succ _ => exact Fin.elim0 (a 0)
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    -- Pick optimal permutation s minimizing C s via Nat.find
    let P_s : ℕ → Prop := fun m => ∃ s : Equiv.Perm (Fin n), ∑ i : Fin n, c (a i) (b (s i)) = m
    have hPs_ne : ∃ m, P_s m := ⟨∑ i : Fin n, c (a i) (b ((1 : Equiv.Perm (Fin n)) i)), 1, rfl⟩
    rcases Nat.find_spec hPs_ne with ⟨s, hs_val⟩
    have hs_min : ∀ t : Equiv.Perm (Fin n), C s ≤ C t := by
      intro t
      have hle_nat : ∑ i : Fin n, c (a i) (b (s i)) ≤ ∑ i : Fin n, c (a i) (b (t i)) := by
        rw [hs_val]
        exact Nat.find_min' hPs_ne ⟨t, rfl⟩
      have hle_int : ((∑ i : Fin n, c (a i) (b (s i)) : ℕ) : ℤ) ≤
          ((∑ i : Fin n, c (a i) (b (t i)) : ℕ) : ℤ) := Int.ofNat_le.mpr hle_nat
      rw [Nat.cast_sum, Nat.cast_sum] at hle_int
      exact hle_int
    -- Define residual graph weight w and Bellman-Ford potential F
    let w : Fin (q' + 1) → Fin (q' + 1) → ℤ := fun x y =>
      if ∃ i : Fin n, b (s i) = x ∧ a i = y then -(c x y : ℤ) else (c x y : ℤ)
    have hsimple := simple_cycle_nonneg a b c hc0 hcsym hctri s hs_min
    have hcyc : ∀ (u : Fin (q' + 1)) (rest : List (Fin (q' + 1))),
        0 ≤ walkWeight w ((u :: rest) ++ [u]) :=
      fun u rest => cycle_nonneg w hsimple (u :: rest).length u rest le_rfl
    let F : Fin (q' + 1) → ℤ := bfDist w (q' + 1)
    have hF_edge : ∀ x y : Fin (q' + 1), F y - F x ≤ w x y := by
      intro x y
      rcases exists_walk_bfDist w (q' + 1) x with ⟨P, hP, hlast, hP_le⟩
      let P₁ := P ++ [y]
      have hP₁_ne : P₁ ≠ [] := List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil _ _)
      have hP₁_last : P₁.getLast hP₁_ne = y := List.getLast_append_singleton P
      have hP₁_w : walkWeight w P₁ = walkWeight w P + w x y := by
        rw [walkWeight_append_singleton w P hP y, hlast]
      rcases shorten_walk w hcyc P₁.length P₁ hP₁_ne le_rfl with
        ⟨P', hP', hnd', hlast', hw'⟩
      have hlen' : P'.length ≤ q' + 1 := by
        simpa using hnd'.length_le_card
      have hdist_le : F y ≤ walkWeight w P' := by
        have h := bfDist_le_walk w (q' + 1) P' hP' (Nat.le_succ_of_le hlen')
        rwa [hlast', hP₁_last] at h
      linarith
    have hokF : ok F := by
      intro x y
      have h1 := hF_edge x y
      have hw_le : w x y ≤ (c x y : ℤ) := by
        simp only [w]
        split_ifs <;> omega
      linarith
    have hWF_eq : W F = C s := by
      have hW : W F = ∑ i : Fin n, (F (b (s i)) - F (a i)) := by
        simp only [W, Finset.sum_sub_distrib]
        congr 1
        exact (Equiv.sum_comp s (fun j => F (b j))).symm
      rw [hW]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : F (b (s i)) - F (a i) ≤ (c (a i) (b (s i)) : ℤ) := hokF (a i) (b (s i))
      have hge : F (a i) - F (b (s i)) ≤ w (b (s i)) (a i) := hF_edge (b (s i)) (a i)
      have hw : w (b (s i)) (a i) = -(c (a i) (b (s i)) : ℤ) := by
        simp only [w, show ∃ j : Fin n, b (s j) = b (s i) ∧ a j = a i from ⟨i, rfl, rfl⟩, ↓reduceIte]
        rw [hcsym]
      linarith
    refine ⟨s, F, hokF, hWF_eq, hs_min, fun G hG => ?_⟩
    rw [hWF_eq]
    exact hweak G s hG
