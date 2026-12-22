import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Construction

namespace SixBridge.Layers
open HamOdd HamOdd.Thin Equiv Finset
variable {X : Type} [Fintype X] {T : Perm X} {U : Finset X}
  {lo hi : X → ℤ}

lemma spread (ht : T.IsCycleOn Set.univ) (wrap : ∀ x, hi x = lo (T x))
    (plain : ∀ x, x ∉ U → lo x = hi x) {z : X} (_hz : z ∈ U)
    (seeds : ∀ x ∈ U, lo x = lo z) : ∀ x y, lo x = lo y := by
  have all (x : X) : lo x = lo z := by
    obtain ⟨n,e⟩ := ht.exists_pow_eq' Set.finite_univ (Set.mem_univ x) (Set.mem_univ z)
    induction n generalizing x with
    | zero =>
      simp at e
      rw [e]
    | succ n ih =>
      by_cases h : x ∈ U
      · exact seeds x h
      rw [plain _ h,wrap]
      rw [pow_succ,Perm.mul_apply] at e
      exact ih _ e
  exact fun x y => (all x).trans (all y).symm

omit [Fintype X] in
lemma through (wrap : ∀ x, hi x = lo (T x)) (plain : ∀ x, x ∉ U → lo x = hi x)
    {a b : X} (gap : Gap T U a b) : hi a = lo b := by
  obtain ⟨n,rfl,h⟩ := gap
  rw [wrap]
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply,← wrap ((T ^ i) (T a)),← plain _ (h i (by omega))]
    exact ih (fun j hj => h j (by omega))

lemma around (ht : T.IsCycleOn Set.univ) {z : X} {w : List X}
    (order : w.Pairwise (fun a b => place T z a < place T z b))
    (mem : ∀ x, x ∈ w ↔ x ∈ U) :
    List.IsChain (Gap T U) (w ++ [z]) := by
  rw [List.isChain_iff_getElem]
  intro i h
  simp at h
  rw [List.getElem_append_left (by omega : i < w.length)]
  by_cases e : i+1 < w.length
  · rw [List.getElem_append_left e]
    exact next_gap ht order mem e
  · have a : w.length = i+1 := by omega
    rw [List.getElem_append_right (by omega : w.length ≤ i+1)]
    simpa [a] using last_gap ht order mem (i:=i) (by omega) a

lemma order_marks (ht : T.IsCycleOn Set.univ) (f : ℕ → X) (l : List ℕ)
    (dist : ((0::l).map f).Nodup) (mem : ∀ x, x ∈ (0::l).map f ↔ x ∈ U) :
    ∃ k, k.Perm l ∧ List.IsChain (fun i j => Gap T U (f i) (f j)) (0::k ++ [0]) := by
  let rank (i) := place T (f 0) (f i)
  let cmp (i j : ℕ) := decide (rank i ≤ rank j)
  let k := l.mergeSort cmp
  have pk : k.Perm l := List.mergeSort_perm _ _
  have pl : ((0::k).map f).Perm ((0::l).map f) := (pk.cons 0).map _
  have sorted : k.Pairwise (fun i j => rank i ≤ rank j) := by
    have t : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp only [cmp,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have u : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    exact (List.pairwise_mergeSort t u l).imp (fun e => of_decide_eq_true e)
  have weak : (0::k).Pairwise (fun i j => rank i ≤ rank j) := by
    rw [List.pairwise_cons]
    exact ⟨fun j _ => by simp [rank,place_self ht],sorted⟩
  have ord : ((0::k).map f).Pairwise (fun a b => place T (f 0) a < place T (f 0) b) := by
    have a : ((0::k).map f).Pairwise (fun a b => place T (f 0) a ≤ place T (f 0) b) :=
      List.pairwise_map.mpr weak
    have b : ((0::k).map f).Pairwise (· ≠ ·) := pl.symm.nodup dist
    exact (a.and b).imp (fun h => lt_of_le_of_ne h.1 ((place_injective ht _).ne h.2))
  refine ⟨k,pk,?_⟩
  rw [← List.isChain_map f (R:=Gap T U),List.map_append,List.map_singleton]
  exact around ht ord (fun x => pl.mem_iff.trans (mem x))

end SixBridge.Layers
