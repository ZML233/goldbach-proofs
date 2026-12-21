module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.CoreStarCuts

section

public section


namespace DiameterSix.UniformLeafColoring
open Classical Finset SimpleGraph Graph CoreStarCuts
open scoped BigOperators
noncomputable section

variable {U V K R : Type*} [Fintype U] [Fintype V] [Fintype K] [CommRing R]

abbrev extend (G : SimpleGraph U) (r : ℕ) :=
  attachLeaves G (Prod.fst : U × Fin r → U)

private theorem spin_proper (G : SimpleGraph U) (a : K → R) :
    spinEval G a (fun _ => (-1 : R)) = chromaticEval G a := by
  unfold spinEval chromaticEval
  apply sum_congr rfl
  intro c _
  by_cases good : ∀ u v, G.Adj u v → c u ≠ c v
  · have edge (e : Sym2 U) (he : e ∈ G.edgeFinset) : ¬ (e.map c).IsDiag := by
      induction e using Sym2.ind with
      | _ u v =>
        have h := good u v (mem_edgeFinset.mp he)
        simpa using h
    rw [if_pos good]
    have hp : (∏ e ∈ G.edgeFinset, (1 + if (e.map c).IsDiag then (-1 : R) else 0)) = 1 := by
      apply prod_eq_one
      intro e he
      simp [edge e he]
    rw [hp, mul_one]
  · push_neg at good
    obtain ⟨u,v,h,e⟩ := good
    have bad : (Sym2.map c s(u,v)).IsDiag := by simpa using e
    have mem : s(u,v) ∈ G.edgeFinset := mem_edgeFinset.mpr h
    have zero : (∏ d ∈ G.edgeFinset, (1 + if (d.map c).IsDiag then (-1 : R) else 0)) = 0 :=
      prod_eq_zero mem (by rw [if_pos bad]; simp)
    rw [zero, mul_zero, if_neg (fun hh => hh u v h e)]

private theorem spin_uniform (G : SimpleGraph U) (r : ℕ) (a : K → R) :
    chromaticEval (extend G r) a =
      chromaticEval G (fun i => a i * ((∑ j, a j) - a i)^r) := by
  classical
  rw [← spin_proper, ← spin_proper, spin_attachLeaves]
  apply sum_congr rfl
  intro c _
  simp [Fintype.prod_prod_type, prod_mul_distrib, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm]

private theorem map_coloring (G : SimpleGraph U) {S : Type*} [CommRing S]
    (φ : R →+* S) (x : K → R) :
    φ (chromaticEval G x) = chromaticEval G (fun i => φ (x i)) := by
  unfold chromaticEval
  rw [map_sum]
  apply sum_congr rfl
  intro c _
  split <;> simp [map_prod]

theorem preserve {G : SimpleGraph U} {H : SimpleGraph V} (r : ℕ)
    (he : OrdinaryCSFEq G H) : OrdinaryCSFEq (extend G r) (extend H r) := by
  intro n
  rw [spin_uniform, spin_uniform]
  let w (i : Fin n) : MvPolynomial (Fin n) ℚ :=
    MvPolynomial.X i * ((∑ j : Fin n, MvPolynomial.X j) - MvPolynomial.X i)^r
  let φ := (MvPolynomial.aeval w : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ).toRingHom
  have hh := congrArg φ (he n)
  have hφ (i : Fin n) : φ (MvPolynomial.X i) = w i := MvPolynomial.aeval_X w i
  change chromaticEval G w = chromaticEval H w
  simpa only [map_coloring, hφ] using hh

private theorem block_at_sizes (G : SimpleGraph U) {L : Type*} [Fintype L]
    (parent : L → U) (z : ℕ → R) :
    coreSum G parent (fun k _ => z k) =
      ((cutShapes G).map (fun part => (part.map z).prod)).sum := by
  classical
  let E := G.edgeFinset
  unfold coreSum
  calc
    _ = ∑ D ∈ E.powerset, ((componentSizes (G.deleteEdges (D : Set (Sym2 U)))).map z).prod := by
      apply sum_bij (fun F _ => E \ F)
      · intro F _
        exact mem_powerset.mpr sdiff_subset
      · intro F hF F' hF' h
        have eF : E \ (E \ F) = F := Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF)
        have eF' : E \ (E \ F') = F' := Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF')
        exact eF.symm.trans ((congrArg (fun a => E \ a) h).trans eF')
      · intro D hD
        exact ⟨E \ D, mem_powerset.mpr sdiff_subset,
          Finset.sdiff_sdiff_eq_self (mem_powerset.mp hD)⟩
      · intro F hF
        rw [delete_complement_eq_retained F (mem_powerset.mp hF)]
        simp only [blocks, componentSizes, Multiset.map_map, Function.comp_def, vertices, Finset.prod]
    _ = _ := by simp only [cutShapes, componentSizes, sum_eq_multiset_sum, Multiset.map_map, Function.comp_def, E] <;> rfl

private theorem uniform_leaves (T : SimpleGraph U) (r : ℕ) (c : T.ConnectedComponent) :
    leaves T (Prod.fst : U × Fin r → U) c = vertices T c * r := by
  classical
  have h :
      (univ.filter (fun l : U × Fin r => T.connectedComponentMk l.1 = c)) =
      (univ.filter (fun u : U => T.connectedComponentMk u = c)).product (univ : Finset (Fin r)) := by
    ext l
    simp
  simp [leaves, vertices, h, Finset.card_product]

private def encode (r : ℕ) (z : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n % (r+1) = 0 then z (n / (r+1)) else 0

private theorem star_at_sizes {r : ℕ} (hr : 0 < r) (z : ℕ → ℚ) {k : ℕ} (hk : 0 < k) :
    starBlock (encode r z) k (k*r) = z k := by
  have one : encode r z 1 = 0 := by simp [encode, Nat.mod_eq_of_lt (by omega : 1 < r+1)]
  have count : k + k*r = k*(r+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [starBlock, sum_eq_single 0]
  · simp [one, count, encode]
  · intro j _ hj
    simp [one, zero_pow hj]
  · intro h
    exact (h (mem_range.mpr hk)).elim

private theorem extended_measure (G : SimpleGraph U) (g : G.IsTree) {r : ℕ} (hr : 0 < r)
    (z : ℕ → ℚ) :
    ordinaryAtStars (extend G r) (encode r z) =
      ((cutShapes G).map (fun part => (part.map z).prod)).sum := by
  rw [ordinaryAtStars_attach _ _ (attachLeaves_isTree _ _ g), ← block_at_sizes G
    (Prod.fst : U × Fin r → U)]
  unfold coreSum blocks
  apply sum_congr rfl
  intro edges _
  apply prod_congr rfl
  intro c hc
  obtain ⟨v,_,hv⟩ := mem_image.mp hc
  rw [uniform_leaves]
  apply star_at_sizes hr z
  exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩

theorem reflect {G : SimpleGraph U} {H : SimpleGraph V} (g : G.IsTree) (h : H.IsTree)
    {r : ℕ} (hr : 0 < r) (he : OrdinaryCSFEq (extend G r) (extend H r)) :
    OrdinaryCSFEq G H := by
  classical
  have shapes := cutShapes_eq_of_signedPowerCoeff_eq
    (signedPowerCoeff_eq_of_ordinaryCSFEq (attachLeaves_isTree _ _ g)
      (attachLeaves_isTree _ _ h) he)
  have obs (z : ℕ → ℚ) : ((cutShapes G).map (fun part => (part.map z).prod)).sum =
      ((cutShapes H).map (fun part => (part.map z).prod)).sum := by
    rw [← extended_measure G g hr z, ← extended_measure H h hr z, ordinaryAtStars,
      ordinaryAtStars, shapes]
  intro n
  apply MvPolynomial.funext
  intro a
  change (MvPolynomial.eval a) (chromaticEval G MvPolynomial.X) =
    (MvPolynomial.eval a) (chromaticEval H MvPolynomial.X)
  rw [map_coloring, map_coloring]
  simp only [MvPolynomial.eval_X]
  rw [← spin_proper, ← spin_proper, spinEval_cutShapes G g, spinEval_cutShapes H h]
  exact obs _

end
end DiameterSix.UniformLeafColoring
end
end

section

public section


namespace DiameterSix.UniformLeafColoring
open SimpleGraph Graph
noncomputable section
variable {U : Type*} [Fintype U]

abbrev parent {r : ℕ} : U ⊕ (U × Fin r) → U :=
  Sum.elim id Prod.fst

private theorem parent_step {G : SimpleGraph U} {r : ℕ} {u v : U ⊕ (U × Fin r)}
    (e : (extend G r).Adj u v) : G.dist (parent u) (parent v) ≤ 1 := by
  rcases u with u | u <;> rcases v with v | v
  · change G.Adj u v at e
    exact (dist_eq_one_iff_adj.mpr e).le
  · have h : u = v.1 := e
    simp [parent, h]
  · have h : v = u.1 := e
    simp [parent, h]
  · exact e.elim

private theorem project_length {G : SimpleGraph U} (g : G.IsTree) {r : ℕ}
    {u v : U ⊕ (U × Fin r)} (w : (extend G r).Walk u v) :
    G.dist (parent u) (parent v) ≤ w.length := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [Walk.length_cons, Nat.add_comm]
    exact g.connected.dist_triangle.trans (Nat.add_le_add (parent_step e) ih)

theorem root_dist {G : SimpleGraph U} (g : G.IsTree) (r : ℕ) (u v : U) :
    (extend G r).dist (.inl u) (.inl v) = G.dist u v := by
  let f : G →g extend G r := ⟨Sum.inl, id⟩
  apply le_antisymm (f.dist_le (g.connected u v))
  have c := (attachLeaves_isTree G (Prod.fst : U × Fin r → U) g).connected
  obtain ⟨w,e⟩ := c.exists_walk_length_eq_dist (.inl u) (.inl v)
  change G.dist u v ≤ (extend G r).dist (.inl u) (.inl v)
  exact (project_length g w).trans e.le

private theorem leaf_only {G : SimpleGraph U} {r : ℕ} (u : U × Fin r) {v : U ⊕ (U × Fin r)}
    (h : (extend G r).Adj (.inr u) v) : v = .inl u.1 := by
  cases v with
  | inl j => exact congrArg Sum.inl h
  | inr j => exact h.elim

theorem leaf_dist {G : SimpleGraph U} (g : G.IsTree) {r : ℕ} (u : U × Fin r) (v : U ⊕ (U × Fin r))
    (ne : Sum.inr u ≠ v) :
    (extend G r).dist (.inr u) v = (extend G r).dist (.inl u.1) v + 1 := by
  have c := (attachLeaves_isTree G (Prod.fst : U × Fin r → U) g).connected
  have h : (extend G r).Adj (.inr u) (.inl u.1) := rfl
  apply le_antisymm
  · have step := c.dist_triangle (u := .inr u) (v := .inl u.1) (w := v)
    rw [dist_eq_one_iff_adj.mpr h] at step
    change (extend G r).dist (.inr u) v ≤ 1 + (extend G r).dist (.inl u.1) v at step
    simpa only [Nat.add_comm] using step
  · obtain ⟨w,hw⟩ := c.exists_walk_length_eq_dist (.inr u) v
    rw [← hw]
    cases w with
    | nil => exact (ne rfl).elim
    | cons e w =>
      have h := leaf_only u e
      subst h
      exact Nat.add_le_add_right (dist_le w) 1

theorem extend_diam {G : SimpleGraph U} [Nontrivial U] (g : G.IsTree)
    {r : ℕ} (hr : 0 < r) : (extend G r).diam = G.diam + 2 := by
  let T := extend G r
  have c : T.Connected := (attachLeaves_isTree G (Prod.fst : U × Fin r → U) g).connected
  letI : Nonempty (U ⊕ (U × Fin r)) := c.nonempty
  have gtop := connected_iff_ediam_ne_top.mp g.connected
  have ttop := connected_iff_ediam_ne_top.mp c
  have close (u : U ⊕ (U × Fin r)) : T.dist u (.inl (parent u)) ≤ 1 := by
    cases u with
    | inl v => simp [parent]
    | inr v =>
      change T.dist (.inr v) (.inl v.1) ≤ 1
      rw [dist_eq_one_iff_adj.mpr (show T.Adj (.inr v) (.inl v.1) from rfl)]
  apply le_antisymm
  · obtain ⟨x,y,hxy⟩ := T.exists_dist_eq_diam
    have hx := close x
    have hy := close y
    rw [dist_comm] at hy
    have p := c.dist_triangle (u := x) (v := .inl (parent x)) (w := y)
    have q := c.dist_triangle (u := .inl (parent x)) (v := .inl (parent y)) (w := y)
    have hroot : T.dist (.inl (parent x)) (.inl (parent y)) =
        G.dist (parent x) (parent y) := root_dist g r _ _
    rw [hroot] at q
    have hd := dist_le_diam (u := parent x) (v := parent y) gtop
    change T.diam ≤ G.diam + 2
    omega
  · obtain ⟨u,v,huv⟩ := G.exists_dist_eq_diam
    have distinct : u ≠ v := by
      intro he
      subst v
      exact diam_ne_zero_of_ediam_ne_top gtop (by simpa using huv.symm)
    let a : Fin r := ⟨0,hr⟩
    let x : U × Fin r := (u,a)
    let y : U × Fin r := (v,a)
    have hxy : Sum.inr x ≠ (Sum.inr y : U ⊕ (U × Fin r)) :=
      fun h => distinct (congrArg Prod.fst (Sum.inr.inj h))
    have d := dist_le_diam (u := .inr x) (v := .inr y) ttop
    change (extend G r).dist (.inr x) (.inr y) ≤ T.diam at d
    rw [leaf_dist g x _ hxy, dist_comm (u := (Sum.inl x.1 : U ⊕ (U × Fin r))) (v := Sum.inr y),
      leaf_dist g y _ Sum.inr_ne_inl, root_dist g] at d
    change G.dist v u + 1 + 1 ≤ T.diam at d
    rw [dist_comm, huv] at d
    exact d

end
end DiameterSix.UniformLeafColoring
end
end

section

public section

namespace DiameterSix.UniformLeafColoring
open SimpleGraph Graph
noncomputable section

private theorem leaf_iff {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (i : G ≃g H) (v : U) : originalLeaf G v ↔ originalLeaf H (i v) := by
  unfold originalLeaf
  exact i.toEquiv.existsUnique_congr fun w => i.map_adj_iff.symm

private theorem inr_leaf {U : Type*} {G : SimpleGraph U} {r : ℕ} (w : U × Fin r) :
    originalLeaf (extend G r) (.inr w) := by
  refine ⟨.inl w.1, rfl, ?_⟩
  intro v h
  cases v with
  | inl u => exact congrArg Sum.inl (show u = w.1 from h)
  | inr u => exact h.elim

private theorem inl_nonleaf {U : Type*} [Nontrivial U] {G : SimpleGraph U}
    (c : G.Connected) {r : ℕ} (hr : 0 < r) (v : U) :
    ¬ originalLeaf (extend G r) (.inl v) := by
  intro h
  obtain ⟨w,hw⟩ := c.preconnected.exists_adj_of_nontrivial v
  have a : (extend G r).Adj (.inl v) (.inl w) := hw
  have b : (extend G r).Adj (.inl v) (.inr (v,⟨0,hr⟩)) := rfl
  exact Sum.inl_ne_inr (h.unique a b)

private theorem root_image {A B : Type*} [Nontrivial A] {S : SimpleGraph A} {T : SimpleGraph B}
    (c : S.Connected) {r : ℕ} (hr : 0 < r) (j : extend S r ≃g extend T r) (u : A) :
    j (.inl u) = .inl (parent (j (.inl u))) := by
  let x := j (.inl u)
  change x = Sum.inl (parent x)
  cases hx : x with
  | inl w => rfl
  | inr w =>
    have hl : originalLeaf (extend T r) x := by
      rw [hx]
      exact inr_leaf w
    exact (inl_nonleaf c hr u ((leaf_iff j _).mpr hl)).elim

theorem iso_reflect {U V : Type*} [Nontrivial U] [Nontrivial V]
    {G : SimpleGraph U} {H : SimpleGraph V} (g : G.Connected) (h : H.Connected)
    {r : ℕ} (hr : 0 < r) (i : extend G r ≃g extend H r) : Nonempty (G ≃g H) := by
  let f (u : U) := parent (i (.inl u))
  let k (v : V) := parent (i.symm (.inl v))
  have hf (u : U) : i (.inl u) = .inl (f u) := root_image g hr i u
  have hk (v : V) : i.symm (.inl v) = .inl (k v) := root_image h hr i.symm v
  refine ⟨⟨⟨f,k,?_,?_⟩,?_⟩⟩
  · intro u
    apply Sum.inl.inj
    change (Sum.inl (k (f u)) : U ⊕ (U × Fin r)) = Sum.inl u
    rw [← hk, ← hf, i.symm_apply_apply]
  · intro v
    apply Sum.inl.inj
    change (Sum.inl (f (k v)) : V ⊕ (V × Fin r)) = Sum.inl v
    rw [← hf, ← hk, i.apply_symm_apply]
  · intro u v
    change (extend H r).Adj (.inl (f u)) (.inl (f v)) ↔ (extend G r).Adj (.inl u) (.inl v)
    rw [← hf, ← hf, i.map_adj_iff]

end
end DiameterSix.UniformLeafColoring
end
end
