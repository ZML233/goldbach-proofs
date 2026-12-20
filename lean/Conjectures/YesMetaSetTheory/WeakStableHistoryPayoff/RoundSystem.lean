import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.RoundPathCoverage

/-! # 用稳定轮次的一步嵌入构造实际定向系统 -/
namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theorem round_path_atoms_l {ω D A p E R T : M.Domain} (hω : M.IsOmega ω)
    (inside : M.MemberSubset D ω) (index : Fn0_d A D p)
    (tagged : ∀ a b, Rd_entry_d a b E →
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ M.SuccessorOf j i)
    (stepAtoms : ∀ x y i u v j, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d u j p → Rd_entry_d v j p → Rd_entry_d x u E → Rd_entry_d y v E →
      (x = y ↔ u = v) ∧ (Rd_entry_d x y R ↔ Rd_entry_d u v R))
    (paths : Di_step_closure_d A E T)
    (forward : ∀ x y i j, Rd_entry_d x i p → Rd_entry_d y j p → Rd_entry_d x y T → i = j ∨ M.mem i j) :
    ∀ x y i u v j, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d u j p → Rd_entry_d v j p → Rd_entry_d x u T → Rd_entry_d y v T →
      (x = y ↔ u = v) ∧ (Rd_entry_d x y R ↔ Rd_entry_d u v R) := by
  let good (j : M.Domain) : Prop := ∀ x y i u v, Rd_entry_d x i p → Rd_entry_d y i p →
    Rd_entry_d u j p → Rd_entry_d v j p → Rd_entry_d x u T → Rd_entry_d y v T →
    (x = y ↔ u = v) ∧ (Rd_entry_d x y R ↔ Rd_entry_d u v R)
  obtainₛ W, read := ⟪j ∈ D | ¬ (∀ x ∈ A, ∀ y ∈ A, ∀ i ∈ D, ∀ u ∈ A, ∀ v ∈ A,
    Rd_entry_d(x, i, p) → Rd_entry_d(y, i, p) → Rd_entry_d(u, j, p) → Rd_entry_d(v, j, p) →
    Rd_entry_d(x, u, T) → Rd_entry_d(y, v, T) →
    ((x = y ↔ u = v) ∧ (Rd_entry_d(x, y, R) ↔ Rd_entry_d(u, v, R))))⟫ using (kp_pair_l (ZF.modelsKP Z))
  have bad (j : M.Domain) : M.mem j W ↔ M.mem j D ∧ ¬ good j := by
    refine (read j).trans (and_congr_right fun _ => not_congr ⟨?_, ?_⟩)
    · intro all x y i u v xi yi uj vj xu yv
      exact all x (index.bound_l xi).1 y (index.bound_l yi).1 i (index.bound_l xi).2
        u (index.bound_l uj).1 v (index.bound_l vj).1 xi yi uj vj xu yv
    · intro all x _ y _ i _ u _ v _ xi yi uj vj xu yv
      exact all x y i u v xi yi uj vj xu yv
  have next {a b j : M.Domain} (ab : Rd_entry_d a b E) (bj : Rd_entry_d b j p) :
      ∃ k, Rd_entry_d a k p ∧ M.SuccessorOf j k := by
    obtain ⟨k, j', ak, bj', hj⟩ := tagged a b ab
    exact ⟨k, ak, (fn0_function_l (ZF.modelsKP Z) index).1.2 b j' j bj' bj ▸ hj⟩
  have ord := hω.isOrdinal (ZF.modelsKP Z)
  have eqIndex {x i j : M.Domain} (xi : Rd_entry_d x i p) (xj : Rd_entry_d x j p) : i = j :=
    (fn0_function_l (ZF.modelsKP Z) index).1.2 x i j xi xj
  have stays {x y i : M.Domain} (xi : Rd_entry_d x i p) (yi : Rd_entry_d y i p) (xy : Rd_entry_d x y T) :
      x = y := by
    rcases paths.last x y xy with equal | ⟨a, xa, ay⟩
    · exact equal
    · obtain ⟨k, ak, succ⟩ := next ay yi
      rcases forward x a i k xi ak xa with ik | ik
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (ik.symm ▸ succ.predecessor_mem)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((ord.mem (inside i (index.bound_l xi).2)).transitive k succ.predecessor_mem i ik)).elim
  have allGood (j : M.Domain) (jD : M.mem j D) : good j := by
    apply Classical.byContradiction
    intro fails
    obtain ⟨b, bW, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨j, (bad j).mpr ⟨jD, fails⟩⟩
    obtain ⟨_, no⟩ := (bad b).mp bW
    apply no
    intro x y i u v xi yi ub vb xu yv
    rcases forward x u i b xi ub xu with eq | before
    · subst i
      obtain rfl := stays xi ub xu
      obtain rfl := stays yi vb yv
      exact ⟨Iff.rfl, Iff.rfl⟩
    rcases paths.last x u xu with eq | ⟨a, xa, au⟩
    · subst u
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((eqIndex xi ub).symm ▸ before)).elim
    rcases paths.last y v yv with eq | ⟨c, yc, cv⟩
    · subst v
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((eqIndex yi vb).symm ▸ before)).elim
    obtain ⟨k, ak, sk⟩ := next au ub
    obtain ⟨l, cl, sl⟩ := next cv vb
    have kD := (index.bound_l ak).2
    have kl := sk.predecessor_eq Z.1 (ord.mem (inside k kD)) sl
    subst l
    have earlier : good k := Classical.byContradiction fun failed =>
      first k ((bad k).mpr ⟨kD, failed⟩) sk.predecessor_mem
    have initial := earlier x y i a c xi yi ak cl xa yc
    have last := stepAtoms a c k u v b ak cl ub vb au cv
    exact ⟨initial.1.trans last.1, initial.2.trans last.2⟩
  exact fun x y i u v j xi yi uj vj xu yv =>
    allGood j (index.bound_l uj).2 x y i u v xi yi uj vj xu yv

include Z in
/-- 相邻轮次的实际关系嵌入组成全部后续过渡映射。 -/
theorem di_round_system_l {ω D A p E R n : M.Domain} (hω : M.IsOmega ω)
    (rounds : ∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (index : Fn0_d A D p)
    (tagged : ∀ a b, Rd_entry_d a b E →
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ M.SuccessorOf j i)
    (stepTotal : ∀ x i j, Rd_entry_d x i p → M.mem j D → M.SuccessorOf j i →
      ∃ y, Rd_entry_d y j p ∧ Rd_entry_d x y E)
    (stepAtoms : ∀ x y i u v j, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d u j p → Rd_entry_d v j p → Rd_entry_d x u E → Rd_entry_d y v E →
      (x = y ↔ u = v) ∧ (Rd_entry_d x y R ↔ Rd_entry_d u v R))
    (locality : ∀ x y, Rd_entry_d x y R → ∃ i, Rd_entry_d x i p ∧ Rd_entry_d y i p) :
    ∃ L T, Di_system_d D L A p T R ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ (i = j ∨ M.mem i j)) ∧
      (∀ x y, Rd_entry_d x y E → Rd_entry_d x y T) := by
  obtain ⟨T, paths, forward, total⟩ := di_round_paths_l Z hω rounds index tagged stepTotal
  have inside : M.MemberSubset D ω := fun i hi => ((rounds i).mp hi).1
  have atoms := round_path_atoms_l Z hω inside index tagged stepAtoms paths forward
  obtainₛ L, _graph, read := ⟪i, j ∈ D | i = j ∨ i ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readL (i j : M.Domain) : Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ (i = j ∨ M.mem i j) :=
    read i j
  have ord := hω.isOrdinal (ZF.modelsKP Z)
  have refl (i : M.Domain) (hi : M.mem i D) : Rd_entry_d i i L :=
    (readL i i).mpr ⟨hi, hi, Or.inl rfl⟩
  have order : Di_order_d D L := by
    refine ⟨refl, ?_, ?_, ?_⟩
    · intro i j k ij jk
      obtain ⟨hi, _, ij⟩ := (readL i j).mp ij
      obtain ⟨_, hk, jk⟩ := (readL j k).mp jk
      have ik : i = k ∨ M.mem i k := by
        rcases ij with rfl | lt
        · exact jk
        rcases jk with rfl | jt
        · exact Or.inr lt
        exact Or.inr ((ord.mem (inside k hk)).transitive j jt i lt)
      exact (readL i k).mpr ⟨hi, hk, ik⟩
    · intro i j ij
      obtain ⟨hi, hj, _⟩ := (readL i j).mp ij
      exact ⟨hi, hj⟩
    · intro i j hi hj
      rcases ord.compare_eq_l Z.1 (inside i hi) (inside j hj) with rfl | lt | gt
      · exact ⟨i, hi, refl i hi, refl i hi⟩
      · exact ⟨j, hj, (readL i j).mpr ⟨hi, hj, Or.inr lt⟩, refl j hj⟩
      · exact ⟨i, hi, refl i hi, (readL j i).mpr ⟨hj, hi, Or.inr gt⟩⟩
  refine ⟨L, T, ⟨order, index, paths.bound, ?_, paths.identity, paths.comp, ?_, ?_, ?_, locality, ?_⟩, readL, ?_⟩
  · intro x y i j xi yj xy
    exact (readL i j).mpr ⟨(index.bound_l xi).2, (index.bound_l yj).2, forward x y i j xi yj xy⟩
  · intro x i j xi ij
    obtain ⟨_, hj, ij⟩ := (readL i j).mp ij
    exact (total x i j xi hj).mpr ij
  · intro x y z j yj zj xy xz
    obtain ⟨i, _, xi⟩ := index.2.1 x (paths.bound x y xy).1
    exact (atoms x x i y z j xi xi yj zj xy xz).1.mp rfl
  · intro x y z i xi yi xz yz
    obtain ⟨j, _, zj⟩ := index.2.1 z (paths.bound x z xz).2
    exact (atoms x y i z z j xi yi zj zj xz yz).1.mpr rfl
  · intro x y i u v j xi yi uj vj xu yv
    exact (atoms x y i u v j xi yi uj vj xu yv).2
  · intro x y xy
    obtain ⟨i, j, xi, yj, _⟩ := tagged x y xy
    exact paths.step x y (index.bound_l xi).1 (index.bound_l yj).1 xy

end YesMetaZFC.SetTheory.Internal
