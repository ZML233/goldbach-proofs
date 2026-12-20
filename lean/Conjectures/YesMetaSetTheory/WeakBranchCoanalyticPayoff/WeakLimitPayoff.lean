import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.SetTheory.Collapse.RelationLeastDescent
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite

/-! # 弱迭代博弈的直极限良基性收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

section RealCode

variable (I : kpair_convention_l.Interpretation M)

/-- 第零行标记载体。 -/
set_predicate Wlp_field_d / wlp_field_m (ω J z o p x) in M using I :=
  ⟪∃ k ∈ ω, Np_d(J, z, x, k) ∧ Formula.satisfies_orderedPairMem_iff(k, o, p)⟫

/-- 第一行标记按同一自然数配对编号的有序边。 -/
set_predicate Wlp_edge_d / wlp_edge_m (ω J o p x y) in M using I :=
  ⟪∃ j ∈ ω, Np_d(J, x, y, j) ∧ ∃ k ∈ ω, Np_d(J, o, j, k) ∧
    Formula.satisfies_orderedPairMem_iff(k, o, p)⟫

variable (hE : Extensional M) in
set_predicate Wlp_descent_d / wlp_descent_m (ω J z o p f) in M using I, hE :=
  ⟪(∀ i ∈ ω, ∀ x ∈ ω, Formula.satisfies_orderedPairMem_iff(i, x, f) →
    Wlp_field_d(ω, J, z, o, p, x)) ∧
    (∀ i ∈ ω, ∀ j ∈ ω, ∀ x ∈ ω, ∀ y ∈ ω, KP.succ0_sat_l(j, i) →
    Formula.satisfies_orderedPairMem_iff(i, x, f) →
    Formula.satisfies_orderedPairMem_iff(j, y, f) → Wlp_edge_d(ω, J, o, p, y, x))⟫

variable (hE : Extensional M) in
set_predicate Wlp_wins_d / wlp_wins_m (ω B J z o p) in M using I, hE :=
  ⟪∀ f ∈ B, ¬ Wlp_descent_d(ω, J, z, o, p, f)⟫

end RealCode

variable (hZF : M.Models ZF)

private theoremₛ wlp_nat_descent_l (hZF : M.Models ZF) {ω Y R a} (hω : M.IsOmega ω)
    (sub : M.MemberSubset Y ω) (ha : M.mem a Y)
    (down : ∀ b, M.mem b Y → ∃ x, M.mem x Y ∧ Rd_entry_d x b R) :
    ∃ f, Fn0_d ω Y f ∧ Wf_desc_d R f := by
  obtain_dep ⟨z, hz, _⟩ := hω.1.1
  obtain_dep ⟨W, _, hW⟩ := wf_membership_l hZF ω
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF (kp_pair_l (ZF.modelsKP hZF)) ω ω
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_powerSet hZF P
  obtainₛ e, he := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP hZF))
  exact wf_least_descent_l hZF.1 (ZF.separates_l hZF) (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) (KP.exists_insert (ZF.modelsKP hZF)) (hω.isOrdinal (ZF.modelsKP hZF)) hz
    (fun _ hn => omega_cases_eq_l (ZF.modelsKP hZF) hω hz hn) hW (hω.isOrdinal (ZF.modelsKP hZF))
    (fn0_of_function_l (ZF.modelsKP hZF) he.1.1) he.2 hP hQ sub ha down

private theoremₛ wlp_nat_graph_code_l {ω B J z o D S}
    (hB : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (hJ : Npair_d (kp_pair_l (ZF.modelsKP hZF)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (sub : M.MemberSubset D ω)
    (bounds : ∀ x y, Rd_entry_d x y S → M.mem x D ∧ M.mem y D) :
    ∃ p, M.mem p B ∧
      (∀ x, Wlp_field_d (kp_pair_l (ZF.modelsKP hZF)) ω J z o p x ↔ M.mem x D) ∧
      (∀ x y, Wlp_edge_d (kp_pair_l (ZF.modelsKP hZF)) ω J o p x y ↔ Rd_entry_d x y S) := by
  classical
  obtainₛ H, hH := ⟪k ∈ ω | (∃ x ∈ D, Np_d(J, z, x, k)) ∨
    (∃ x ∈ D, ∃ y ∈ D, Rd_entry_d(x, y, S) ∧
    ∃ j ∈ ω, Np_d(J, x, y, j) ∧ Np_d(J, o, j, k))⟫ using (kp_pair_l (ZF.modelsKP hZF))
  obtainₛ p, hp, read := ⟪k ∈ ω ↦ v ∈ ω |
    (k ∈ H ∧ v = o) ∨ (k ∉ H ∧ v = z)⟫ using (kp_pair_l (ZF.modelsKP hZF))
  case total =>
    intro k _
    by_cases hk : M.mem k H
    · exact ⟨o, Or.inl ⟨hk, rfl⟩⟩
    · exact ⟨z, Or.inr ⟨hk, rfl⟩⟩
  case unique =>
    intro k _ v w hv hw
    rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;>
      rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · rfl
    · exact (hw hv).elim
    · exact (hv hw).elim
    · rfl
  case bound =>
    rintro k v _ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact ho
    · exact hz
  have marker k (hk : M.mem k ω) : Rd_entry_d k o p ↔ M.mem k H := by
    exact (read k o).trans ⟨fun h => h.2.elim And.left (fun hn => (different hn.2).elim),
      fun h => ⟨hk, Or.inl ⟨h, rfl⟩⟩⟩
  refine ⟨p, (hB.2 p).mpr hp, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨k, hk, named, mark⟩
      rcases ((hH k).mp ((marker k hk).mp mark)).2 with ⟨y, hy, code⟩ | ⟨y, _, t, _, _, j, _, _, code⟩
      · exact (np_injective_l (kp_pair_l (ZF.modelsKP hZF)) hJ code named).2 ▸ hy
      · exact (different (np_injective_l (kp_pair_l (ZF.modelsKP hZF)) hJ code named).1).elim
    · intro hx
      obtain_dep ⟨k, hk, named⟩ := np_total_l (kp_pair_l (ZF.modelsKP hZF)) hJ hz (sub x hx)
      exact ⟨k, hk, named, (marker k hk).mpr ((hH k).mpr ⟨hk, Or.inl ⟨x, hx, named⟩⟩)⟩
  · intro x y
    constructor
    · rintro ⟨j, _, pair, k, hk, named, mark⟩
      rcases ((hH k).mp ((marker k hk).mp mark)).2 with ⟨a, _, code⟩ | ⟨a, _, b, _, edge, l, _, ab, code⟩
      · exact (different (np_injective_l (kp_pair_l (ZF.modelsKP hZF)) hJ named code).1).elim
      · have same := (np_injective_l (kp_pair_l (ZF.modelsKP hZF)) hJ code named).2
        obtain_dep ⟨ea, eb⟩ := np_injective_l (kp_pair_l (ZF.modelsKP hZF)) hJ (same ▸ ab) pair
        exact ea ▸ eb ▸ edge
    · intro edge
      obtain_dep ⟨hx, hy⟩ := bounds x y edge
      obtain_dep ⟨j, hj, pair⟩ := np_total_l (kp_pair_l (ZF.modelsKP hZF)) hJ (sub x hx) (sub y hy)
      obtain_dep ⟨k, hk, named⟩ := np_total_l (kp_pair_l (ZF.modelsKP hZF)) hJ ho hj
      exact ⟨j, hj, pair, k, hk, named, (marker k hk).mpr
        ((hH k).mpr ⟨hk, Or.inr ⟨x, hx, y, hy, edge, j, hj, pair, named⟩⟩)⟩

/-- 在内部 Baire 空间上分离直极限良基性的收益集。 -/
theoremₛ wlp_payoff_exists_l (ω B J z o : M.Domain) :
    ∃ A, ∀ p, M.mem p A ↔ M.mem p B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP hZF)) ω B J z o p := by
  obtainₛ A, hA := ⟪p ∈ B | Wlp_wins_d(ω, B, J, z, o, p)⟫ using (kp_pair_l (ZF.modelsKP hZF))
  exact ⟨A, hA⟩

/-- 沿实际单射编号任一内部可数关系。收益成员性精确检测原关系的良基性。
    反向证明在原自然数编号中选最小前驱。 -/
theoremₛ wlp_countable_rel_payoff_l {ω B J z o X R A}
    (hB : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (hJ : Npair_d (kp_pair_l (ZF.modelsKP hZF)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) X ω)
    (payoff : ∀ p, M.mem p A ↔ M.mem p B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP hZF)) ω B J z o p) :
    ∃ e p, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) e X ω ∧ M.mem p B ∧
      (∀ i, Wlp_field_d (kp_pair_l (ZF.modelsKP hZF)) ω J z o p i ↔ ∃ x, Rd_entry_d x i e) ∧
      (∀ x y i j, Rd_entry_d x i e → Rd_entry_d y j e →
        (Wlp_edge_d (kp_pair_l (ZF.modelsKP hZF)) ω J o p i j ↔ Rd_entry_d x y R)) ∧
      (Wf_rel_d X R ↔ M.mem p A) := by
  classical
  obtain_dep ⟨e, he⟩ := count
  obtainₛ D, hd := ⟪i ∈ ω | ∃ x ∈ X, Rd_entry_d(x, i, e)⟫
  have sub : M.MemberSubset D ω := fun i hi => ((hd i).mp hi).1
  have image i : M.mem i D ↔ ∃ x, Rd_entry_d x i e := by
    refine (hd i).trans ⟨fun h => h.2.imp fun _ hx => hx.2, ?_⟩
    exact fun ⟨x, h⟩ => ⟨he.1.output_mem_of_pairMember h, x, he.1.input_mem_of_pairMember h, h⟩
  have fe := (fn0_of_function_l (ZF.modelsKP hZF) he.1).retarget_l (fun x i h => (image i).mpr ⟨x, h⟩)
  obtainₛ S, _rel, hs := ⟪i, j ∈ D | ∃ x y, Rd_entry_d(x, i, e) ∧
    Rd_entry_d(y, j, e) ∧ Rd_entry_d(x, y, R)⟫ using (kp_pair_l (ZF.modelsKP hZF))
  have transport x y i j (hxi : Rd_entry_d x i e) (hyj : Rd_entry_d y j e) :
      Rd_entry_d i j S ↔ Rd_entry_d x y R := by
    refine ⟨?_, fun edge => (hs i j).mpr ⟨(fe.bound_l hxi).2, (fe.bound_l hyj).2, x, y, hxi, hyj, edge⟩⟩
    intro h
    obtain_dep ⟨_, _, a, b, ha, hb, edge⟩ := (hs i j).mp h
    exact he.2 a x i ha hxi ▸ he.2 b y j hb hyj ▸ edge
  obtain_dep ⟨p, hp, field, edge⟩ := wlp_nat_graph_code_l hZF hB hJ hz ho different sub
    (fun i j h => ⟨((hs i j).mp h).1, ((hs i j).mp h).2.1⟩)
  have desc f (hf : M.mem f B) : Wlp_descent_d (kp_pair_l (ZF.modelsKP hZF)) ω J z o p f ↔
      (∀ i x, Rd_entry_d i x f → M.mem x D) ∧ Wf_desc_d S f := by
    have ff := fn0_of_function_l (ZF.modelsKP hZF) ((hB.2 f).mp hf)
    constructor
    · intro h
      refine ⟨fun i x e => (field x).mp (h.1 i (ff.bound_l e).1 x (ff.bound_l e).2 e), ?_⟩
      intro i j x y succ ix jy
      exact (edge y x).mp
        (h.2 i (ff.bound_l ix).1 j (ff.bound_l jy).1 x (ff.bound_l ix).2 y (ff.bound_l jy).2 succ ix jy)
    · rintro ⟨inD, descent⟩
      exact ⟨fun i _ x _ e => (field x).mpr (inD i x e),
        fun i _ j _ x _ y _ succ ix jy => (edge y x).mpr (descent i j x y succ ix jy)⟩
  refine ⟨e, p, he, hp, fun i => (field i).trans (image i),
    fun x y i j hxi hyj => (edge i j).trans (transport x y i j hxi hyj), ?_⟩
  have wf := wf_quotient_l hZF fe (fun i => (image i).mp) transport
  rw [← wf]
  constructor
  · intro well
    apply (payoff p).mpr
    refine ⟨hp, fun f hf bad => ?_⟩
    obtain_dep ⟨inD, descent⟩ := (desc f hf).mp bad
    exact wf_no_desc_l hZF hB.1 well
      ((fn0_of_function_l (ZF.modelsKP hZF) ((hB.2 f).mp hf)).retarget_l inD) descent
  · intro win Y inside ⟨a, ha⟩
    apply Classical.byContradiction
    intro noMin
    have down b (hb : M.mem b Y) : ∃ x, M.mem x Y ∧ Rd_entry_d x b S := by
      apply Classical.byContradiction
      intro noPred
      exact noMin ⟨b, hb, fun x hx hxb => noPred ⟨x, hx, hxb⟩⟩
    obtain_dep ⟨f, ff, descent⟩ := wlp_nat_descent_l hZF hB.1 (fun x hx => sub x (inside x hx)) ha down
    have hf := (hB.2 f).mpr (fn0_function_l (ZF.modelsKP hZF) (ff.mono_target_l (fun x hx => sub x (inside x hx))))
    exact ((payoff p).mp win).2 f hf
      ((desc f hf).mpr ⟨fun i x e => inside x (ff.bound_l e).2, descent⟩)

end YesMetaZFC.SetTheory.LargeCardinal
