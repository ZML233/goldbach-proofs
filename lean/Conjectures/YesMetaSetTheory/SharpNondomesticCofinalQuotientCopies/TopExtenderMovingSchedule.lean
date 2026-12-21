import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderCofinalMovingLegs

/-! # 共尾入腿的内部后继顺序 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Nd_top_schedule_state_d / nd_top_schedule_state_m (B s) in M :=
  ⟪∃ n i j, kpair_sat_l(s, n, i) ∧ Rd_entry_d(n, j, B) ∧ j ∈ i⟫

private set_predicate Nd_top_schedule_step_d / nd_top_schedule_step_m (s t) in M :=
  ⟪∃ n i m j, kpair_sat_l(s, n, i) ∧ kpair_sat_l(t, m, j) ∧
    Formula.satisfies_isSuccessor_iff(m, n) ∧ i ∈ j⟫

/-- 在内部 ω 上把一张阶段图逐项推后，得到沿后继严格上升的阶段图。 -/
private theoremₛ nd_top_increasing_schedule_l {ω α B}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (fn : Fn0_d ω α B) :
    ∃ H, Fn0_d ω α H ∧
      (∀ n i j, Rd_entry_d n i B → Rd_entry_d n j H → M.mem i j) ∧
      ∀ n m i j, M.SuccessorOf m n → Rd_entry_d n i H → Rd_entry_d m j H → M.mem i j := by
  have later {i j} (hi : M.mem i α) (hj : M.mem j α) :
      ∃ k, M.mem k α ∧ M.mem i k ∧ M.mem j k := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem hi) (lim.1.mem hj) with eq | lt | gt
    · obtain_dep ⟨k, hk, jk⟩ := lim.2.2 j hj
      exact ⟨k, hk, eq.symm ▸ jk, jk⟩
    · obtain_dep ⟨k, hk, jk⟩ := lim.2.2 j hj
      exact ⟨k, hk, (lim.1.mem hk).transitive j jk i lt, jk⟩
    · obtain_dep ⟨k, hk, ik⟩ := lim.2.2 i hi
      exact ⟨k, hk, ik, (lim.1.mem hk).transitive i ik j gt⟩
  obtainₛ U, prod := ⟪ω × α⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, state := ⟪s ∈ U | Nd_top_schedule_state_d(B, s)⟫
  have tags s (hs : M.mem s D) :
      ∃ n i j, M.mem n ω ∧ M.mem i α ∧ KPair_d M s n i ∧
        Rd_entry_d n j B ∧ M.mem j i := by
    obtain_dep ⟨su, n, i, j, pair, nj, ji⟩ := (state s).mp hs
    obtain_dep ⟨m, hm, k, hk, pair'⟩ := (prod s).mp su
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨n, i, j, hm, hk, pair, nj, ji⟩
  obtainₛ R, _relation, steps := ⟪s, t ∈ D | Nd_top_schedule_step_d(s, t)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨o, ho, hoω⟩ := hw.1.1
  obtain_dep ⟨i₀, hi₀, oi₀⟩ := fn.2.1 o hoω
  obtain_dep ⟨j₀, hj₀, i₀j₀⟩ := lim.2.2 i₀ hi₀
  obtain_dep ⟨s₀, pair₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total o j₀
  have first : M.mem s₀ D :=
    (state s₀).mpr ⟨(prod s₀).mpr ⟨o, hoω, j₀, hj₀, pair₀⟩, o, j₀, i₀, pair₀, oi₀, i₀j₀⟩
  obtain_dep ⟨V, vf, start, advance⟩ := dc D R s₀ first (fun s hs => by
    obtain_dep ⟨n, i, _, hn, hi, pair, _, _⟩ := tags s hs
    obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
    obtain_dep ⟨b, hb, mb⟩ := fn.2.1 m hm
    obtain_dep ⟨j, hj, ij, bj⟩ := later hi hb
    obtain_dep ⟨t, pair'⟩ := (kp_pair_l (ZF.modelsKP Z)).total m j
    have ht := (state t).mpr ⟨(prod t).mpr ⟨m, hm, j, hj, pair'⟩, m, j, b, pair', mb, bj⟩
    exact ⟨t, ht, (steps s t).mpr ⟨hs, ht, n, i, m, j, pair, pair', succ, ij⟩⟩)
  have coords : ∀ n, M.mem n ω → ∀ s, Rd_entry_d n s V → ∃ i, KPair_d M s n i := by
    apply hw.induction (fun n => ∀ s, Rd_entry_d n s V → ∃ i, KPair_d M s n i)
    · obtainₛ C, spec := ⟪n ∈ ω | ∀ s, Rd_entry_d(n, s, V) → ∃ i, kpair_sat_l(s, n, i)⟫
      exact ⟨C, spec⟩
    · intro z hz s zs
      have eq := Z.1.eq_of_same_members z o (fun x => iff_of_false (hz x) (ho x))
      exact ⟨j₀, (vf.1.2 z s s₀ zs (start z hz)).symm ▸ eq.symm ▸ pair₀⟩
    · intro n hn ih m succ t mt
      obtain_dep ⟨s, _, ns⟩ := vf.2.2 n hn
      obtain_dep ⟨i, si⟩ := ih s ns
      obtain_dep ⟨_, _, n', i', m', j, si', tj, succ', _⟩ :=
        (steps s t).mp (advance n m s t succ ns mt)
      have eq := (kpair_injective_l M si si').1
      subst n'
      exact ⟨j, Structure.SuccessorOf.eq Z.1 succ' succ ▸ tj⟩
  have selected {n i s} (ns : Rd_entry_d n s V) (pair : KPair_d M s n i) :
      M.mem i α ∧ ∃ j, Rd_entry_d n j B ∧ M.mem j i := by
    obtain_dep ⟨m, k, j, _, hk, pair', mj, jk⟩ := tags s (vf.output_mem_of_pairMember ns)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨hk, j, mj, jk⟩
  obtainₛ H, hf, spec := ⟪n ∈ ω ↦ i ∈ α | ∃ s, Rd_entry_d(n, s, V) ∧ kpair_sat_l(s, n, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro n hn
    obtain_dep ⟨s, _, ns⟩ := vf.2.2 n hn
    obtain_dep ⟨i, ni⟩ := coords n hn s ns
    exact ⟨i, s, ns, ni⟩
  case unique =>
    intro n _ i j left right
    obtain_dep ⟨s, ns, si⟩ := left
    obtain_dep ⟨t, nt, tj⟩ := right
    exact (kpair_injective_l M si (vf.1.2 n t s nt ns ▸ tj)).2
  case bound =>
    intro n i _ hi
    obtain_dep ⟨s, ns, si⟩ := hi
    exact (selected ns si).1
  refine ⟨H, fn0_of_function_l (ZF.modelsKP Z) hf, ?_, ?_⟩
  · intro n i j ni nj
    obtain_dep ⟨s, ns, sj⟩ := ((spec n j).mp nj).2
    obtain_dep ⟨b, nb, bj⟩ := (selected ns sj).2
    exact (fn0_function_l (ZF.modelsKP Z) fn).1.2 n b i nb ni ▸ bj
  · intro n m i j succ ni mj
    obtain_dep ⟨s, ns, si⟩ := ((spec n i).mp ni).2
    obtain_dep ⟨t, mt, tj⟩ := ((spec m j).mp mj).2
    obtain_dep ⟨_, _, n', i', m', j', si', tj', _, ij⟩ :=
      (steps s t).mp (advance n m s t succ ns mt)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M si si'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tj tj'
    exact ij

/-- 两张实际数据图沿同一张逐后继上升的共尾阶段图回读。
相邻阶段的过渡是原历史的箭头，且搬运两端的原长度和测度图。 -/
theoremₛ Nd_top_predicate_history_d.limit_increasing_moving_legs_l
    {ω c₀ α T Q G E C d N W P H A B}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (stageCofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) H ω α)
    (a : Fn0_d ω N A) (b : Fn0_d ω N B) :
    ∃ J, Fn0_d ω α J ∧
      (∀ n i x y, Rd_entry_d n i J → Rd_entry_d n x A → Rd_entry_d n y B →
        ∃ f u v, Rd_entry_d i f P ∧ Rd_entry_d u x f ∧ Rd_entry_d v y f) ∧
      (∀ i, M.mem i α → ∃ n j, Rd_entry_d n j J ∧ M.mem i j) ∧
      ∀ n m i k κ μ p q L F L' F', M.SuccessorOf m n →
        Rd_entry_d n i J → Rd_entry_d m k J →
        Rd_entry_d i κ C → Rd_entry_d k μ C → Rd_entry_d i p E → Rd_entry_d k q E →
        It_payload_d p κ L F → It_payload_d q μ L' F' →
        ∃ σ, M.mem i k ∧ It_map_d G i k σ ∧ Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ := by
  obtain_dep ⟨J₀, jf, hits, cofinal, _⟩ :=
    h.limit_countable_cofinal_moving_legs_l Z lim dc cone stageCofinal a b
  obtain_dep ⟨J, fn, above, increasing⟩ := nd_top_increasing_schedule_l Z h.tree.omega lim dc jf
  refine ⟨J, fn, ?_, ?_, ?_⟩
  · intro n i x y ni nx ny
    obtain_dep ⟨j, hj, nj⟩ := jf.2.1 n (fn.bound_l ni).1
    obtain_dep ⟨f, u, v, jf, ux, vy⟩ := hits n j x y nj nx ny
    have hi := (fn.bound_l ni).2
    obtain_dep ⟨g, ig⟩ := (cone.domain i).mp hi
    obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z
      (h.linear.forward_l h.tree.diagram.order hj hi (Or.inr (above n j i nj ni)))
    have comp := cone.toIt_embedding_d.comp_l Z h.tree.diagram (fun _ hs => hs) edge jf ig
    obtain_dep ⟨u', _, u'x⟩ := (comp.2 u x).mp ux
    obtain_dep ⟨v', _, v'y⟩ := (comp.2 v y).mp vy
    exact ⟨g, u', v', ig, u'x, v'y⟩
  · intro i hi
    obtain_dep ⟨n, j, nj, ij⟩ := cofinal i hi
    obtain_dep ⟨k, hk, nk⟩ := fn.2.1 n (jf.bound_l nj).1
    exact ⟨n, k, nk, (lim.1.mem hk).transitive j (above n j k nj nk) i ij⟩
  · intro n m i k κ μ p q L F L' F' succ ni mk ik km ip kq pay pay'
    have lt := increasing n m i k succ ni mk
    obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z (h.linear.forward_l h.tree.diagram.order
      (fn.bound_l ni).2 (fn.bound_l mk).2 (Or.inr lt))
    obtain ⟨lengthImage, measureImage⟩ :=
      h.limit_stage_length_measure_images_l Z lim edge ik km ip kq pay pay'
    exact ⟨σ, lt, edge, lengthImage, measureImage⟩

end YesMetaZFC.SetTheory.LargeCardinal
