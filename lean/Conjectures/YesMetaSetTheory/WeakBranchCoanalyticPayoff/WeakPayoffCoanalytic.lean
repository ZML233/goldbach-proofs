import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakLimitPayoff
import YesMetaZFC.SetTheory.Descriptive.Analytic.Code

/-! # 直极限良基性收益的余解析码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

section Observation
variable (I : kpair_convention_l.Interpretation M)

private set_predicate Wlp_left_d / wlp_left_m (ω J r i a) in M using I :=
  ⟪∃ b ∈ ω, ∃ v ∈ ω, Np_d(J, a, b, v) ∧ Formula.satisfies_orderedPairMem_iff(i, v, r)⟫

private set_predicate Wlp_right_d / wlp_right_m (ω J r i b) in M using I :=
  ⟪∃ a ∈ ω, ∃ v ∈ ω, Np_d(J, a, b, v) ∧ Formula.satisfies_orderedPairMem_iff(i, v, r)⟫

variable (hE : Extensional M) in
private set_predicate Wlp_bad_d / wlp_bad_m (ω J z o r) in M using I, hE :=
  ⟪(∃ i ∈ ω, ∃ x ∈ ω, ∃ k ∈ ω, ∃ a ∈ ω,
      Wlp_right_d(ω, J, r, i, x) ∧ Np_d(J, z, x, k) ∧ Wlp_left_d(ω, J, r, k, a) ∧ a ≠ o) ∨
    (∃ i ∈ ω, ∃ j ∈ ω, ∃ x ∈ ω, ∃ y ∈ ω, ∃ l ∈ ω, ∃ k ∈ ω, ∃ a ∈ ω,
      KP.succ0_sat_l(j, i) ∧ Wlp_right_d(ω, J, r, i, x) ∧ Wlp_right_d(ω, J, r, j, y) ∧
      Np_d(J, y, x, l) ∧ Np_d(J, o, l, k) ∧ Wlp_left_d(ω, J, r, k, a) ∧ a ≠ o)⟫

private theorem wlp_left_pair_l {ω J r p f i a : M.Domain}
    (pairing : Npair_d I ω J) (paired : Rp_d I J p f r) (ff : M.IsSetFunctionFromTo I f ω ω)
    (hi : M.mem i ω) (ha : M.mem a ω) :
    Wlp_left_d I ω J r i a ↔ M.PairMember I i a p := by
  constructor
  · rintro ⟨b, _, v, _, np, row⟩
    obtain ⟨a', b', left, _, named⟩ := (paired.2 i v).mp row
    exact (np_injective_l I pairing named np).1 ▸ left
  · intro left
    obtain ⟨b, hb, right⟩ := ff.2.2 i hi
    obtain ⟨v, hv, named⟩ := np_total_l I pairing ha hb
    exact ⟨b, hb, v, hv, named, (paired.2 i v).mpr ⟨a, b, left, right, named⟩⟩

private theorem wlp_right_pair_l {ω J r p f i b : M.Domain}
    (pairing : Npair_d I ω J) (paired : Rp_d I J p f r) (fp : M.IsSetFunctionFromTo I p ω ω)
    (hi : M.mem i ω) (hb : M.mem b ω) :
    Wlp_right_d I ω J r i b ↔ M.PairMember I i b f := by
  constructor
  · rintro ⟨a, _, v, _, np, row⟩
    obtain ⟨a', b', _, right, named⟩ := (paired.2 i v).mp row
    exact (np_injective_l I pairing named np).2 ▸ right
  · intro right
    obtain ⟨a, ha, left⟩ := fp.2.2 i hi
    obtain ⟨v, hv, named⟩ := np_total_l I pairing ha hb
    exact ⟨a, ha, v, hv, named, (paired.2 i v).mpr ⟨a, b, left, right, named⟩⟩

private theorem wlp_bad_positions_l {ω J z o r : M.Domain}
    (h : Wlp_bad_d I ω J z o r) :
    ∃ positions : List M.Domain, (∀ i ∈ positions, M.mem i ω) ∧
      ∀ s, (∀ i ∈ positions, ∀ v, M.PairMember I i v r → M.PairMember I i v s) →
        Wlp_bad_d I ω J z o s := by
  rcases h with field | edge
  · obtain ⟨i, hi, x, hx, k, hk, a, ha, right, named, left, ne⟩ := field
    refine ⟨[i, k], ?_, ?_⟩
    · intro q hq
      simp at hq
      rcases hq with rfl | rfl
      · exact hi
      · exact hk
    · intro s move
      obtain ⟨b, hb, v, hv, np, riv⟩ := right
      obtain ⟨c, hc, w, hw, nq, rkw⟩ := left
      exact Or.inl ⟨i, hi, x, hx, k, hk, a, ha,
        ⟨b, hb, v, hv, np, move i (by simp) v riv⟩, named,
        ⟨c, hc, w, hw, nq, move k (by simp) w rkw⟩, ne⟩
  · obtain ⟨i, hi, j, hj, x, hx, y, hy, l, hl, k, hk, a, ha, succ, rightI, rightJ, pair, tag, left, ne⟩ := edge
    refine ⟨[i, j, k], ?_, ?_⟩
    · intro q hq
      simp at hq
      rcases hq with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    · intro s move
      obtain ⟨b, hb, v, hv, np, riv⟩ := rightI
      obtain ⟨c, hc, w, hw, nq, rjw⟩ := rightJ
      obtain ⟨d, hd, t, ht, nt, rkt⟩ := left
      exact Or.inr ⟨i, hi, j, hj, x, hx, y, hy, l, hl, k, hk, a, ha, succ,
        ⟨b, hb, v, hv, np, move i (by simp) v riv⟩,
        ⟨c, hc, w, hw, nq, move j (by simp) w rjw⟩, pair, tag,
        ⟨d, hd, t, ht, nt, move k (by simp) t rkt⟩, ne⟩

private theorem wlp_good_pair_l {ω J z o p f r : M.Domain}
    (ext : Extensional M) (pairing : Npair_d I ω J) (hz : M.mem z ω) (ho : M.mem o ω)
    (paired : Rp_d I J p f r)
    (fp : M.IsSetFunctionFromTo I p ω ω) (ff : M.IsSetFunctionFromTo I f ω ω) :
    (¬ Wlp_bad_d I ω J z o r) ↔ Wlp_descent_d I ω J z o p f := by
  have left {i a} (hi : M.mem i ω) (ha : M.mem a ω) :=
    wlp_left_pair_l I pairing paired ff hi ha
  have right {i b} (hi : M.mem i ω) (hb : M.mem b ω) :=
    wlp_right_pair_l I pairing paired fp hi hb
  constructor
  · intro good
    constructor
    · intro i hi x hx row
      obtain ⟨k, hk, named⟩ := np_total_l I pairing hz hx
      obtain ⟨a, ha, value⟩ := fp.2.2 k hk
      have eq : a = o := Classical.byContradiction fun ne =>
        good (Or.inl ⟨i, hi, x, hx, k, hk, a, ha, (right hi hx).mpr row, named,
          (left hk ha).mpr value, fun same => ne (ext.eq_of_same_members a o same)⟩)
      exact ⟨k, hk, named, eq ▸ value⟩
    · intro i hi j hj x hx y hy succ rowI rowJ
      obtain ⟨l, hl, named⟩ := np_total_l I pairing hy hx
      obtain ⟨k, hk, tag⟩ := np_total_l I pairing ho hl
      obtain ⟨a, ha, value⟩ := fp.2.2 k hk
      have eq : a = o := Classical.byContradiction fun ne =>
        good (Or.inr ⟨i, hi, j, hj, x, hx, y, hy, l, hl, k, hk, a, ha, succ,
          (right hi hx).mpr rowI, (right hj hy).mpr rowJ, named, tag, (left hk ha).mpr value,
          fun same => ne (ext.eq_of_same_members a o same)⟩)
      exact ⟨l, hl, named, k, hk, tag, eq ▸ value⟩
  · intro descent bad
    rcases bad with field | edge
    · obtain ⟨i, hi, x, hx, k, hk, a, ha, read, named, mark, ne⟩ := field
      obtain ⟨k', _, named', one⟩ := descent.1 i hi x hx ((right hi hx).mp read)
      have eq := np_unique_l I pairing named named'
      subst k'
      have equal := fp.1.2 k a o ((left hk ha).mp mark) one
      exact ne (fun x => by rw [equal])
    · obtain ⟨i, hi, j, hj, x, hx, y, hy, l, hl, k, hk, a, ha, succ, readI, readJ, named, tag, mark, ne⟩ := edge
      obtain ⟨l', _, named', k', _, tag', one⟩ :=
        descent.2 i hi j hj x hx y hy succ ((right hi hx).mp readI) ((right hj hy).mp readJ)
      have eq := np_unique_l I pairing named named'
      subst l'
      have eq := np_unique_l I pairing tag tag'
      subst k'
      have equal := fp.1.2 k a o ((left hk ha).mp mark) one
      exact ne (fun x => by rw [equal])

end Observation

variable (Z : M.Models ZF)

private theorem wlp_bound_positions_l (K : M.Models KP) {ω : M.Domain} (hω : M.IsOmega ω)
    (positions : List M.Domain) (inside : ∀ i ∈ positions, M.mem i ω) :
    ∃ n, M.mem n ω ∧ ∀ i ∈ positions, M.mem i n := by
  have ord := hω.isOrdinal K
  induction positions with
  | nil =>
    obtain ⟨z, _, hz⟩ := hω.1.1
    exact ⟨z, hz, by simp⟩
  | cons i positions ih =>
    have hi := inside i (by simp)
    obtain ⟨n, hn, old⟩ := ih (fun j hj => inside j (List.mem_cons_of_mem i hj))
    obtain ⟨m, successor, hm⟩ := hω.1.2 i hi
    rcases ord.compare_eq_l K.1 hm hn with eq | lt | gt
    · subst m
      exact ⟨n, hn, fun j hj => (List.mem_cons.mp hj).elim
        (fun e => e.symm ▸ successor.predecessor_mem) (old j)⟩
    · exact ⟨n, hn, fun j hj => (List.mem_cons.mp hj).elim
        (fun e => e.symm ▸ ord.wellOrder.linear.trans i hi m hm n hn successor.predecessor_mem lt) (old j)⟩
    · refine ⟨m, hm, fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ successor.predecessor_mem) ?_⟩
      intro hj
      exact ord.wellOrder.linear.trans j (inside j (List.mem_cons_of_mem i hj)) n hn m hm (old j hj) gt

private theorem wlp_descent_tree_l {ω B A J z o : M.Domain}
    (hB : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (hA : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ω A) :
    ∃ T, ∀ r, M.mem r B → (Branch_d A T r ↔ ¬ Wlp_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z o r) := by
  obtainₛ T, read := ⟪s ∈ A | ¬ Wlp_bad_d(ω, J, z, o, s)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨T, fun r hr => ⟨?_, ?_⟩⟩
  · intro branch bad
    obtain ⟨positions, inside, transfer⟩ := wlp_bad_positions_l (kp_pair_l (ZF.modelsKP Z)) bad
    obtain ⟨n, hn, bounded⟩ := wlp_bound_positions_l (ZF.modelsKP Z) hB.1 positions inside
    have f := (hB.2 r).mp hr
    obtain ⟨s, fs, hsr, _⟩ := ds_prefix_l (kp_pair_l (ZF.modelsKP Z)) Z hB.1 f hn
    have hs := (hA s).mpr ⟨n, hn, fs⟩
    have sub := (ds_restrict_iff_l (kp_pair_l (ZF.modelsKP Z)) fs f.1).mp hsr
    exact ((read s).mp (branch s hs sub)).2
      (transfer s (fun i hi v row => (hsr.2 i v).mpr ⟨bounded i hi, row⟩))
  · intro good s hs sub
    apply (read s).mpr
    refine ⟨hs, fun bad => good ?_⟩
    obtain ⟨_, _, transfer⟩ := wlp_bad_positions_l (kp_pair_l (ZF.modelsKP Z)) bad
    exact transfer r (fun i _ v ⟨w, code, hw⟩ => ⟨w, code, sub w hw⟩)

/-- 载体和边的局部错误由有限前缀见证，故良基性收益是闭树体投影的相对补。 -/
theorem wlp_payoff_coanalytic_l {ω B A J z o U : M.Domain}
    (hB : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (hA : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ω A) (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (hz : M.mem z ω) (ho : M.mem o ω)
    (payoff : ∀ p, M.mem p U ↔ M.mem p B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o p) :
    Coan_d (kp_pair_l (ZF.modelsKP Z)) ω A B J U := by
  obtain ⟨T, branch⟩ := wlp_descent_tree_l Z (J := J) (z := z) (o := o) hB hA
  obtain ⟨R, K, body, project, analytic⟩ := an_tree_l (kp_pair_l (ZF.modelsKP Z)) Z hB.1 hA count (B := B) (J := J) T
  refine ⟨K, analytic, fun p => (payoff p).trans (and_congr_right fun hp => ?_)⟩
  have fp := (hB.2 p).mp hp
  constructor
  · intro wins loss
    obtain ⟨_, f, r, hf, hr, pair, plotted⟩ := (project p).mp loss
    exact wins f hf ((wlp_good_pair_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pairing hz ho pair fp ((hB.2 f).mp hf)).mp
      ((branch r hr).mp ((body r).mp plotted).2))
  · intro noLoss f hf descent
    have ff := (hB.2 f).mp hf
    obtain ⟨r, fr, pair⟩ := rp_exists_l (kp_pair_l (ZF.modelsKP Z)) Z pairing fp ff
    have hr := (hB.2 r).mpr fr
    have plotted := (body r).mpr ⟨hr,
      (branch r hr).mpr ((wlp_good_pair_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pairing hz ho pair fp ff).mpr descent)⟩
    exact noLoss ((project p).mpr ⟨hp, f, r, hf, hr, pair, plotted⟩)

end YesMetaZFC.SetTheory.LargeCardinal
