import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.TransitiveClosure

/-! # Neeman 引理 4.2.8 的前缀并图

每份记录依次编码末端、后继长度及 E、ρ、K、k、χ、π、τ 七张图。
定义 4.2.7 保留前四张图在末端以下的行，后三张图还保留末端行。
沿模型内部的 ω 传播相邻保持关系，由替代构造各列的实际并图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

def it_intermediary_prefix_bound_l (a : Fin 7) : Fin 9 :=
  if a.val < 4 then 0 else 1

def it_intermediary_prefix_column_l (a : Fin 7) : Fin 9 :=
  ⟨a.val + 2, by omega⟩

section
variable (b c : Fin 9)

private set_predicate It_intermediary_prefix_entry_d / it_intermediary_prefix_entry_m[b,c]
    (F i x) in M using (Extensional M) :=
  ⟪∃ v : 9, ∃ n s, rd_entry0_sat_l(n,s,F) ∧ rt_tuple_sat_l(v,s) ∧ i ∈ v[b] ∧ rd_entry0_sat_l(i,x,v[c])⟫

private set_predicate It_intermediary_prefix_keep_d / it_intermediary_prefix_keep_m[b,c]
    (s t) in M satisfies it_intermediary_prefix_keep_read_l :=
  ⟪∃ v : 9, ∃ w : 9, rt_tuple_sat_l(v,s) ∧ rt_tuple_sat_l(w,t) ∧
    ∀ i x, i ∈ v[b] → rd_entry0_sat_l(i,x,v[c]) → i ∈ w[b] ∧ rd_entry0_sat_l(i,x,w[c])⟫

end

@[simp] private theoremₛ it_intermediary_prefix_keep_closed_l {d} (b c : Fin 9) (s t : Term d)
    (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (it_intermediary_prefix_keep_m b c s t).FreeClosed := by
  simp -implicitDefEqProofs [hs, ht]

private theoremₛ it_intermediary_prefix_keep_sat_l (hE : Extensional M) .. (η : Env M d) (b c s t) :
    Formula.satisfies η (it_intermediary_prefix_keep_m b c s t) ↔
      It_intermediary_prefix_keep_d b c (s.eval η) (t.eval η) :=
  it_intermediary_prefix_keep_read_l b c hE η s t

private theoremₛ it_intermediary_prefix_keep_trans_l {b c : Fin 9} {s t r : M.Domain}
    (st : It_intermediary_prefix_keep_d b c s t)
    (tr : It_intermediary_prefix_keep_d b c t r) : It_intermediary_prefix_keep_d b c s r := by
  obtain_dep ⟨v,w,vs,wt,keep⟩ := st
  obtain_dep ⟨w',z,wt',zr,keep'⟩ := tr
  have eq : w' = w := rt_tuple_inj_l wt' wt
  subst w'
  refine ⟨v,z,vs,zr,fun i x hi ix => ?_⟩
  obtain ⟨hj,jx⟩ := keep i x hi ix
  exact keep' i x hj jx

variable (Z : M.Models ZF)

/-- 单份前缀记录的图与保留范围。k 图可含末端恒等图。 -/
structure It_intermediary_prefix_table_d (α : M.Domain) (v : Fin 9 → M.Domain) : Prop where
  terminal : M.mem (v 0) α
  length : M.SuccessorOf (v 1) (v 0)
  function : ∀ a, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v (it_intermediary_prefix_column_l a))
  total : ∀ a i, M.mem i (v (it_intermediary_prefix_bound_l a)) →
    ∃ x, Rd_entry_d i x (v (it_intermediary_prefix_column_l a))

/-- 内部自然数记录相邻前缀的保持关系。共尾性只需要严格位于某个旧末端以下。 -/
structure It_intermediary_prefix_tables_d (ω α D F : M.Domain) : Prop where
  function : Fn0_d ω D F
  rows : ∀ n s, Rd_entry_d n s F → ∃ v : Fin 9 → M.Domain,
    Rt_tuple_d v s ∧ It_intermediary_prefix_table_d Z α v
  cofinal : ∀ i, M.mem i α → ∃ n s, ∃ v : Fin 9 → M.Domain,
    Rd_entry_d n s F ∧ Rt_tuple_d v s ∧ M.mem i (v 0)
  next : ∀ n m s t, M.SuccessorOf m n → Rd_entry_d n s F → Rd_entry_d m t F →
    ∀ (v w : Fin 9 → M.Domain), Rt_tuple_d v s → Rt_tuple_d w t →
    ∀ a i x, M.mem i (v (it_intermediary_prefix_bound_l a)) →
      Rd_entry_d i x (v (it_intermediary_prefix_column_l a)) →
      M.mem i (w (it_intermediary_prefix_bound_l a)) ∧
        Rd_entry_d i x (w (it_intermediary_prefix_column_l a))

/-- 构造指定列在 α 上的实际并图，并给出逐行读取、精确前缀限制和唯一性。 -/
theoremₛ It_intermediary_prefix_tables_d.column_union_l {ω α D F : M.Domain}
    (hω : M.IsOmega ω) (oα : M.IsOrdinal α)
    (prefixes : It_intermediary_prefix_tables_d Z ω α D F) (a : Fin 7) :
    let b := it_intermediary_prefix_bound_l a
    let c := it_intermediary_prefix_column_l a
    ∃ H, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α H ∧
      (∀ i x, Rd_entry_d i x H ↔ ∃ v : Fin 9 → M.Domain, ∃ n s,
        Rd_entry_d n s F ∧ Rt_tuple_d v s ∧ M.mem i (v b) ∧ Rd_entry_d i x (v c)) ∧
      (∀ n s (v : Fin 9 → M.Domain), Rd_entry_d n s F → Rt_tuple_d v s →
        ∀ i, M.mem i (v b) → ∀ x, Rd_entry_d i x H ↔ Rd_entry_d i x (v c)) ∧
      ∀ U, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U → M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U →
        (∀ n s (v : Fin 9 → M.Domain), Rd_entry_d n s F → Rt_tuple_d v s →
          ∀ i, M.mem i (v b) → ∀ x, Rd_entry_d i x (v c) → Rd_entry_d i x U) → U = H := by
  let b := it_intermediary_prefix_bound_l a
  let c := it_intermediary_prefix_column_l a
  have row {n s : M.Domain} {v : Fin 9 → M.Domain}
      (ns : Rd_entry_d n s F) (vs : Rt_tuple_d v s) : It_intermediary_prefix_table_d Z α v := by
    obtain_dep ⟨w,ws,table⟩ := prefixes.rows n s ns
    exact rt_tuple_inj_l ws vs ▸ table
  have below {n s i : M.Domain} {v : Fin 9 → M.Domain}
      (ns : Rd_entry_d n s F) (vs : Rt_tuple_d v s) (hi : M.mem i (v b)) : M.mem i α := by
    have table := row ns vs
    by_cases strict : a.val < 4
    · have hi' : M.mem i (v 0) := by
        simpa only [b, it_intermediary_prefix_bound_l, if_pos strict] using hi
      exact oα.transitive (v 0) table.terminal i hi'
    · have hi' : M.mem i (v 1) := by
        simpa only [b, it_intermediary_prefix_bound_l, if_neg strict] using hi
      rcases (table.length i).mp hi' with lt | eq
      · exact oα.transitive (v 0) table.terminal i lt
      · exact (Z.1.eq_of_same_members i (v 0) eq).symm ▸ table.terminal
  have total i (hi : M.mem i α) : ∃ x, It_intermediary_prefix_entry_d b c F i x := by
    obtain_dep ⟨n,s,v,ns,vs,iv⟩ := prefixes.cofinal i hi
    have iv' : M.mem i (v b) := by
      by_cases strict : a.val < 4
      · simpa only [b, it_intermediary_prefix_bound_l, if_pos strict] using iv
      · simpa only [b, it_intermediary_prefix_bound_l, if_neg strict] using
          (((row ns vs).length i).mpr (Or.inl iv))
    obtain_dep ⟨x,ix⟩ := (row ns vs).total a i iv'
    exact ⟨x,v,n,s,ns,vs,iv',ix⟩
  have recording := fn0_function_l (ZF.modelsKP Z) prefixes.function
  let η : Env M 0 := ⟨Fin.elim0, fun _ => F⟩
  let φ : BinarySchema 0 := { code := closedₛ it_intermediary_prefix_keep_m b c (.bound 1) .newest }
  have sat s t : φ.denote η s t ↔ It_intermediary_prefix_keep_d b c s t :=
    readₛ it_intermediary_prefix_keep_sat_l Z.1 ..
  have chain := ZF.rel_chain_l (kp_pair_l (ZF.modelsKP Z)) Z φ η hω recording
    (fun _ _ _ _ _ _ st tr => (sat _ _).mpr
      (it_intermediary_prefix_keep_trans_l ((sat _ _).mp st) ((sat _ _).mp tr)))
    (fun n m s t succ ns mt => by
      obtain_dep ⟨v,vs,_⟩ := prefixes.rows n s ns
      obtain_dep ⟨w,wt,_⟩ := prefixes.rows m t mt
      exact (sat _ _).mpr ⟨v,w,vs,wt,prefixes.next n m s t succ ns mt v w vs wt a⟩)
  have carry {n m s t : M.Domain} {v w : Fin 9 → M.Domain}
      (nm : M.mem n m) (ns : Rd_entry_d n s F) (mt : Rd_entry_d m t F)
      (vs : Rt_tuple_d v s) (wt : Rt_tuple_d w t) :
      ∀ i x, M.mem i (v b) → Rd_entry_d i x (v c) → Rd_entry_d i x (w c) := by
    obtain_dep ⟨v',w',vs',wt',keep⟩ := (sat s t).mp (chain n m s t nm ns mt)
    have ev : v' = v := rt_tuple_inj_l vs' vs
    have ew : w' = w := rt_tuple_inj_l wt' wt
    subst v' w'
    exact fun i x hi ix => (keep i x hi ix).2
  have unique i x y (hx : It_intermediary_prefix_entry_d b c F i x)
      (hy : It_intermediary_prefix_entry_d b c F i y) : x = y := by
    obtain_dep ⟨v,n,s,ns,vs,vi,ix⟩ := hx
    obtain_dep ⟨w,m,t,mt,wt,wi,iy⟩ := hy
    rcases (hω.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare
      n (prefixes.function.bound_l ns).1 m (prefixes.function.bound_l mt).1 with eq | nm | mn
    · have eq := Z.1.eq_of_same_members n m eq
      subst m
      have eq := recording.1.2 n t s mt ns
      subst t
      have eq : w = v := rt_tuple_inj_l wt vs
      subst w
      exact ((row ns vs).function a).2 i x y ix iy
    · exact ((row mt wt).function a).2 i x y (carry nm ns mt vs wt i x vi ix) iy
    · exact ((row ns vs).function a).2 i x y ix (carry mn mt ns wt vs i y wi iy)
  obtain_dep ⟨B,bt,db,_⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z D
  obtainₛ H, hf, hr := ⟪i ∈ α ↦ x ∈ B | It_intermediary_prefix_entry_d[b,c] (F,i,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound =>
    intro i x _ hx
    obtain_dep ⟨v,n,s,ns,vs,_,p,tag,hp⟩ := hx
    have vc : M.mem (v c) B := Rt_tuple_d.members_l (k := 8) (v := v)
      vs bt (bt D db s (prefixes.function.bound_l ns).2) c
    exact (tag.mem_l M bt (bt (v c) vc p hp)).2
  have read i x : Rd_entry_d i x H ↔ It_intermediary_prefix_entry_d b c F i x := by
    refine (hr i x).trans ⟨And.right, fun hx => ⟨?_,hx⟩⟩
    obtain_dep ⟨v,n,s,ns,vs,hi,_⟩ := hx
    exact below ns vs hi
  refine ⟨H,hf.1,hf.2.1,read,?_,?_⟩
  · intro n s v ns vs i hi x
    refine ⟨fun hx => ?_, fun ix => (read i x).mpr ⟨v,n,s,ns,vs,hi,ix⟩⟩
    obtain_dep ⟨y,iy⟩ := (row ns vs).total a i hi
    have eq := unique i x y ((read i x).mp hx) ⟨v,n,s,ns,vs,hi,iy⟩
    exact eq.symm ▸ iy
  · intro U uf ud keepRows
    have forward {i x : M.Domain} (hx : Rd_entry_d i x H) : Rd_entry_d i x U := by
      obtain_dep ⟨v,n,s,ns,vs,hi,ix⟩ := (read i x).mp hx
      exact keepRows n s v ns vs i hi x ix
    have reverse {i x : M.Domain} (hx : Rd_entry_d i x U) : Rd_entry_d i x H := by
      have hi := (ud i).mpr ⟨x,hx⟩
      obtain_dep ⟨y,hy⟩ := (hf.2.1 i).mp hi
      exact (uf.2 i y x (forward hy) hx) ▸ hy
    apply Z.1.eq_of_same_members U H
    intro p
    constructor
    · intro hp
      obtain_dep ⟨i,x,tag⟩ := uf.1 p hp
      obtain_dep ⟨q,tag',hq⟩ := reverse (show Rd_entry_d i x U from ⟨p,tag,hp⟩)
      exact kpair_unique_l M Z.1 tag' tag ▸ hq
    · intro hp
      obtain_dep ⟨i,x,tag⟩ := hf.1.1 p hp
      obtain_dep ⟨q,tag',hq⟩ := forward (show Rd_entry_d i x H from ⟨p,tag,hp⟩)
      exact kpair_unique_l M Z.1 tag' tag ▸ hq

end YesMetaZFC.SetTheory.LargeCardinal
