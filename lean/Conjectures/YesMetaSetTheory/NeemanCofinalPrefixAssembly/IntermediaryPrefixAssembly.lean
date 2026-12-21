import Conjectures.YesMetaSetTheory.NeemanIntermediaryPrefixUnion.IntermediaryPrefixUnion
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch

/-! # Neeman 4.2.7–4.2.8 的前缀记录与七列并图

终点图和七张档案图均以同一个内部 ω 为定义域。每个档案值是该前缀
的一张原图。由替代构造实际的九元记录表，再作七列相容并。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

set_predicate It_intermediary_prefix_code_d / it_intermediary_prefix_code_m
    (A G:7 n s) in M using (Extensional M) :=
  ⟪∃ v : 9, rt_tuple_sat_l(v,s) ∧ rd_entry0_sat_l(n,v[0] ,A) ∧
    KP.succ0_sat_l(v[1] ,v[0]) ∧
    ⋀ᶠ a : 7, rd_entry0_sat_l(n, v[⌜it_intermediary_prefix_column_l a⌝ₛ] , G[⌜a⌝ₛ])⟫

private theoremₛ it_prefix_finite_values_l {k : Nat} (P : Fin k → M.Domain → Prop)
    (total : ∀ a, ∃ x, P a x) : ∃ v : Fin k → M.Domain, ∀ a, P a (v a) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := total 0
    obtain ⟨v,hv⟩ := ih (fun a y => P a.succ y) (fun a => total a.succ)
    refine ⟨Fin.cases x v, fun a => Fin.cases
      (motive := fun b => P b (Fin.cases x v b)) ?_ (fun b => ?_) a⟩
    · simpa only [Fin.cases_zero] using hx
    · simpa only [Fin.cases_succ] using hv b

private theoremₛ it_prefix_column_succ_l (a : Fin 7) :
    it_intermediary_prefix_column_l a = a.succ.succ :=
  Fin.ext rfl

variable (Z : M.Models ZF)

include Z in
/-- 原末端以下的四列只保留严格前缀，后面三列还保留原末端。 -/
private theoremₛ it_prefix_record_bound_l {v : Fin 9 → M.Domain}
    (succ : M.SuccessorOf (v 1) (v 0)) (a : Fin 7) (i : M.Domain) :
    M.mem i (v (it_intermediary_prefix_bound_l a)) ↔
      M.mem i (v 0) ∨ 4 ≤ a.val ∧ i = v 0 := by
  by_cases strict : a.val < 4
  · rw [it_intermediary_prefix_bound_l, if_pos strict]
    exact ⟨Or.inl, fun h => h.elim id (fun h => (Nat.not_le_of_gt strict h.1).elim)⟩
  · rw [it_intermediary_prefix_bound_l, if_neg strict]
    have wide : 4 ≤ a.val := by omega
    exact (succ i).trans (or_congr Iff.rfl
      ⟨fun eq => ⟨wide, Z.1.eq_of_same_members i (v 0) eq⟩,
        fun ⟨_,eq⟩ => eq ▸ fun _ => Iff.rfl⟩)

/-- 同一共尾原枝上的前缀档案。相邻行按定义 4.2.7 保持其实际图值。 -/
structure It_intermediary_prefix_columns_d (ω α T A : M.Domain)
    (G : Fin 7 → M.Domain) : Prop where
  endpoints : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A
  endpoint_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) ω A
  archives : ∀ a, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (G a)
  archive_domain : ∀ a, M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) ω (G a)
  terminal : ∀ n β, Rd_entry_d n β A → M.mem β α ∧ Rd_entry_d β α T
  increasing : ∀ n m β γ, M.SuccessorOf m n → Rd_entry_d n β A → Rd_entry_d m γ A → M.mem β γ
  covers_branch : ∀ j, M.mem j α → Rd_entry_d j α T →
    ∃ n β, Rd_entry_d n β A ∧ Rd_entry_d j β T
  graph : ∀ n β a H, Rd_entry_d n β A → Rd_entry_d n H (G a) →
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧
      ∀ i, (M.mem i β ∨ 4 ≤ a.val ∧ i = β) → ∃ x, Rd_entry_d i x H
  keep : ∀ n m β γ a H J, M.SuccessorOf m n → Rd_entry_d n β A → Rd_entry_d m γ A →
    Rd_entry_d n H (G a) → Rd_entry_d m J (G a) →
    ∀ i x, (M.mem i β ∨ 4 ≤ a.val ∧ i = β) → Rd_entry_d i x H → Rd_entry_d i x J

private theoremₛ It_intermediary_prefix_columns_d.record_table_l
    {ω α len T A : M.Domain} {G : Fin 7 → M.Domain}
    (columns : It_intermediary_prefix_columns_d Z ω α T A G)
    (order : It_order_d len T) (hα : M.mem α len) (limit : M.IsLimitOrdinal α) :
    ∃ D F, It_intermediary_prefix_tables_d Z ω α D F ∧
      ∀ n s, Rd_entry_d n s F ↔ It_intermediary_prefix_code_d A G n s := by
  obtainₛ D, _range, F, graph, entries := ⟪n ∈ ω ↦ s | It_intermediary_prefix_code_d(A,G,n,s)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro n hn
    obtain_dep ⟨β,hβ⟩ := (columns.endpoint_domain n).mp hn
    obtain_dep ⟨γ,_,succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (limit.1.mem (columns.terminal n β hβ).1)
    obtain_dep ⟨g,hg⟩ := it_prefix_finite_values_l (fun a H => Rd_entry_d n H (G a))
      (fun a => (columns.archive_domain a n).mp hn)
    let v : Fin 9 → M.Domain := Fin.cases β (Fin.cases γ g)
    obtain_dep ⟨s,code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (n := 8) v
    refine ⟨s,v,code,hβ,succ,?_⟩
    intro a
    simpa only [it_prefix_column_succ_l, v, Fin.cases_succ] using hg a
  case unique =>
    intro n _ s t hs ht
    obtain_dep ⟨v,vs,vβ,vγ,vGraphs⟩ := hs
    obtain_dep ⟨w,wt,wβ,wγ,wGraphs⟩ := ht
    have hβ := columns.endpoints.2 n (v 0) (w 0) vβ wβ
    have hγ : v 1 = w 1 := Structure.SuccessorOf.eq Z.1 vγ (hβ.symm ▸ wγ)
    have eq : v = w := by
      funext i
      refine Fin.cases (motive := fun j => v j = w j) hβ
        (Fin.cases hγ (fun a => ?_)) i
      have h := (columns.archives a).2 n _ _ (vGraphs a) (wGraphs a)
      simpa only [it_prefix_column_succ_l] using h
    subst w
    exact rt_tuple_unique_l Z.1 vs wt
  have fn : Fn0_d ω D F := fn0_of_function_l (ZF.modelsKP Z) graph
  have read n s : Rd_entry_d n s F ↔ It_intermediary_prefix_code_d A G n s := by
    refine (entries n s).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain_dep ⟨v,_,row,_,_⟩ := h
    exact (columns.endpoint_domain n).mpr ⟨v 0,row⟩
  have coordinates {n s : M.Domain} {v : Fin 9 → M.Domain}
      (ns : Rd_entry_d n s F) (code : Rt_tuple_d v s) :
      Rd_entry_d n (v 0) A ∧ M.SuccessorOf (v 1) (v 0) ∧
        ∀ a, Rd_entry_d n (v (it_intermediary_prefix_column_l a)) (G a) := by
    obtain_dep ⟨w,pack,endpoint,length,charts⟩ := (read n s).mp ns
    exact rt_tuple_inj_l pack code ▸ ⟨endpoint,length,charts⟩
  refine ⟨D,F,⟨fn,?_,?_,?_⟩,read⟩
  · intro n s ns
    obtain_dep ⟨v,code,endpoint,length,charts⟩ := (read n s).mp ns
    refine ⟨v,code,⟨(columns.terminal n (v 0) endpoint).1,length,?_,?_⟩⟩
    · intro a
      exact (columns.graph n (v 0) a _ endpoint (charts a)).1
    · intro a i hi
      exact (columns.graph n (v 0) a _ endpoint (charts a)).2 i
        ((it_prefix_record_bound_l Z length a i).mp hi)
  · intro i hi
    obtain_dep ⟨j,hj,ij⟩ := limit.2.2 i hi
    obtain_dep ⟨k,hk,kα,jk⟩ := order.cofinal α hα limit j hj
    have ik : M.mem i k := jk.elim (fun eq => eq ▸ ij)
      (fun lt => (limit.1.mem hk).transitive j lt i ij)
    obtain_dep ⟨n,β,nβ,kβ⟩ := columns.covers_branch k hk kα
    have iβ : M.mem i β := (order.forward k β kβ).elim (fun eq => eq ▸ ik)
      (fun lt => (limit.1.mem (columns.terminal n β nβ).1).transitive k lt i ik)
    obtain_dep ⟨s,_,ns⟩ := fn.2.1 n ((columns.endpoint_domain n).mpr ⟨β,nβ⟩)
    obtain_dep ⟨v,code,endpoint,_,_⟩ := (read n s).mp ns
    have eq := columns.endpoints.2 n β (v 0) nβ endpoint
    exact ⟨n,s,v,ns,code,eq ▸ iβ⟩
  · intro n m s t succ ns mt v w vs wt a i x hi ix
    obtain_dep ⟨vβ,vγ,vGraphs⟩ := coordinates ns vs
    obtain_dep ⟨wβ,wγ,wGraphs⟩ := coordinates mt wt
    have grow := columns.increasing n m (v 0) (w 0) succ vβ wβ
    have old := (it_prefix_record_bound_l Z vγ a i).mp hi
    have newer : M.mem i (w 0) := old.elim
      ((limit.1.mem (columns.terminal m (w 0) wβ).1).transitive (v 0) grow i)
      (fun h => h.2.symm ▸ grow)
    exact ⟨(it_prefix_record_bound_l Z wγ a i).mpr (Or.inl newer),
      columns.keep n m (v 0) (w 0) a _ _ succ vβ wβ (vGraphs a) (wGraphs a) i x old ix⟩

/-- 七张并图使用同一已编码的前缀序列。逐行等价直接回读原档案，
    并给出每张旧图在自身保留范围内的精确限制。 -/
theoremₛ It_intermediary_prefix_columns_d.assemble_l
    {ω α len T A : M.Domain} {G : Fin 7 → M.Domain} (hω : M.IsOmega ω)
    (columns : It_intermediary_prefix_columns_d Z ω α T A G)
    (order : It_order_d len T) (hα : M.mem α len) (limit : M.IsLimitOrdinal α) :
    ∃ D F, It_intermediary_prefix_tables_d Z ω α D F ∧
      (∀ n s, Rd_entry_d n s F ↔ It_intermediary_prefix_code_d A G n s) ∧
      ∃ U : Fin 7 → M.Domain, ∀ a,
        M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (U a) ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α (U a) ∧
        (∀ i x, Rd_entry_d i x (U a) ↔ ∃ n β H, Rd_entry_d n β A ∧ Rd_entry_d n H (G a) ∧
          (M.mem i β ∨ 4 ≤ a.val ∧ i = β) ∧ Rd_entry_d i x H) ∧
        ∀ n β H, Rd_entry_d n β A → Rd_entry_d n H (G a) →
          ∀ i, (M.mem i β ∨ 4 ≤ a.val ∧ i = β) → ∀ x, Rd_entry_d i x (U a) ↔ Rd_entry_d i x H := by
  obtain_dep ⟨D,F,tables,read⟩ := columns.record_table_l Z order hα limit
  refine ⟨D,F,tables,read,?_⟩
  refine it_prefix_finite_values_l (fun a H =>
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α H ∧
      (∀ i x, Rd_entry_d i x H ↔ ∃ n β J, Rd_entry_d n β A ∧ Rd_entry_d n J (G a) ∧
        (M.mem i β ∨ 4 ≤ a.val ∧ i = β) ∧ Rd_entry_d i x J) ∧
      ∀ n β J, Rd_entry_d n β A → Rd_entry_d n J (G a) →
        ∀ i, (M.mem i β ∨ 4 ≤ a.val ∧ i = β) → ∀ x, Rd_entry_d i x H ↔ Rd_entry_d i x J) ?_
  intro a
  obtain_dep ⟨H,fn,dom,rows,restricts,_⟩ := tables.column_union_l Z hω limit.1 a
  have find {n β J : M.Domain} (nβ : Rd_entry_d n β A) (nJ : Rd_entry_d n J (G a)) :
      ∃ s, ∃ v : Fin 9 → M.Domain, Rd_entry_d n s F ∧ Rt_tuple_d v s ∧
        M.SuccessorOf (v 1) (v 0) ∧ v 0 = β ∧ v (it_intermediary_prefix_column_l a) = J := by
    obtain_dep ⟨s,_,ns⟩ := tables.function.2.1 n ((columns.endpoint_domain n).mpr ⟨β,nβ⟩)
    obtain_dep ⟨v,code,endpoint,succ,charts⟩ := (read n s).mp ns
    exact ⟨s,v,ns,code,succ,columns.endpoints.2 n _ _ endpoint nβ,
      (columns.archives a).2 n _ _ (charts a) nJ⟩
  refine ⟨H,fn,dom,?_,?_⟩
  · intro i x
    constructor
    · intro hx
      obtain_dep ⟨v,n,s,ns,code,hi,ix⟩ := (rows i x).mp hx
      obtain_dep ⟨w,pack,endpoint,succ,charts⟩ := (read n s).mp ns
      have eq : w = v := rt_tuple_inj_l pack code
      subst w
      exact ⟨n,v 0,v (it_intermediary_prefix_column_l a),endpoint,charts a,
        (it_prefix_record_bound_l Z succ a i).mp hi,ix⟩
    · rintro ⟨n,β,J,nβ,nJ,hi,ix⟩
      obtain_dep ⟨s,v,ns,code,succ,eqβ,eqJ⟩ := find nβ nJ
      refine (rows i x).mpr ⟨v,n,s,ns,code,(it_prefix_record_bound_l Z succ a i).mpr ?_,?_⟩
      · rw [eqβ]
        exact hi
      · rwa [eqJ]
  · intro n β J nβ nJ i hi x
    obtain_dep ⟨s,v,ns,code,succ,eqβ,eqJ⟩ := find nβ nJ
    have inside := (it_prefix_record_bound_l Z succ a i).mpr (eqβ.symm ▸ hi)
    simpa only [eqJ] using restricts n s v ns code i inside x

end YesMetaZFC.SetTheory.LargeCardinal
