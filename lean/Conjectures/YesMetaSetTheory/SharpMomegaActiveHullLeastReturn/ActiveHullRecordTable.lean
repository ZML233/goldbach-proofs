import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullLeast

/-! # 主动壳的实际真值记录操作表

同一被动良序先选择最小的有界真值记录，再读取其首字段。新操作表的标签
仍是原公式码及返回槽，实参仍是原内部有限列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Momega_record_value_d / momega_record_value_m (A u a i s w x) in M using k, k.1 :=
  ⟪∃ T q U D Q V q₁ q₂ q₃,
    kpair_sat_l(w, T, q) ∧ x ∈ T ∧ U ∈ T ∧ D ∈ T ∧ Q ∈ T ∧ V ∈ T ∧
    kpair_sat_l(q, x, q₁) ∧ kpair_sat_l(q₁, U, q₂) ∧ kpair_sat_l(q₂, D, q₃) ∧
    kpair_sat_l(q₃, Q, V) ∧ Ra_cut_d(A, U, D) ∧ Ra_swc_d(x, U, D, Q, V, u, a, i, s)⟫

theoremₛ momega_record_value_iff_l {k : M.Models KP} {A u a i s w x} :
    Momega_record_value_d k A u a i s w x ↔
      ∃ v : Fin 5 → M.Domain, Momega_witness_record_d k A u a i s w v ∧ v 0 = x := by
  constructor
  · rintro ⟨T, q, U, D, Q, V, q₁, q₂, q₃, tag, xT, uT, dT, qT, vT, e₀, e₁, e₂, e₃, cut, cert⟩
    let v : Fin 5 → M.Domain := fun j => [x, U, D, Q, V].get j
    have inside : ∀ j, M.mem (v j) T :=
      Fin.cases xT (Fin.cases uT (Fin.cases dT (Fin.cases qT (Fin.cases vT (fun j => j.elim0)))))
    exact ⟨v, ⟨T, q, tag, inside, ⟨q₁, e₀, q₂, e₁, q₃, e₂, V, e₃, rfl⟩, cut, cert⟩, rfl⟩
  · rintro ⟨v, ⟨T, q, tag, inside, tuple, cut, cert⟩, same⟩
    obtain_dep ⟨q₁, e₀, q₂, e₁, q₃, e₂, q₄, e₃, tail⟩ := tuple
    change q₄ = v 4 at tail
    subst q₄
    exact ⟨T, q, v 1, v 2, v 3, v 4, q₁, q₂, q₃, tag, same ▸ inside 0,
      inside 1, inside 2, inside 3, inside 4, same ▸ e₀, e₁, e₂, e₃, cut, same ▸ cert⟩

theoremₛ Momega_record_value_d.unique_l {k : M.Models KP} {A u a i s w x y}
    (hx : Momega_record_value_d k A u a i s w x) (hy : Momega_record_value_d k A u a i s w y) : x = y := by
  obtain ⟨v, hv, vx⟩ := momega_record_value_iff_l.mp hx
  obtain ⟨z, hz, zy⟩ := momega_record_value_iff_l.mp hy
  exact vx.symm.trans ((congrFun (Momega_witness_record_d.fields_unique_l hv hz) 0).trans zy)

variable (k : M.Models KP) in
set_predicate Momega_record_select_d / momega_record_select_m (X A u W T S p x) in M using k, k.1 :=
  ⟪x ∈ X ∧ ∃ t ∈ T, ∃ s ∈ S, ∃ a i,
    kpair_sat_l(p, t, s) ∧ kpair_sat_l(t, a, i) ∧ ∃ w ∈ X,
      Momega_record_value_d(A, u, a, i, s, w, x) ∧
      ∀ v ∈ X, rd_entry0_sat_l(v, w, W) → ¬ ∃ y ∈ X, Momega_record_value_d(A, u, a, i, s, v, y)⟫

variable (Z : M.Models ZF)

private theoremₛ momega_record_select_unique_l {X A u W T S p x y}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (hx : Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x)
    (hy : Momega_record_select_d (ZF.modelsKP Z) X A u W T S p y) : x = y := by
  obtain_dep ⟨xX, t, _, s, _, a, i, tag, label, w, wX, value, least⟩ := hx
  obtain_dep ⟨yX, t', _, s', _, a', i', tag', label', v, vX, value', least'⟩ := hy
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M label label'
  rcases (order.linear.2.2 w wX v vX).imp_left (Z.1.eq_of_same_members w v) with eq | wv | vw
  · subst v
    exact value.unique_l value'
  · exact (least' w wX wv ⟨x, xX, value⟩).elim
  · exact (least v vX vw ⟨y, yX, value'⟩).elim

private theoremₛ momega_record_least_l {X A u W a i s : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (hit : ∃ w, M.mem w X ∧ ∃ x, M.mem x X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x) :
    ∃ w, M.mem w X ∧ ∃ x, M.mem x X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x ∧
      ∀ v, M.mem v X → Rd_entry_d v w W →
        ¬ ∃ y, M.mem y X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s v y := by
  obtainₛ E, marks := ⟪w ∈ X | ∃ x ∈ X, momega_record_value_sat_l(A, u, a, i, s, w, x)⟫
  obtain_dep ⟨w, wE, least⟩ := order.least E (fun v hv => ((marks v).mp hv).1)
    (hit.imp fun v hv => (marks v).mpr hv)
  obtain_dep ⟨wX, x, xX, value⟩ := (marks w).mp wE
  refine ⟨w, wX, x, xX, value, fun v vX vw hv => ?_⟩
  rcases (least v ((marks v).mpr ⟨vX, hv⟩)).imp_left (Z.1.eq_of_same_members w v) with eq | wv
  · exact order.linear.2.1.1 v vX (eq ▸ vw)
  · exact order.linear.2.1.1 v vX (order.linear.2.1.2 v vX w wX v vX vw wv)

/-- 在原标签集和有限实参列空间上收集最小记录的首字段。
定义域恰由存在层内真记录及层内首值的键组成。 -/
theoremₛ momega_record_table_l {X A u W T S : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X) :
    ∃ D G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G D X ∧
      (∀ p x, Rd_entry_d p x G ↔ Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x) ∧
      ∀ p, M.mem p D ↔
        ∃ t, M.mem t T ∧ ∃ s, M.mem s S ∧ ∃ a i,
          KPair_d M p t s ∧ KPair_d M t a i ∧ ∃ w, M.mem w X ∧
            ∃ v : Fin 5 → M.Domain, Momega_witness_record_d (ZF.modelsKP Z) A u a i s w v ∧ M.mem (v 0) X := by
  obtainₛ P, keys := ⟪T × S⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, dom := ⟪p ∈ P | ∃ x, momega_record_select_sat_l(X, A, u, W, T, S, p, x)⟫
  obtainₛ G, graph, read :=
    ⟪p ∈ D ↦ x ∈ X | momega_record_select_sat_l(X, A, u, W, T, S, p, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound => exact fun _ _ _ yes => yes.1
  case unique => exact fun _ _ _ _ yes yes' => momega_record_select_unique_l Z order yes yes'
  have selected {p x} (yes : Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x) : M.mem p D := by
    have pP : M.mem p P := by
      obtain_dep ⟨_, t, tT, s, sS, _, _, tag, _, _, _, _, _⟩ := yes
      exact (keys p).mpr ⟨t, tT, s, sS, tag⟩
    exact (dom p).mpr ⟨pP, x, yes⟩
  refine ⟨D, G, graph, fun p x => (read p x).trans ⟨And.right, fun yes => ⟨selected yes, yes⟩⟩, ?_⟩
  intro p
  constructor
  · intro pD
    obtain_dep ⟨_, x, yes⟩ := (dom p).mp pD
    obtain_dep ⟨xX, t, tT, s, sS, a, i, tag, label, w, wX, value, _⟩ := yes
    obtain ⟨v, record, head⟩ := momega_record_value_iff_l.mp value
    exact ⟨t, tT, s, sS, a, i, tag, label, w, wX, v, record, head.symm ▸ xX⟩
  · rintro ⟨t, tT, s, sS, a, i, tag, label, w, wX, v, record, headX⟩
    have value : Momega_record_value_d (ZF.modelsKP Z) A u a i s w (v 0) :=
      momega_record_value_iff_l.mpr ⟨v, record, rfl⟩
    obtain_dep ⟨w', w'X, x, xX, value', least⟩ :=
      momega_record_least_l Z order ⟨w, wX, v 0, headX, value⟩
    have yes : Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x :=
      ⟨xX, t, tT, s, sS, a, i, tag, label, w', w'X, value', least⟩
    exact selected yes

end YesMetaZFC.SetTheory.InnerModel
