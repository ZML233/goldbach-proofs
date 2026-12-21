import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullRecordTable

/-! # 最早真记录码的有界核验矩阵 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def momega_record_call_tuple_m {d} (q x U D Q V : Term d) : Formula 1 d :=
  rt_tuple0_m (fun j => [x, U, D, Q, V].get j) q

private theoremₛ momega_record_call_tuple_delta_l {d} (q x U D Q V : Term d) :
    (momega_record_call_tuple_m q x U D Q V).IsDelta0 := rt_tuple0_delta_l ..

@[simp] private theoremₛ momega_record_call_tuple_m_freeClosed {d} (q x U D Q V : Term d)
    (hq : q.freeSupport = []) (hx : x.freeSupport = []) (hU : U.freeSupport = [])
    (hD : D.freeSupport = []) (hQ : Q.freeSupport = []) (hV : V.freeSupport = []) :
    (momega_record_call_tuple_m q x U D Q V).FreeClosed :=
  rt_tuple0_closed_l _ _
    (Fin.cases hx (Fin.cases hU (Fin.cases hD (Fin.cases hQ (Fin.cases hV (fun i => i.elim0)))))) hq

private theoremₛ momega_record_call_tuple_sat_l (hE : Extensional M) {d} (ρ : Env M d) (q x U D Q V : Term d) :
    Formula.satisfies ρ (momega_record_call_tuple_m q x U D Q V) ↔
      Rt_tuple_d (fun j => [x.eval ρ, U.eval ρ, D.eval ρ, Q.eval ρ, V.eval ρ].get j) (q.eval ρ) := by
  refine (rt_tuple0_sat_l hE ρ (fun j => [x, U, D, Q, V].get j) q).trans ?_
  have fields : (fun j : Fin 5 => ([x, U, D, Q, V].get j).eval ρ) =
      fun j => [x.eval ρ, U.eval ρ, D.eval ρ, Q.eval ρ, V.eval ρ].get j := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))) j
  exact Iff.of_eq (congrArg (fun v => Rt_tuple_d v (q.eval ρ)) fields)

variable (k : M.Models KP) in
private set_predicate Momega_record_call_value_d / momega_record_call_value_m (A u a i s w x) in M using k, k.1 :=
  ⟪∃ b ∈ w, ∃ T ∈ b, ∃ q ∈ b, kpair0_sat_l(w, T, q) ∧ x ∈ T ∧
    ∃ U ∈ T, ∃ D ∈ T, ∃ Q ∈ T, ∃ V ∈ T,
      momega_record_call_tuple_sat_l(q, x, U, D, Q, V) ∧ Ra_cut_d(A, U, D) ∧ Ra_swc_d(x, U, D, Q, V, u, a, i, s)⟫

private theoremₛ momega_record_call_value_delta_l {d} (A u a i s w x : Term d) :
    (momega_record_call_value_m A u a i s w x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (.mem ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (momega_record_call_tuple_delta_l ..) (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..)))))))))))

private theoremₛ momega_record_call_value_iff_l {k : M.Models KP} {A u a i s w x} :
    Momega_record_call_value_d k A u a i s w x ↔ Momega_record_value_d k A u a i s w x := by
  refine Iff.trans ?_ momega_record_value_iff_l.symm
  constructor
  · rintro ⟨b, _, T, _, q, _, tag, xT, U, uT, D, dT, Q, qT, V, vT, tuple, cut, cert⟩
    let v : Fin 5 → M.Domain := fun j => [x, U, D, Q, V].get j
    have fields : ∀ j, M.mem (v j) T :=
      Fin.cases xT (Fin.cases uT (Fin.cases dT (Fin.cases qT (Fin.cases vT (fun j => j.elim0)))))
    exact ⟨v, ⟨T, q, tag, fields, tuple, cut, cert⟩, rfl⟩
  · rintro ⟨v, record, same⟩
    subst x
    obtain_dep ⟨T, q, tag, fields, tuple, cut, cert⟩ := record
    have pair := tag
    obtain_dep ⟨_, b, _, inner, outer⟩ := pair
    have tuple' : Rt_tuple_d (fun j => [v 0, v 1, v 2, v 3, v 4].get j) q := by
      have eq : (fun j : Fin 5 => [v 0, v 1, v 2, v 3, v 4].get j) = v := by
        funext j
        exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))) j
      exact eq.symm ▸ tuple
    exact ⟨b, (outer b).mpr (.inr rfl), T, (inner T).mpr (.inl rfl), q, (inner q).mpr (.inr rfl),
      tag, fields 0, v 1, fields 1, v 2, fields 2, v 3, fields 3, v 4, fields 4, tuple', cut, cert⟩

variable (k : M.Models KP) in
private set_predicate Momega_record_call_has_d / momega_record_call_has_m (A u a i s w) in M using k, k.1 :=
  ⟪∃ b ∈ w, ∃ T ∈ b, ∃ x ∈ T, Momega_record_call_value_d(A, u, a, i, s, w, x)⟫

private theoremₛ momega_record_call_has_delta_l {d} (A u a i s w : Term d) :
    (momega_record_call_has_m A u a i s w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (momega_record_call_value_delta_l ..)))

private theoremₛ momega_record_call_has_iff_l {k : M.Models KP} {A u a i s w} :
    Momega_record_call_has_d k A u a i s w ↔ ∃ x, Momega_record_value_d k A u a i s w x := by
  constructor
  · rintro ⟨_, _, _, _, x, _, value⟩
    exact ⟨x, momega_record_call_value_iff_l.mp value⟩
  · rintro ⟨x, value⟩
    have hx := momega_record_call_value_iff_l.mpr value
    obtain_dep ⟨b, bw, T, tb, _, _, _, xT, _⟩ := hx
    exact ⟨b, bw, T, tb, x, xT, momega_record_call_value_iff_l.mpr value⟩

@[local simp] private theorem momega_record_call_trace_closed_l {d} (u T L Q D : Term d)
    (hu : u.freeSupport = []) (hT : T.freeSupport = []) (hL : L.freeSupport = [])
    (hQ : Q.freeSupport = []) (hD : D.freeSupport = []) :
    (ra_momega_trace_m u T L Q D).FreeClosed :=
  ra_momega_trace_m_freeClosed u T L Q D hu hT hL hQ hD

variable (k : M.Models KP) in
/-- 先读规范良序的实际初段，再核验该初段中最早通过真记录测试的码。 -/
set_predicate Momega_record_call_check_d / momega_record_call_check_m (A u a i s x w L S b p T D L₀ Q) in M
    using k, k.1 :=
  ⟪Ra_cut_d(A, L₀, Q) ∧ ra_momega_trace_sat_l(u, T, L₀, Q, D) ∧ Ra_osc_d(D, b, p, T, L, S) ∧
    w ∈ L ∧ Momega_record_call_value_d(A, u, a, i, s, w, x) ∧
    ∀ v ∈ L, rd_entry0_sat_l(v, w, S) → ¬ Momega_record_call_has_d(A, u, a, i, s, v)⟫

theoremₛ momega_record_call_check_delta_l {d} (A u a i s x w L S b p T D L₀ Q : Term d) :
    (momega_record_call_check_m A u a i s x w L S b p T D L₀ Q).IsDelta0 :=
  .conj (ra_cut_delta_l ..) <| .conj (ra_momega_trace_delta_l ..) <| .conj (ra_osc_delta_l ..) <|
    .conj (.mem ..) <| .conj (momega_record_call_value_delta_l ..) <|
    .forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (momega_record_call_has_delta_l ..)))

theoremₛ momega_record_call_check_iff_l {k : M.Models KP} {A u a i s x w L S b p T D L₀ Q} :
    Momega_record_call_check_d k A u a i s x w L S b p T D L₀ Q ↔
      Ra_momega_order_d A u b p T D L₀ Q L S ∧ M.mem w L ∧ Momega_record_value_d k A u a i s w x ∧
      ∀ v, M.mem v L → Rd_entry_d v w S → ¬ ∃ y, Momega_record_value_d k A u a i s v y := by
  constructor
  · rintro ⟨cut, trace, hist, wL, value, first⟩
    exact ⟨⟨cut, trace, hist⟩, wL, momega_record_call_value_iff_l.mp value,
      fun v vL vw hit => first v vL vw (momega_record_call_has_iff_l.mpr hit)⟩
  · rintro ⟨⟨cut, trace, hist⟩, wL, value, first⟩
    exact ⟨cut, trace, hist, wL, momega_record_call_value_iff_l.mpr value,
      fun v vL vw hit => first v vL vw (momega_record_call_has_iff_l.mp hit)⟩

private theoremₛ momega_record_call_cut_congr_l {A A' V U D : M.Domain} (tr : M.TransitiveSet V)
    (same : ∀ y, M.mem y V → (M.mem y A ↔ M.mem y A')) (uV : M.mem U V) :
    Ra_cut_d A U D ↔ Ra_cut_d A' U D :=
  ra_cut_iff_l.trans (Iff.trans (forall_congr' fun y => iff_congr Iff.rfl
    (and_congr_right fun yu => same y (tr U uV y yu))) ra_cut_iff_l.symm)

private theoremₛ momega_record_call_value_congr_l {k : M.Models KP} {A A' u a i s w x V}
    (tr : M.TransitiveSet V) (same : ∀ y, M.mem y V → (M.mem y A ↔ M.mem y A')) (wV : M.mem w V) :
    Momega_record_value_d k A u a i s w x ↔ Momega_record_value_d k A' u a i s w x := by
  have move {P Q : M.Domain} (agree : ∀ y, M.mem y V → (M.mem y P ↔ M.mem y Q))
      (h : Momega_record_value_d k P u a i s w x) : Momega_record_value_d k Q u a i s w x := by
    obtain ⟨v, ⟨T, tagCode, tag, fields, tuple, cut, cert⟩, head⟩ := momega_record_value_iff_l.mp h
    have tV := (tag.mem_l M tr wV).1
    have uV := tr T tV (v 1) (fields 1)
    exact momega_record_value_iff_l.mpr ⟨v, ⟨T, tagCode, tag, fields, tuple,
      (momega_record_call_cut_congr_l tr agree uV).mp cut, cert⟩, head⟩
  exact ⟨move same, move fun y hy => (same y hy).symm⟩

/-- 真记录测试随实际读取范围内的主动迹传递。 -/
theoremₛ momega_record_call_check_trace_l {k : M.Models KP} {A A' u a i s x w L S b p T D L₀ Q V}
    (tr : M.TransitiveSet V) (same : ∀ y, M.mem y V → (M.mem y A ↔ M.mem y A'))
    (wV : M.mem w V) (lV : M.mem L V) (l₀V : M.mem L₀ V) :
    Momega_record_call_check_d k A u a i s x w L S b p T D L₀ Q ↔
      Momega_record_call_check_d k A' u a i s x w L S b p T D L₀ Q := by
  refine (momega_record_call_check_iff_l (k := k) (A := A)).trans
    (Iff.trans ?_ (momega_record_call_check_iff_l (k := k) (A := A')).symm)
  unfold Ra_momega_order_d
  refine and_congr (and_congr (momega_record_call_cut_congr_l tr same l₀V) Iff.rfl)
    (and_congr Iff.rfl (and_congr (momega_record_call_value_congr_l (k := k) tr same wV) ?_))
  refine forall_congr' fun v => imp_congr_right fun vL => imp_congr Iff.rfl (not_congr ?_)
  exact exists_congr fun y => momega_record_call_value_congr_l (k := k) (x := y) tr same (tr L lV v vL)

end YesMetaZFC.SetTheory.InnerModel
