import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpointCoordinates
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration

/-! # 规范枚举给出层内有界投影

由同一张配对枚举构造两张投影图和对角编号图。最大坐标优先的顺序
保证对角编号控制该坐标以下的所有配对。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Je_coordinate_code_d / je_coordinate_code_m (Q G x y t) in M using ext :=
  ⟪∃ w ∈ Q, kpair0_sat_l(w,x,y) ∧ rd_entry0_sat_l(t,w,G)⟫

private theoremₛ je_coordinate_code_delta_l {n} (Q G x y t : Term n) :
    (je_coordinate_code_m Q G x y t).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

private theoremₛ je_code_le_diagonal_l (Z : M.Models ZF) {κ i x y t b : M.Domain}
    (oκ : M.IsOrdinal κ) (xk : M.mem x κ) (yk : M.mem y κ)
    (xi : M.mem x i ∨ x = i) (yi : M.mem y i ∨ y = i)
    (code : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) x y t)
    (diag : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i i b) : M.mem t b ∨ t = b := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨m, hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 oκ xk yk
  have mi : M.mem m i ∨ m = i := by
    rcases hm with ⟨eq, _⟩ | ⟨eq, _⟩
    · simpa only [eq] using xi
    · simpa only [eq] using yi
  obtain_dep ⟨p, hp⟩ := I.total x y
  obtain_dep ⟨q, hq⟩ := I.total i i
  have rank (lex : M.mem x i ∨ x = i ∧ M.mem y i) : M.mem t b :=
    (oc_pair_order_l Z hp hq code diag).mpr
      ⟨x, y, i, i, m, i, hp, hq, hm, .inl ⟨rfl, .inl rfl⟩,
        mi.elim Or.inl (fun eq => .inr ⟨eq, lex⟩)⟩
  rcases xi with xi | ex
  · exact .inl (rank (.inl xi))
  · rcases yi with yi | ey
    · exact .inl (rank (.inr ⟨ex, yi⟩))
    · subst x y
      exact .inr (oc_pair_unique_l I Z code diag)

/-- 三张实际函数图都由同一源层选择原理取得，并满足共同投影的有界断言。 -/
theoremₛ Dj_frame_d.coordinate_bound_l (Z : M.Models ZF)
    {κ X lam Y j Q G : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (oκ : M.IsOrdinal κ) (qx : M.mem Q X) (gx : M.mem G X)
    (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (rows : Oc_en_d (ZF.modelsKP Z) κ G)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G κ Q) :
    ∃ p q h, M.mem p X ∧ M.mem q X ∧ M.mem h X ∧ Fn0_d κ κ p ∧ Fn0_d κ κ q ∧
      Fn0_d κ κ h ∧ Je_coordinate_bound_d κ p q h := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have kx := s.inject.1.input_mem_of_pairMember s.move
  have sound {x y t} (edge : Je_coordinate_code_d Q G x y t) : Oc_pair_d I x y t := by
    obtain_dep ⟨w, _, tag, tw⟩ := edge
    obtain_dep ⟨_, a, b, tag', code⟩ := (rows.entry_l k t w).mp tw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact code
  have all {x y} (xk : M.mem x κ) (yk : M.mem y κ) :
      ∃ t, M.mem t κ ∧ Je_coordinate_code_d Q G x y t := by
    obtain_dep ⟨w, tag⟩ := I.total x y
    have wQ := (sq w).mpr ⟨x, xk, y, yk, tag⟩
    obtain_dep ⟨t, tk, tw⟩ := bij.2 w wQ
    exact ⟨t, tk, w, wQ, tag, tw⟩
  have inv {t} (tk : M.mem t κ) :
      ∃ x, M.mem x κ ∧ ∃ y, M.mem y κ ∧ Je_coordinate_code_d Q G x y t := by
    obtain_dep ⟨w, wQ, tw⟩ := bij.1.1.2.2 t tk
    obtain_dep ⟨x, xk, y, yk, tag⟩ := (sq w).mp wQ
    exact ⟨x, xk, y, yk, w, wQ, tag, tw⟩
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases Q (fun _ => G)), fun _ => κ⟩
  have params : ∀ i, M.mem (ρ.bound i) X := Fin.cases kx (Fin.cases qx (fun _ => gx))
  let pφ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (je_coordinate_code_m (.bound 4) (.bound 5) (.bound 2) .newest (.bound 1))
    delta0 := deltaₛ .existsMem _ (je_coordinate_code_delta_l ..) }
  have readP x t : pφ.denote ρ x t ↔ ∃ y, M.mem y κ ∧ Je_coordinate_code_d Q G x y t := by
    simp only [pφ, schema_read, Formula.satisfies_existsMem_iff, je_coordinate_code_sat_l Z.1] <;> rfl
  obtain_dep ⟨p, px, fp, selP⟩ := s.select pφ ρ params (by
    intro t tk
    obtain_dep ⟨x, xk, y, yk, edge⟩ := inv tk
    exact ⟨x, xk, (readP x t).mpr ⟨y,yk,edge⟩⟩)
  let qφ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (je_coordinate_code_m (.bound 4) (.bound 5) .newest (.bound 2) (.bound 1))
    delta0 := deltaₛ .existsMem _ (je_coordinate_code_delta_l ..) }
  have readQ y t : qφ.denote ρ y t ↔ ∃ x, M.mem x κ ∧ Je_coordinate_code_d Q G x y t := by
    simp only [qφ, schema_read, Formula.satisfies_existsMem_iff, je_coordinate_code_sat_l Z.1] <;> rfl
  obtain_dep ⟨q, qx', fq, selQ⟩ := s.select qφ ρ params (by
    intro t tk
    obtain_dep ⟨x, xk, y, yk, edge⟩ := inv tk
    exact ⟨y, yk, (readQ y t).mpr ⟨x,xk,edge⟩⟩)
  let hφ : Delta0BinarySchema 3 := {
    code := closedₛ je_coordinate_code_m (.bound 3) (.bound 4) .newest .newest (.bound 1)
    delta0 := deltaₛ je_coordinate_code_delta_l .. }
  have readH b i : hφ.denote ρ b i ↔ Je_coordinate_code_d Q G i i b := by
    simp only [hφ, schema_read, je_coordinate_code_sat_l Z.1] <;> rfl
  obtain_dep ⟨h, hx, fh, selH⟩ := s.select hφ ρ params (by
    intro i ik
    obtain_dep ⟨b,bk,edge⟩ := all ik ik
    exact ⟨b, bk, (readH b i).mpr edge⟩)
  refine ⟨p, q, h, px, qx', hx, fp, fq, fh, fun i ik => ?_⟩
  obtain_dep ⟨b,bk,ib⟩ := fh.2.1 i ik
  have diag := sound ((readH b i).mp (selH i b ib))
  refine ⟨b,bk,ib,fun x xk y yk xi yi => ?_⟩
  obtain_dep ⟨t,tk,edge⟩ := all xk yk
  have code := sound edge
  obtain_dep ⟨a,_,ta⟩ := fp.2.1 t tk
  obtain_dep ⟨c,_,tc⟩ := fq.2.1 t tk
  obtain_dep ⟨v,_,av⟩ := (readP a t).mp (selP t a ta)
  obtain_dep ⟨w,_,wc⟩ := (readQ c t).mp (selQ t c tc)
  have ax := (oc_pair_injective_l I Z (sound av) code).1
  have cy := (oc_pair_injective_l I Z (sound wc) code).2
  exact ⟨t,tk,je_code_le_diagonal_l Z oκ xk yk xi yi code diag,ax ▸ ta,cy ▸ tc⟩

/-- 若原层没有把 κ 单射进更小序数的方块的图，规范枚举覆盖 κ 的方块。 -/
theoremₛ je_jensen_cutpoint_directed_l (Z : M.Models ZF)
    {ω A a κ X lam Y j α : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (lev : Ja_value_d A a X) (lim : M.IsLimitOrdinal κ)
    (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (olam : M.IsOrdinal lam) (cut : Je_cutpoint_d X κ lam j α)
    (small : ∀ t U E, M.mem t κ → M.mem E X →
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) U t t →
      ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) E κ U) :
    Dj_directed_d κ α j := by
  have kx := s.inject.1.input_mem_of_pairMember s.move
  obtain_dep ⟨G, en⟩ := ja_en_square_cases_l Z hw oa lev lim kx
  rcases en.square with ⟨Q, qx, sq, bij⟩ | ⟨t, U, tk, _, sq, inj⟩
  · obtain_dep ⟨p, q, h, px, qx', hx, fp, fq, fh, bounds⟩ :=
      s.coordinate_bound_l Z lim.1 qx en.inside sq en.rows bij
    exact je_cutpoint_directed_l Z s olam cut px qx' hx fp fq fh bounds
  · exact (small t U G tk en.inside sq inj).elim

end YesMetaZFC.SetTheory.InnerModel
