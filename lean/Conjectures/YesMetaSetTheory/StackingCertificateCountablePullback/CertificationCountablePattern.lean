import Conjectures.YesMetaSetTheory.StackingCertificateCountablePullback.CertificationCountableSource
import YesMetaZFC.SetTheory.HereditaryAlgebra

/-! # 坍塌认证的可数查询矩阵

将支撑的次序及每个扩张子查询的真值记录在自然数对上。源中反射所得的
一个实际函数同时满足两张矩阵。查询矩阵的每个位置保留正、负两种结果。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_countable_pattern_d / stacking_countable_pattern_m
    (D T κ W f O Q v) in M :=
  ⟪Fn0_d(D, κ, v) ∧
    (∀ i ∈ D, ∀ j ∈ D, ∀ x ∈ κ, ∀ y ∈ κ,
      rd_entry0_sat_l(i, x, v) → rd_entry0_sat_l(j, y, v) →
        (rd_entry0_sat_l(i, j, O) ↔ x ∈ y)) ∧
    (∀ i ∈ D, ∀ j ∈ T, ∀ x ∈ κ, ∀ y ∈ W,
      rd_entry0_sat_l(i, x, v) → rd_entry0_sat_l(j, y, f) →
        (rd_entry0_sat_l(i, j, Q) ↔ x ∈ y))⟫

private theoremₛ stacking_countable_pattern_delta_l {n} (D T κ W f O Q v : Term n) :
    (stacking_countable_pattern_m D T κ W f O Q v).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj ?_ ?_)
  all_goals
    exact .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (rd_entry0_delta_l ..) (.mem ..)))))))

variable (Z : M.Models ZF)

/-- 由内部可数性取得实际编号，定义域为 ω 的一个子集。 -/
theoremₛ stacking_countable_numbering_l {ω U : M.Domain} (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) U ω) :
    ∃ D g inv, M.MemberSubset D ω ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g D U ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) inv U D ∧ ∀ i a, Rd_entry_d i a g ↔ Rd_entry_d a i inv := by
  obtain ⟨inv, inj⟩ := size
  obtainₛ D, range := ⟪ranₛ(inv)⟫
  have sub : M.MemberSubset D ω := fun i hi =>
    ((range i).mp hi).elim fun _ edge => inj.1.output_mem_of_pairMember edge
  have inverse : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) inv U D := ⟨⟨⟨inj.1.1,inj.1.2.1,fun x hx => by
    obtain_dep ⟨i, _, xi⟩ := inj.1.2.2 x hx
    exact ⟨i, (range i).mpr ⟨x, xi⟩, xi⟩⟩,inj.2⟩,
    fun i hi => ((range i).mp hi).imp fun a edge => ⟨inj.1.input_mem_of_pairMember edge, edge⟩⟩
  obtain_dep ⟨g, bij, edges⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) inverse
  exact ⟨D, g, inv, sub, bij, inverse, edges⟩

private theoremₛ stacking_omega_order_matrix_l {ω D U g : M.Domain}
    (dω : M.MemberSubset D ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g D U) :
    ∃ O, M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) O ω ∧
      ∀ i j a b, Rd_entry_d i a g → Rd_entry_d j b g → (Rd_entry_d i j O ↔ M.mem a b) := by
  obtainₛ P, prod := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ O, rows := ⟪p ∈ P | ∃ i ∈ D, ∃ j ∈ D, ∃ a ∈ U, ∃ b ∈ U,
    kpair0_sat_l(p, i, j) ∧ rd_entry0_sat_l(i, a, g) ∧ rd_entry0_sat_l(j, b, g) ∧ a ∈ b⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub : M.MemberSubset O P := fun p hp => ((rows p).mp hp).1
  refine ⟨O, ⟨fun p hp => ?_, fun i j edge => ?_⟩, fun i j a b ia jb => ⟨?_, ?_⟩⟩
  · obtain_dep ⟨i, _, j, _, pair⟩ := (prod p).mp (sub p hp)
    exact ⟨i, j, pair⟩
  · obtain_dep ⟨p, pair, hp⟩ := edge
    obtain_dep ⟨k, hk, n, hn, code⟩ := (prod p).mp (sub p hp)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair code
    exact ⟨hk, hn⟩
  · rintro ⟨p, pair, hp⟩
    obtain_dep ⟨_, k, _, n, _, x, _, y, _, code, kx, ny, xy⟩ := (rows p).mp hp
    obtain ⟨ki, nj⟩ := kpair_injective_l M code pair
    subst k n
    exact (fn.1.2 i x a kx ia) ▸ (fn.1.2 j y b ny jb) ▸ xy
  · intro ab
    have hi := fn.input_mem_of_pairMember ia
    have hj := fn.input_mem_of_pairMember jb
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i j
    exact ⟨p, pair, (rows p).mpr ⟨(prod p).mpr ⟨i,dω i hi,j,dω j hj,pair⟩,
      i,hi,j,hj,a,fn.output_mem_of_pairMember ia,b,fn.output_mem_of_pairMember jb,pair,ia,jb,ab⟩⟩

private theoremₛ stacking_omega_query_matrix_l {ω D T U W g f F : M.Domain}
    (dω : M.MemberSubset D ω) (tω : M.MemberSubset T ω)
    (fg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g D U) (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f T W) :
    ∃ Q, M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) Q ω ∧
      ∀ i j a x, Rd_entry_d i a g → Rd_entry_d j x f →
        (Rd_entry_d i j Q ↔ ∃ z, Rd_entry_d x z F ∧ M.mem a z) := by
  obtainₛ P, prod := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Q, rows := ⟪p ∈ P | ∃ i ∈ D, ∃ j ∈ T, ∃ a ∈ U, ∃ x ∈ W, ∃ z,
    kpair0_sat_l(p, i, j) ∧ rd_entry0_sat_l(i, a, g) ∧ rd_entry0_sat_l(j, x, f) ∧
      rd_entry0_sat_l(x, z, F) ∧ a ∈ z⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub : M.MemberSubset Q P := fun p hp => ((rows p).mp hp).1
  refine ⟨Q, ⟨fun p hp => ?_, fun i j edge => ?_⟩, fun i j a x ia jx => ⟨?_, ?_⟩⟩
  · obtain_dep ⟨i, _, j, _, pair⟩ := (prod p).mp (sub p hp)
    exact ⟨i, j, pair⟩
  · obtain_dep ⟨p, pair, hp⟩ := edge
    obtain_dep ⟨k, hk, n, hn, code⟩ := (prod p).mp (sub p hp)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair code
    exact ⟨hk, hn⟩
  · rintro ⟨p, pair, hp⟩
    obtain_dep ⟨_, k, _, n, _, b, _, y, _, z, code, kb, ny, yz, bz⟩ := (rows p).mp hp
    obtain ⟨ki, nj⟩ := kpair_injective_l M code pair
    subst k n
    exact ⟨z, (ff.1.2 j y x ny jx) ▸ yz, (fg.1.2 i b a kb ia) ▸ bz⟩
  · rintro ⟨z, xz, az⟩
    have hi := fg.input_mem_of_pairMember ia
    have hj := ff.input_mem_of_pairMember jx
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i j
    exact ⟨p, pair, (rows p).mpr ⟨(prod p).mpr ⟨i,dω i hi,j,tω j hj,pair⟩,
      i,hi,j,hj,a,fg.output_mem_of_pairMember ia,x,ff.output_mem_of_pairMember jx,z,pair,ia,jx,xz,az⟩⟩

variable (C : M.Models ZFC)

/-- Stacking Lemma 2.6 的可数完备部分。由坍塌认证实际构造支撑上的一张
    保序图。对每个被测集合，这张图读回派生算子的精确成员真值。 -/
theoremₛ stacking_collapse_cert_countable_pullback_l
    {ω κ γ cutoff Stack E F U W : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (cert : Stacking_collapse_cert_d (ZFC.models_zf_l C) ω κ γ cutoff Stack E F)
    (uSmall : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω) (wSmall : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω)
    (support : M.MemberSubset U cutoff)
    (queries : ∀ x, M.mem x W → M.mem x Stack ∧ M.MemberSubset x κ) :
    ∃ τ, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ U κ ∧
      (∀ a b x y, Rd_entry_d a x τ → Rd_entry_d b y τ → (M.mem x y ↔ M.mem a b)) ∧
      ∀ a x X Y, Rd_entry_d a x τ → M.mem X W → Rd_entry_d X Y F → (M.mem x X ↔ M.mem a Y) := by
  obtain_dep ⟨length,regular,_,_,χ,A,H,c,d,R,S,j,next,layer,trA,_,edge,src,dst,map,closed,dom,traces⟩ := cert
  have trH := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) layer
  have wA := trA κ (map.1.1.input_mem_of_pairMember edge) ω wκ
  have wFix := map.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw trA trH src dst wA
  have natural := map.natural_l (ZFC.models_zf_l C) hw trA trH src dst wA
  have wγ := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst wFix edge).mp wκ
  have ordγ := regular.isCardinal.1
  have γχ := (next.2 γ ordγ).mpr (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h))
  have γinf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ := ⟨regular.isCardinal,
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ordγ.transitive ω wγ)⟩
  have χreg := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw γinf next
  have χlim := χreg.isLimitOrdinal
  have wχ := next.1.transitive γ γχ ω wγ
  have uγ : M.MemberSubset U γ := by
    intro a ha
    rcases length with rfl | h
    · exact support a ha
    · exact ordγ.transitive cutoff h a (support a ha)
  have wIncluded : M.MemberSubset W A := fun X hX => dom X (queries X hX).1 (queries X hX).2
  obtain_dep ⟨D,g,inv,dω,bg,bi,reverse⟩ := stacking_countable_numbering_l (ZFC.models_zf_l C) uSmall
  obtain_dep ⟨T,f,_,tω,bf,_,_⟩ := stacking_countable_numbering_l (ZFC.models_zf_l C) wSmall
  let gf := bg.1.1
  let ff := bf.1.1
  obtain_dep ⟨O,relO,readO⟩ := stacking_omega_order_matrix_l (ZFC.models_zf_l C) dω gf
  obtain_dep ⟨Q,relQ,readQ⟩ := stacking_omega_query_matrix_l (ZFC.models_zf_l C) dω tω gf ff (F := F)
  have subsetSource {B : M.Domain} (sub : M.MemberSubset B A) (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) B ω) :=
    stacking_countable_subset_source_l (ZFC.models_zf_l C) hw wA trA χlim layer src dst map closed sub size
  have numericSource {B : M.Domain} (sub : M.MemberSubset B ω) : M.mem B A := subsetSource
    (fun i hi => trA ω wA i (sub i hi)) (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) sub)
  have fixedSubset {B : M.Domain} (sub : M.MemberSubset B ω) :=
    map.fixed_subset_l (ZFC.models_zf_l C) hw trA trH src dst wFix natural (numericSource sub) sub
  have dFix := fixedSubset dω
  have tFix := fixedSubset tω
  have fixedRelation {B : M.Domain} (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) B ω) :=
    map.fixed_relation_l (ZFC.models_zf_l C) hw trA trH src dst wFix natural
      (stacking_omega_relation_source_l (ZFC.models_zf_l C) hw wA trA χlim layer src dst map closed rel) rel
  have oFix := fixedRelation relO
  have qFix := fixedRelation relQ
  have fSource := stacking_numbered_graph_source_l (ZFC.models_zf_l C) hw wA trA χlim layer src dst map closed tω
    wIncluded (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) ff)
  obtain_dep ⟨W',_,ww⟩ := map.1.1.2.2 W (subsetSource wIncluded wSmall)
  obtain_dep ⟨f',_,ff'⟩ := map.1.1.2.2 f fSource
  have f'Fn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) ((map.function_l (ZFC.models_zf_l C) hw trA trH src dst tFix ww ff').mp
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) ff))
  have gγ := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) gf).mono_target_l uγ
  have gH := ZFC.h_relation_l C hw χreg wχ layer (map.1.1.output_mem_of_pairMember dFix)
    (map.1.1.output_mem_of_pairMember edge) (R := g) (fun p hp => by
      obtain_dep ⟨i, hi, a, ha, pair⟩ := gγ.1 p hp
      exact ⟨i, hi, a, ha, pair⟩)
  have uniqueF {X Y V : M.Domain} (xy : Rd_entry_d X Y F) (xv : Rd_entry_d X V F) : Y = V := by
    obtain_dep ⟨_,_,S₀,xs,ys⟩ := (traces X Y).mp xy
    obtain_dep ⟨_,_,S₁,xt,vt⟩ := (traces X V).mp xv
    have eq := map.1.1.1.2 X S₀ S₁ xs xt
    subst S₁
    exact (ZFC.models_zf_l C).1.eq_of_same_members Y V fun a => (ys a).trans (vt a).symm
  have targetQueries i n a X' (hn : M.mem n T) (ia : Rd_entry_d i a g) (nx' : Rd_entry_d n X' f') :
      Rd_entry_d i n Q ↔ M.mem a X' := by
    obtain_dep ⟨X,xW,nx⟩ := ff.2.2 n hn
    obtain_dep ⟨Y,_,xy⟩ := map.1.1.2.2 X (wIncluded X xW)
    have ny := (map.entry_l (ZFC.models_zf_l C) hw trA trH src dst (natural n (tω n hn)) xy ff').mp nx
    have eq := f'Fn.1.2 n Y X' ny nx'
    subst X'
    obtain_dep ⟨V,hv⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l C)) Y cutoff
    have xv := (traces X V).mpr ⟨(queries X xW).1,(queries X xW).2,Y,xy,hv⟩
    have aCut := support a (gf.output_mem_of_pairMember ia)
    exact (readQ i n a X ia nx).trans ⟨fun ⟨T,xt,aT⟩ => ((hv a).mp (uniqueF xt xv ▸ aT)).1,
      fun ay => ⟨V,xv,(hv a).mpr ⟨ay,aCut⟩⟩⟩
  let φ : Formula 1 8 := stacking_countable_pattern_m
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
  let env (k V h : M.Domain) : Env M 7 := ⟨fun i => [D,T,k,V,h,O,Q].get i,fun _ => D⟩
  have sat k V h v : Formula.satisfies ((env k V h).push v) φ ↔
      Stacking_countable_pattern_d D T k V h O Q v :=
    stacking_countable_pattern_sat_l (ZFC.models_zf_l C).1 _ (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
  have reflected := map.exists_delta_l (ZFC.models_zf_l C) hw trA trH src dst φ (by simp -implicitDefEqProofs [φ])
    (stacking_countable_pattern_delta_l ..) (env κ W f) (env γ W' f')
    (Fin.cases dFix (Fin.cases tFix (Fin.cases edge (Fin.cases ww (Fin.cases ff'
      (Fin.cases oFix (Fin.cases qFix (fun i => i.elim0))))))))
  have target : Stacking_countable_pattern_d D T γ W' f' O Q g := ⟨gγ,
    fun i _ n _ a _ b _ ia nb => readO i n a b ia nb,
    fun i _ n hn a _ X _ ia nx => targetQueries i n a X hn ia nx⟩
  obtain_dep ⟨v,_,holds⟩ := reflected.mpr ⟨g,gH,(sat γ W' f' g).mpr target⟩
  obtain_dep ⟨vf,vOrder,vQuery⟩ := (sat κ W f v).mp holds
  let inf := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) bi.1.1
  obtain_dep ⟨τ,comp⟩ := cp0_exists_l (ZF.modelsKP (ZFC.models_zf_l C)) inf vf
  have indexed a x (ax : Rd_entry_d a x τ) : ∃ i, Rd_entry_d i a g ∧ Rd_entry_d i x v := by
    obtain_dep ⟨i,ai,ix⟩ := (comp.entry_l inf vf).mp ax
    exact ⟨i,(reverse i a).mpr ai,ix⟩
  refine ⟨τ,fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) comp.1,?_,?_⟩
  · intro a b x y ax byValue
    obtain_dep ⟨i,ia,ix⟩ := indexed a x ax
    obtain_dep ⟨n,nb,ny⟩ := indexed b y byValue
    have order := vOrder i (vf.bound_l ix).1 n (vf.bound_l ny).1 x (vf.bound_l ix).2 y (vf.bound_l ny).2 ix ny
    exact order.symm.trans (readO i n a b ia nb)
  · intro a x X Y ax xW xy
    obtain_dep ⟨i,ia,ix⟩ := indexed a x ax
    obtain_dep ⟨n,hn,nx⟩ := bf.2 X xW
    have read := vQuery i (vf.bound_l ix).1 n hn x (vf.bound_l ix).2 X xW ix nx
    exact read.symm.trans ((readQ i n a X ia nx).trans
      ⟨fun ⟨V,xv,av⟩ => uniqueF xv xy ▸ av,fun ay => ⟨Y,xy,ay⟩⟩)

end YesMetaZFC.SetTheory.InnerModel.Stacking
