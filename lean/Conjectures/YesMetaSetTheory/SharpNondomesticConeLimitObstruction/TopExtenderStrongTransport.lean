import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.TopExtenderStrongWitness
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 秩截段的内部强性沿原初等图传递

截段由阶段自身的累积层计算。对原强性公式的量词作相对化后，可沿阶段之间的
实际初等图搬运。参数的像仍由原图给出，因而对低于临界点的候选基数可读取
同一个序数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际收在阶段 X 内、由该阶段计算的秩截段。 -/
structure Nd_rank_cut_d (X α U : M.Domain) : Prop where
  member : M.mem U X
  hierarchy : Vr_d X α U

private def nd_strong_env {N : Structure.{u}} (x : N.Domain) : Env N 1 :=
  ⟨fun _ => x, fun _ => x⟩

private noncomputable def nd_rank_strong_formula_m : Formula 1 1 :=
  nd_rank_strong_m (𝒞 := kpair_convention_l) .newest

private theorem nd_rank_strong_formula_closed_l : nd_rank_strong_formula_m.FreeClosed := by
  simp -implicitDefEqProofs [nd_rank_strong_formula_m]

private def nd_rank_candidate_slot : Fin 1 → Fin 2 := fun _ => 0

private noncomputable def nd_rank_strong_cofinal_m : Formula 1 0 :=
  .forallE (.imp (Formula.isOrdinal .newest) (.existsE
    (.conj (Formula.isOrdinal .newest) (.conj (.mem (.bound 1) .newest)
      (nd_rank_strong_formula_m.rename nd_rank_candidate_slot)))))

private theorem nd_rank_strong_cofinal_closed_l : nd_rank_strong_cofinal_m.FreeClosed := by
  have body : (nd_rank_strong_formula_m.rename nd_rank_candidate_slot).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun i => .bound (nd_rank_candidate_slot i)) (fun _ => rfl) nd_rank_strong_formula_m).mpr
      nd_rank_strong_formula_closed_l
  simp -implicitDefEqProofs [nd_rank_strong_cofinal_m, Definitional.Formula.FreeClosed, body]

/-- μ 在实际截段 U 中满足纯隶属语言的秩强性公式。 -/
noncomputable def Nd_cut_strong_d (U μ : M.Domain) : Prop :=
  ∃ hμ : M.mem μ U,
    Formula.satisfies (nd_strong_env ⟨μ, hμ⟩ : Env (rt_model_l U ⟨⟨μ, hμ⟩⟩) 1)
      nd_rank_strong_formula_m

/-- 实际截段 U 在其全部内部序数上有共尾的秩强性见证。 -/
noncomputable def Nd_cut_strongs_d (U : M.Domain) : Prop :=
  ∃ (b : M.Domain) (hb : M.mem b U),
    Formula.satisfies (⟨Fin.elim0, fun _ => ⟨b, hb⟩⟩ : Env (rt_model_l U ⟨⟨b, hb⟩⟩) 0)
      nd_rank_strong_cofinal_m

include Z in
/-- 给定截段的本地配对解释，可把公式读成截段内部的实际强性见证。 -/
theoremₛ nd_cut_strong_read_l {U μ} (tu : M.TransitiveSet U) (hμ : M.mem μ U)
    (J : kpair_convention_l.Interpretation (rt_model_l U ⟨⟨μ, hμ⟩⟩)) :
    Nd_cut_strong_d U μ ↔ Nd_rank_strong_d J ⟨μ, hμ⟩ := by
  let ρ : Env (rt_model_l U ⟨⟨μ, hμ⟩⟩) 1 := nd_strong_env ⟨μ, hμ⟩
  have read := nd_rank_strong_sat_l J (rt_model_ext_l Z.1 tu ⟨⟨μ, hμ⟩⟩) ρ .newest
  exact ⟨fun ⟨_, h⟩ => read.mp h, fun h => ⟨hμ, read.mpr h⟩⟩

/-- 截段的实际初等包含把原序数的内部见证读入整个类模型。 -/
theoremₛ Nd_cut_strong_d.elementary_image_l {N : Structure.{v}} {U μ} (hμ : M.mem μ U)
    (strong : Nd_cut_strong_d U μ)
    (e : (rt_model_l U ⟨⟨μ, hμ⟩⟩).Domain → N.Domain)
    (elem : Pe_d (M := rt_model_l U ⟨⟨μ, hμ⟩⟩) (N := N) e)
    (J : kpair_convention_l.Interpretation N) (ext : Extensional N) :
    Nd_rank_strong_d J (e ⟨μ, hμ⟩) := by
  let ρ : Env (rt_model_l U ⟨⟨μ, hμ⟩⟩) 1 := nd_strong_env ⟨μ, hμ⟩
  obtain_dep ⟨_, truth⟩ := strong
  exact (nd_rank_strong_sat_l J ext (image_env_l e ρ) .newest).mp
    ((elem nd_rank_strong_formula_m nd_rank_strong_formula_closed_l ρ).mp truth)

/-- 类拼接中两个界可取类模型的任意内部序数。 -/
theoremₛ Nd_cut_strong_d.class_bounds_l {N : Structure.{v}} {U μ} (hμ : M.mem μ U)
    (strong : Nd_cut_strong_d U μ)
    (e : (rt_model_l U ⟨⟨μ, hμ⟩⟩).Domain → N.Domain)
    (elem : Pe_d (M := rt_model_l U ⟨⟨μ, hμ⟩⟩) (N := N) e)
    (J : kpair_convention_l.Interpretation N) (ext : Extensional N)
    {η θ : N.Domain} (hη : N.IsOrdinal η) (hθ : N.IsOrdinal θ) :
    Nd_bounded_rank_strength_d J (e ⟨μ, hμ⟩) η θ :=
  Nd_rank_strong_d.bounded_l J (Nd_cut_strong_d.elementary_image_l hμ strong e elem J ext) hη hθ

include Z in
/-- 截段内部的共尾语义给出该截段的封闭公式。 -/
theoremₛ nd_cut_strongs_of_native_l {U b} (tu : M.TransitiveSet U) (hb : M.mem b U)
    (J : kpair_convention_l.Interpretation (rt_model_l U ⟨⟨b, hb⟩⟩))
    (cofinal : ∀ x : (rt_model_l U ⟨⟨b, hb⟩⟩).Domain,
      (rt_model_l U ⟨⟨b, hb⟩⟩).IsOrdinal x →
      ∃ μ, (rt_model_l U ⟨⟨b, hb⟩⟩).mem x μ ∧ Nd_rank_strong_d J μ) :
    Nd_cut_strongs_d U := by
  refine ⟨b, hb, ?_⟩
  simp only [nd_rank_strong_cofinal_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_rename, nd_rank_strong_formula_m,
    nd_rank_strong_sat_l J (rt_model_ext_l Z.1 tu ⟨⟨b, hb⟩⟩)]
  intro x ox
  obtain_dep ⟨μ, xμ, strong⟩ := cofinal x ox
  exact ⟨μ, strong.1.1, xμ, strong⟩

include Z in
/-- 从实际秩截段的共尾语句选出一个更高的内部强性见证。 -/
theoremₛ Nd_rank_cut_d.strong_above_l {X a U x} (cut : Nd_rank_cut_d X a U)
    (tx : M.TransitiveSet X) (strong : Nd_cut_strongs_d U) (xa : M.mem x a) :
    ∃ μ, M.mem μ a ∧ M.mem x μ ∧ Nd_cut_strong_d U μ := by
  obtain_dep ⟨b, hb, sat⟩ := strong
  let nu : Nonempty {y : M.Domain // M.mem y U} := ⟨⟨b, hb⟩⟩
  let xU : (rt_model_l U nu).Domain :=
    ⟨x, cut.hierarchy.ordinal_subset_l Z tx cut.member x xa⟩
  let ρ : Env (rt_model_l U nu) 0 := ⟨Fin.elim0, fun _ => ⟨b, hb⟩⟩
  have tu := cut.hierarchy.transitive_l tx cut.member
  have ox := rt_ordinal_l tu nu xU ((cut.hierarchy.ordinal_l cut.member).mem xa)
  have read := sat
  change Formula.satisfies ρ nd_rank_strong_cofinal_m at read
  simp only [nd_rank_strong_cofinal_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_rename] at read
  obtain_dep ⟨μ, oμ, xμ, strength⟩ := read xU ox
  have ordinal := (rt_ordinal_iff_l tu nu (ZF.modelsKP Z) μ).mp oμ
  have μa := cut.hierarchy.ordinal_height_l Z tx cut.member ordinal μ.property
  have same : (Env.reindex ((ρ.push xU).push μ) nd_rank_candidate_slot).bound =
      (nd_strong_env μ).bound := rfl
  exact ⟨μ.val, μa, xμ, μ.property,
    (Formula.closed_env_l _ nd_rank_strong_formula_closed_l same).mp strength⟩

private theoremₛ nd_cut_formula_map_l {ω c d X R Y S j U V}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (tu : M.TransitiveSet U) (tv : M.TransitiveSet V) (uv : Rd_entry_d U V j)
    {nu : Nonempty {x : M.Domain // M.mem x U}} {nv : Nonempty {x : M.Domain // M.mem x V}}
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env (rt_model_l U nu) n) (η : Env (rt_model_l V nv) n)
    (images : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let ξ : Env M (n+1) := ⟨Fin.cases U (fun i => (ρ.bound i).val), fun _ => U⟩
  let ζ : Env M (n+1) := ⟨Fin.cases V (fun i => (η.bound i).val), fun _ => V⟩
  let W : Term (n+1) := .newest
  let values (i : Fin n) : Term (n+1) := .bound i.succ
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tx ty mx my map (lr_rel_m φ W values)
    (lr_rel_closed_l φ closed W values rfl (fun _ => rfl)) (lr_rel_delta_l ..) ξ ζ (Fin.cases uv images)
  exact (sc_relative_sat_l tu nu φ closed ρ ξ W values rfl (fun _ => rfl)).symm.trans
    (moved.trans (sc_relative_sat_l tv nv φ closed η ζ W values rfl (fun _ => rfl)))

/-- 阶段初等图把实际秩截段送到临界点像处的实际秩截段。 -/
theoremₛ Nd_rank_cut_d.image_l {ω c d X R Y S j a b U}
    (cut : Nd_rank_cut_d X a U) (hω : M.IsOmega ω)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (ab : Rd_entry_d a b j) :
    ∃ V, Nd_rank_cut_d Y b V ∧ Rd_entry_d U V j := by
  obtain_dep ⟨V, vY, uv⟩ := map.1.1.2.2 U cut.member
  exact ⟨V, ⟨vY, (map.hierarchy_l Z hω tx ty mx my ab uv).mp cut.hierarchy⟩, uv⟩

/-- 在同一实际初等图上逐基数搬运秩强性。 -/
theoremₛ Nd_rank_cut_d.strong_image_l {ω c d X R Y S j a b U V μ ν}
    (left : Nd_rank_cut_d X a U) (right : Nd_rank_cut_d Y b V)
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (uv : Rd_entry_d U V j) (image : Rd_entry_d μ ν j) :
    Nd_cut_strong_d U μ ↔ Nd_cut_strong_d V ν := by
  have param := map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my image uv
  have moved (hμ : M.mem μ U) (hν : M.mem ν V) :=
    nd_cut_formula_map_l Z hω tx ty mx my map
      (left.hierarchy.transitive_l tx left.member) (right.hierarchy.transitive_l ty right.member)
      uv nd_rank_strong_formula_m nd_rank_strong_formula_closed_l
      (nd_strong_env ⟨μ, hμ⟩ : Env (rt_model_l U ⟨⟨μ, hμ⟩⟩) 1)
      (nd_strong_env ⟨ν, hν⟩ : Env (rt_model_l V ⟨⟨ν, hν⟩⟩) 1) (fun _ => image)
  exact ⟨fun ⟨hμ, strong⟩ => ⟨param.mp hμ, (moved hμ (param.mp hμ)).mp strong⟩,
    fun ⟨hν, strong⟩ => ⟨param.mpr hν, (moved (param.mpr hν) hν).mpr strong⟩⟩

/-- 搬运截段内的整个共尾语句，目标中的上界可超出原嵌入像。 -/
theoremₛ Nd_rank_cut_d.strongs_image_l {ω c d X R Y S j a b U V}
    (left : Nd_rank_cut_d X a U) (right : Nd_rank_cut_d Y b V)
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (uv : Rd_entry_d U V j) (strong : Nd_cut_strongs_d U) : Nd_cut_strongs_d V := by
  obtain_dep ⟨x, hx, sat⟩ := strong
  obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (tx U left.member x hx)
  have hy := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my xy uv).mp hx
  refine ⟨y, hy, ?_⟩
  exact (nd_cut_formula_map_l Z hω tx ty mx my map
    (left.hierarchy.transitive_l tx left.member) (right.hierarchy.transitive_l ty right.member)
    uv nd_rank_strong_cofinal_m nd_rank_strong_cofinal_closed_l
    (⟨Fin.elim0, fun _ => ⟨x, hx⟩⟩ : Env (rt_model_l U ⟨⟨x, hx⟩⟩) 0)
    (⟨Fin.elim0, fun _ => ⟨y, hy⟩⟩ : Env (rt_model_l V ⟨⟨y, hy⟩⟩) 0)
    (fun i => Fin.elim0 i)).mp sat

end YesMetaZFC.SetTheory.LargeCardinal
