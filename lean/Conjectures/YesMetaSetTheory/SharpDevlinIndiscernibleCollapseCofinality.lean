import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.StandardEmbedding
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.SkolemHull
import Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix.DevlinCardinalTypes
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleMinimum
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleTruth
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleRestriction
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleCofinality
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleSuccessor
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleOmegaMinimum

theorem Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω θ α C c R b H E : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let realization := fun A d q U G : M.Domain =>
    M.MemberSubset U A ∧ M.IsSetBijectionFromTo I G θ U ∧
    M.IsIncreasingOrdinalSequence I G θ ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω d A q q U
  let candidate := fun i : M.Domain =>
    M.IsOrdinal i ∧ ∃ A d S q U G : M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d i A ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d A S ∧ M.mem q A ∧
      (∀ x, ¬ M.mem x q) ∧ realization A d q U G
  ∀ (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d ω)
    (cardinal : M.IsUncountableCardinal I ω θ) (regular : M.IsRegularCardinal I θ)
    (ord : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Jh_value_d α C)
    (structureCode : YesMetaZFC.SetTheory.Internal.Smem_d I c C R)
    (bc : M.mem b C) (empty : ∀ x, ¬ M.mem x b) (source : realization C c b H E),
    ∃ a A d S q U G z X β B F δ V J e T p : M.Domain,
      M.IsLimitOrdinal a ∧
      (∀ i, M.mem i a → ¬ candidate i) ∧
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d a A ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d A S ∧ (∀ x, ¬ M.mem x q) ∧
      realization A d q U G ∧ entry ω z G ∧
      (∀ x, M.mem x z → ¬ ∃ U' G', realization A d q U' G' ∧ entry ω x G') ∧
      YesMetaZFC.SetTheory.InnerModel.J_d β B ∧ YesMetaZFC.SetTheory.Mc_iso_d X B F ∧
      M.IsOrdinal δ ∧ (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo I J θ V ∧ M.IsIncreasingOrdinalSequence I J θ ∧
      (∀ i y, entry i y J ↔ ∃ x, entry i x G ∧ entry x y F) ∧
      M.IsCofinalSubset V δ ∧ M.IsCofinality I θ δ ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I e B T ∧ M.mem p B ∧ (∀ x, ¬ M.mem x p) ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω e B p p V ∧
      ∃ ha : Nonempty {x // M.mem x A}, ∃ hq : M.mem q A,
        ∃ hb : Nonempty {x // M.mem x B},
          let Source := YesMetaZFC.SetTheory.InnerModel.rt_model_l A ha
          let Target := YesMetaZFC.SetTheory.InnerModel.rt_model_l B hb
          YesMetaZFC.SetTheory.InnerModel.SharpOrdinalHull_d ha (⟨q, hq⟩ : Source.Domain) U X ∧
          (∀ x, M.mem x X → M.IsOrdinal x → ∃ y, M.mem y U ∧ M.mem x y) ∧
          ∀ {n : Nat} (s : Fin n → Source.Domain) (t : Fin n → Target.Domain)
            (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n), φ.FreeClosed →
            (∀ i, entry (s i).val (t i).val F) → ∀ u : Source.Domain, ∀ v : Target.Domain,
              YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
                (⟨s, fun _ => u⟩ : YesMetaZFC.SetTheory.Env Source n) φ ↔
              YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
                (⟨t, fun _ => v⟩ : YesMetaZFC.SetTheory.Env Target n) φ := by
  intro M Z ω θ α C c R b H E I entry realization candidate
  intro hw standard cardinal regular ord level structureCode bc empty source
  obtain ⟨sub₀, enum₀, inc₀, ind₀⟩ := source
  have initial : YesMetaZFC.SetTheory.InnerModel.Devlin_indiscernible_candidate_d I ω θ α :=
    ⟨ord, C, H, E, c, R, b, level, structureCode, bc, empty, sub₀, enum₀, inc₀, ind₀⟩
  obtain ⟨a, limit, existsCandidate, least⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_indiscernible_minimum_limit_l Z
      hw standard cardinal regular ord initial
  obtain ⟨_, A, V₀, J₀, d, S, q, layer, smem, qA, qEmpty, sub₁, enum₁, inc₁, ind₁⟩ :=
    existsCandidate
  obtain ⟨z, U, G, sub, enum, inc, ind, omegaRow, leastRow⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_omega_coordinate_minimum_l Z
      cardinal.2 sub₁ enum₁ inc₁ ind₁
  let ha : Nonempty {x // M.mem x A} := ⟨⟨q, qA⟩⟩
  obtain ⟨X, β, B, F, δ, V, J, e, T, p, hull, hullCofinal, levelB, iso, ordδ, height,
    enumB, incB, rows, cofinal, smemB, pB, pEmpty, indB⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_indiscernible_cofinal_collapse_l (hn := ha) Z
      hw standard limit layer qA qEmpty sub smem regular enum inc ind least
  have rangeJ : M.IsRangeOf I V J := by
    intro y
    constructor
    · intro hy
      obtain ⟨i, _, iy⟩ := enumB.2 y hy
      exact ⟨i, iy⟩
    · rintro ⟨i, iy⟩
      exact enumB.1.1.output_mem_of_pairMember iy
  have nond : M.IsCofinalNondecreasingOrdinalSequence I J θ δ :=
    ⟨cofinal.1, ⟨incB.1, fun i hi j hj ij x y ix jy =>
      Or.inr (incB.2 i hi j hj ij x y ix jy)⟩,
      ⟨ordδ, incB.1, V, rangeJ, cofinal.2.2⟩,
      fun _ _ y iy => cofinal.2.1 y (enumB.1.1.output_mem_of_pairMember iy)⟩
  obtain ⟨κ, cfδ⟩ := YesMetaZFC.SetTheory.ZF.cofinality_exists_l I Z cofinal.1
  have same := nond.cofinality_eq_lengthCofinality Z I regular cfδ
  have cofinality : M.IsCofinality I θ δ := same.symm ▸ cfδ
  let hb : Nonempty {x // M.mem x B} := ⟨⟨p, pB⟩⟩
  refine ⟨a, A, d, S, q, U, G, z, X, β, B, F, δ, V, J, e, T, p,
    limit, ?_, layer, smem, qEmpty, ⟨sub, enum, inc, ind⟩, omegaRow, ?_,
    levelB, iso, ordδ, height, enumB, incB, rows, cofinal, cofinality, smemB, pB, pEmpty, indB,
    ha, qA, hb, hull, hullCofinal, ?_⟩
  · intro i ia hit
    obtain ⟨oi, D, f, Q, r, W, K, layerD, smemD, rD, rEmpty, cover, bij, grows, compare⟩ := hit
    exact least i ia ⟨oi, D, W, K, f, Q, r, layerD, smemD, rD, rEmpty, cover, bij, grows, compare⟩
  · intro x xz hit
    obtain ⟨W, K, realizes, row⟩ := hit
    obtain ⟨cover, bij, grows, compare⟩ := realizes
    exact leastRow x xz ⟨W, K, cover, bij, grows, compare, row⟩
  · intro n s t φ closed pairRows u v
    let Source := YesMetaZFC.SetTheory.InnerModel.rt_model_l A ha
    let Target := YesMetaZFC.SetTheory.InnerModel.rt_model_l B hb
    obtain ⟨lift, elem, liftRows, _, _⟩ :=
      YesMetaZFC.SetTheory.InnerModel.SharpOrdinalHull_d.projected_tails_l Z hull iso enum enumB rows hb
    let ρ : YesMetaZFC.SetTheory.Env Target n := ⟨t, fun _ => v⟩
    let η : YesMetaZFC.SetTheory.Env Source n := ⟨s, fun _ => u⟩
    have align : (YesMetaZFC.SetTheory.image_env_l lift ρ).bound = η.bound := by
      funext i
      exact Subtype.ext (iso.injective _ _ _ (liftRows (t i)) (pairRows i))
    exact (YesMetaZFC.SetTheory.Definitional.Project.Formula.closed_env_l φ closed align).symm.trans
      (elem φ closed ρ).symm
