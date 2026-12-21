import Conjectures.YesMetaSetTheory.NeemanIntermediaryPrefixUnion.IntermediaryPrefixUnion
import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.ShrubLimitTail
import Conjectures.YesMetaSetTheory.NeemanCofinalPrefixAssembly.IntermediaryPrefixAssembly

theorem Conjectures.YesMetaSetTheory.NeemanCofinalPrefixAssembly :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω α len T A : M.Domain} {G : Fin 7 → M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let edge := fun (i x H : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x H
  let kept := fun (a : Fin 7) (i b : M.Domain) => M.mem i b ∨ 4 ≤ a.val ∧ i = b
  M.IsOmega ω →
  (M.IsSetFunction I A ∧ M.IsDomainOf I ω A ∧
    (∀ a, M.IsSetFunction I (G a)) ∧ (∀ a, M.IsDomainOf I ω (G a)) ∧
    (∀ n b, edge n b A → M.mem b α ∧ edge b α T) ∧
    (∀ n m b d, M.SuccessorOf m n → edge n b A → edge m d A → M.mem b d) ∧
    (∀ j, M.mem j α → edge j α T → ∃ n b, edge n b A ∧ edge j b T) ∧
    (∀ n b a H, edge n b A → edge n H (G a) → M.IsSetFunction I H ∧
      ∀ i, kept a i b → ∃ x, edge i x H) ∧
    (∀ n m b d a H J, M.SuccessorOf m n → edge n b A → edge m d A →
      edge n H (G a) → edge m J (G a) →
      ∀ i x, kept a i b → edge i x H → edge i x J)) →
  (M.IsOrdinal len ∧
    (∀ p, M.mem p T → ∃ i j, YesMetaZFC.SetTheory.KPair_d M p i j) ∧
    (∀ i j, edge i j T → M.mem i len ∧ M.mem j len) ∧
    (∀ i, M.mem i len → edge i i T) ∧
    (∀ i j k, edge i j T → edge j k T → edge i k T) ∧
    (∀ i j, edge i j T → i = j ∨ M.mem i j) ∧
    (∀ i j k, edge i k T → edge j k T → edge i j T ∨ edge j i T) ∧
    (∀ i j, M.mem j len → M.SuccessorOf j i →
      ∃ k, M.mem k j ∧ ∀ l, edge l j T ↔ l = j ∨ edge l k T) ∧
    (∀ δ, M.mem δ len → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ edge j δ T ∧ (i = j ∨ M.mem i j))) → M.mem α len → M.IsLimitOrdinal α →
  ∃ D F, YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_tables_d Z ω α D F ∧
    (∀ n s, edge n s F ↔ ∃ v : Fin 9 → M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v s ∧ edge n (v 0) A ∧ M.SuccessorOf (v 1) (v 0) ∧
      ∀ a, edge n (v (YesMetaZFC.SetTheory.LargeCardinal.it_intermediary_prefix_column_l a)) (G a)) ∧
    ∃ U : Fin 7 → M.Domain, ∀ a,
      M.IsSetFunction I (U a) ∧ M.IsDomainOf I α (U a) ∧
      (∀ i x, edge i x (U a) ↔ ∃ n b H,
        edge n b A ∧ edge n H (G a) ∧ kept a i b ∧ edge i x H) ∧
      ∀ n b H, edge n b A → edge n H (G a) →
        ∀ i, kept a i b → ∀ x, edge i x (U a) ↔ edge i x H := by
  intro M Z ω α len T A G I edge kept hw columns tree hα limit
  obtain ⟨endpoints, endpointDomain, archives, archiveDomain, terminal, increasing,
    coversBranch, graph, keep⟩ := columns
  have input : YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_columns_d Z ω α T A G :=
    ⟨endpoints, endpointDomain, archives, archiveDomain, terminal, increasing, coversBranch, graph, keep⟩
  obtain ⟨ordinal, relation, bound, refl, trans, forward, chain, predecessor, cofinal⟩ := tree
  have order : YesMetaZFC.SetTheory.LargeCardinal.It_order_d len T :=
    ⟨ordinal, relation, bound, refl, trans, forward, chain, predecessor, cofinal⟩
  exact YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_columns_d.assemble_l Z
    hw input order hα limit
