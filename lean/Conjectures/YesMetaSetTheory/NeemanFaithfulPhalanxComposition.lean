import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Card.Aleph.Basic
import Conjectures.YesMetaSetTheory.NeemanFaithfulPhalanxComposition.Phalanx
import Conjectures.YesMetaSetTheory.NeemanFaithfulPhalanxComposition.PhalanxComposition
import Conjectures.YesMetaSetTheory.NeemanFaithfulPhalanxComposition.PhalanxFaithfulness

theorem Conjectures.YesMetaSetTheory.NeemanFaithfulPhalanxComposition :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω α length Q H Q' H' Q'' H'' P S : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let phalanx := fun (A K : M.Domain) =>
      M.IsOrdinal α ∧ M.SuccessorOf length α ∧ M.IsSetFunction I A ∧ M.IsDomainOf I length A ∧
      (∀ i a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I a) ∧ YesMetaZFC.SetTheory.LargeCardinal.It_rho_labels_d Z α K ∧
      (∀ i a X R ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.Internal.Smem_d I a X R → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ K → M.mem ρ X) ∧
      (∀ i j a b X R Y U ρ, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j b A →
        YesMetaZFC.SetTheory.Internal.Smem_d I a X R → YesMetaZFC.SetTheory.Internal.Smem_d I b Y U → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ K →
        ∃ V, M.mem V X ∧ M.mem V Y ∧ YesMetaZFC.SetTheory.Vr_d X ρ V ∧ YesMetaZFC.SetTheory.Vr_d Y ρ V)
    let embedding := fun (A K D J F : M.Domain) =>
      M.IsSetFunction I F ∧ M.IsDomainOf I length F ∧
      (∀ i a b X R Y U f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b D → YesMetaZFC.SetTheory.Internal.Smem_d I a X R → YesMetaZFC.SetTheory.Internal.Smem_d I b Y U →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f F → YesMetaZFC.SetTheory.Internal.Smap_d I ω a b X Y f) ∧
      (∀ i ρ ρ' f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ K → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ' J → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ρ ρ' f) ∧
      (∀ i j a X R ρ V f g, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.Internal.Smem_d I a X R → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ K →
        M.mem V X → YesMetaZFC.SetTheory.Vr_d X ρ V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j g F →
        ∀ x, M.mem x V ∨ x = ρ → ∃ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y g)
    let cardinalSuccessor := fun (X ρ ν : M.Domain) =>
      ∃ hρ : M.mem ρ X, ∃ hν : M.mem ν X,
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
          (⟨Fin.cases ⟨ν, hν⟩ (fun _ => ⟨ρ, hρ⟩), fun _ => ⟨ρ, hρ⟩⟩ :
            YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l X ⟨⟨ρ, hρ⟩⟩) 2)
          (YesMetaZFC.SetTheory.Definitional.Project.Formula.isCardinalSuccessor YesMetaZFC.SetTheory.kpair_convention_l .newest (.bound 1))
    let faithful := fun (A K F : M.Domain) =>
      (∀ i a X R ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.Internal.Smem_d I a X R → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ K →
        ∃ ν V, cardinalSuccessor X ρ ν ∧ M.mem V X ∧ YesMetaZFC.SetTheory.Vr_d X ν V) ∧
      (∀ i j a X R ρ ν V f g, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.Internal.Smem_d I a X R →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ρ K → cardinalSuccessor X ρ ν → M.mem V X → YesMetaZFC.SetTheory.Vr_d X ν V →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j g F → ∀ x, M.mem x V → ∃ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y g)
    ∀ (hω : M.IsOmega ω) (source : phalanx Q H) (middle : phalanx Q' H')
      (target : phalanx Q'' H'') (left : embedding Q H Q' H' P) (right : embedding Q' H' Q'' H'' S)
      (faithfulLeft : faithful Q H P) (faithfulRight : faithful Q' H' S),
      ∃ C, embedding Q H Q'' H'' C ∧ faithful Q H C ∧
        ∀ i h, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i h C ↔ ∃ f g, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g S ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d f g h) := by
  intro M Z ω α length Q H Q' H' Q'' H'' P S
  dsimp only
  intro hω source middle target left right faithfulLeft faithfulRight
  rcases source with ⟨oQ, nQ, fQ, dQ, mQ, cQ, pQ, rQ⟩
  rcases middle with ⟨oM, nM, fM, dM, mM, cM, pM, rM⟩
  rcases target with ⟨oT, nT, fT, dT, mT, cT, pT, rT⟩
  rcases left with ⟨lf, ld, le, lc, la⟩
  rcases right with ⟨rf, rd, re, rc, ra⟩
  have source : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_d Z α length Q H := ⟨oQ, nQ, fQ, dQ, mQ, cQ, pQ, rQ⟩
  have middle : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_d Z α length Q' H' := ⟨oM, nM, fM, dM, mM, cM, pM, rM⟩
  have target : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_d Z α length Q'' H'' := ⟨oT, nT, fT, dT, mT, cT, pT, rT⟩
  have left : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_embedding_d Z ω length Q H Q' H' P := ⟨lf, ld, le, lc, la⟩
  have right : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_embedding_d Z ω length Q' H' Q'' H'' S := ⟨rf, rd, re, rc, ra⟩
  have faithfulLeft : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_completely_faithful_d Z Q H P :=
    ⟨faithfulLeft.1, faithfulLeft.2⟩
  have faithfulRight : YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_completely_faithful_d Z Q' H' S :=
    ⟨faithfulRight.1, faithfulRight.2⟩
  obtain ⟨C, embedding, faithful, rows⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.It_phalanx_embedding_d.compose_completely_faithful_l
      Z hω source middle target left right faithfulLeft faithfulRight
  exact ⟨C, ⟨embedding.function, embedding.domain, embedding.elementary, embedding.cut, embedding.agree⟩,
    ⟨faithful.levels, faithful.agree⟩, rows⟩
