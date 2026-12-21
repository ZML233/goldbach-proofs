import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal
import Conjectures.YesMetaSetTheory.SharpHodClosedOrbitCriticalReal.ClosedOrbitCriticalReal

theorem Conjectures.YesMetaSetTheory.SharpHodClosedOrbitCriticalReal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {N : YesMetaZFC.SetTheory.Structure},
  N.Models YesMetaZFC.SetTheory.ZF →
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let H := YesMetaZFC.SetTheory.InnerModel.hod_model_l Z;
  WellFounded M.mem → YesMetaZFC.SetTheory.InnerModel.HodCountableOrdBound_d M →
  ∀ (f : M.Domain → N.Domain), YesMetaZFC.SetTheory.Pe_d f →
    ∀ (identify : N.Domain → M.Domain),
  (∀ x : M.Domain, YesMetaZFC.SetTheory.InnerModel.Hod_d (M := M) x ↔
    ∃ y : N.Domain, YesMetaZFC.SetTheory.InnerModel.Hod_d (M := N) y ∧ identify y = x) →
  (∀ x y : N.Domain, YesMetaZFC.SetTheory.InnerModel.Hod_d (M := N) x →
    YesMetaZFC.SetTheory.InnerModel.Hod_d (M := N) y →
    (N.mem x y ↔ M.mem (identify x) (identify y))) →
  ∀ {ω κ : M.Domain}, M.IsOmega ω → M.IsOrdinal κ → identify (f κ) ≠ κ →
    (∃ β B : M.Domain, YesMetaZFC.SetTheory.V_d I β B ∧
      (∀ n, M.mem (Nat.rec (motive := fun _ => M.Domain) κ (fun _ x => identify (f x)) n) β) ∧
      ∃ T : M.Domain, ∀ x y : M.Domain,
        M.mem x B → YesMetaZFC.SetTheory.InnerModel.Hod_d (M := M) x →
        M.mem y B → YesMetaZFC.SetTheory.InnerModel.Hod_d (M := M) y →
        (M.PairMember I x y T ↔ y = identify (f x))) →
  ∃ α V X F : M.Domain, YesMetaZFC.SetTheory.V_d I α V ∧ M.IsLimitOrdinal α ∧ M.mem κ X ∧
    (∀ x, M.mem x X ↔ M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Hod_d (M := M) x) ∧
    M.IsSetFunctionFromTo I F X X ∧
    (∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ M.mem y X ∧ y = identify (f x)) ∧
    ∃ j : H.Domain → H.Domain,
      YesMetaZFC.SetTheory.Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ (s : Nat → H.Domain) (G δ W Y D : M.Domain),
        (∀ b : H.Domain, M.mem b.val (s 0).val → j b = b) ∧
        (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
        (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
        (∀ k, M.mem (s k).val X) ∧
        (∀ n a, YesMetaZFC.SetTheory.Internal.Num_d n a →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (s n).val G) ∧
        YesMetaZFC.SetTheory.V_d I δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
        (∃ ne : Nonempty {x : M.Domain // M.mem x W},
          YesMetaZFC.SetTheory.Pe_d (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l W ne)
            (N := M) Subtype.val) ∧
        M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo I G ω Y ∧
        (∀ k, M.mem (s k).val Y) ∧
        YesMetaZFC.SetTheory.InnerModel.HodCriticalInternalRead_d Z ω D s ∧
        ∃ b, YesMetaZFC.SetTheory.InnerModel.HodCriticalNativeCode_d Z ω
            YesMetaZFC.SetTheory.InnerModel.hod_critical_step_query_l b ∧ M.mem b D ∧
          ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4HOD_closed_orbit_critical_real_l
