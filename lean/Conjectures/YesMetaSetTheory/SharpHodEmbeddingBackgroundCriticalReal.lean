import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback
import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal.BackgroundCriticalReal

theorem Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {N : YesMetaZFC.SetTheory.Structure},
  N.Models YesMetaZFC.SetTheory.ZF →
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let H := YesMetaZFC.SetTheory.InnerModel.hod_model_l Z;
  let Q := YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery;
  let Code (ω : M.Domain) (q : Q) (b : M.Domain) : Prop :=
    ∃ (d : Nat) (below : ∀ i : Fin q.indices.length, q.indices.get i < d)
      (a n F k : M.Domain) (v : Fin d → M.Domain),
      YesMetaZFC.SetTheory.Internal.Sformula_d I ω a n F k ∧
      (∀ i, YesMetaZFC.SetTheory.Internal.Num_d i.val (v i)) ∧
      YesMetaZFC.SetTheory.Internal.Scompile_d I ω n F k v
        (q.formula.bind (fun i => YesMetaZFC.SetTheory.Definitional.Term.bound ⟨q.indices.get i, below i⟩)) ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a b;
  let step : Q := ⟨List.cons 0 (List.cons 1 List.nil), YesMetaZFC.SetTheory.Definitional.Formula.mem
    YesMetaZFC.SetTheory.Definitional.Term.newest (YesMetaZFC.SetTheory.Definitional.Term.bound (1 : Fin 2)),
    ⟨rfl, rfl⟩⟩;
  WellFounded M.mem →
  (∀ (a : Nat → M.Domain), (∀ n, M.IsOrdinal (a n)) → ∃ δ, M.IsOrdinal δ ∧ ∀ n, M.mem (a n) δ) →
  ∀ (f : M.Domain → N.Domain), YesMetaZFC.SetTheory.Pe_d f →
    ∀ (identify : N.Domain → M.Domain),
  (∀ x : M.Domain, YesMetaZFC.SetTheory.InnerModel.Hod_d (M := M) x ↔
    ∃ y : N.Domain, YesMetaZFC.SetTheory.InnerModel.Hod_d (M := N) y ∧ identify y = x) →
  (∀ x y : N.Domain, YesMetaZFC.SetTheory.InnerModel.Hod_d (M := N) x →
    YesMetaZFC.SetTheory.InnerModel.Hod_d (M := N) y → (N.mem x y ↔ M.mem (identify x) (identify y))) →
  ∀ {ω α V F κ : M.Domain},
    M.IsOmega ω → YesMetaZFC.SetTheory.V_d I α V → M.IsOrdinal κ → identify (f κ) ≠ κ →
    M.mem κ V → M.IsSetFunction I F →
    (∀ x : H.Domain, M.mem x.val V → M.PairMember I x.val (identify (f x.val)) F) →
    (∀ x : H.Domain, M.mem x.val V → M.mem (identify (f x.val)) V) →
    ∃ j : H.Domain → H.Domain,
      YesMetaZFC.SetTheory.Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ (s : Nat → H.Domain) (G δ W Y D : M.Domain),
        (∀ b : H.Domain, M.mem b.val (s 0).val → j b = b) ∧
        (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
        (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
        (∀ n a, YesMetaZFC.SetTheory.Internal.Num_d n a →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (s n).val G) ∧
        YesMetaZFC.SetTheory.V_d I δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
        (∃ ne : Nonempty {x : M.Domain // M.mem x W},
          YesMetaZFC.SetTheory.Pe_d (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l W ne)
            (N := M) Subtype.val) ∧
        M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo I G ω Y ∧
        (∀ k, M.mem (s k).val Y) ∧
        (M.MemberSubset D ω ∧
          (∀ q : Q, ∃ b, M.mem b ω ∧ Code ω q b) ∧
          ∀ (q : Q) b, Code ω q b →
            (M.mem b D ↔ ∃ p : Q,
              YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery.decode q.encode = some p ∧ p.truth s 0) ∧
            ∀ k, M.mem b D ↔ q.truth s k) ∧
        ∃ b, Code ω step b ∧ M.mem b D ∧
          ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4HOD_background_critical_real_of_embedding_l
