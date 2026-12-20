import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.Model.SetTheory.TransitiveImage
import Conjectures.YesMetaSetTheory.ClassPredicateBoundedTransport.Proof

theorem Conjectures.YesMetaSetTheory.ClassPredicateBoundedTransport :
    ∀ {M : YesMetaZFC.SetTheory.Structure}
  {N : YesMetaZFC.SetTheory.Structure} {n : Nat},
  M.Models YesMetaZFC.SetTheory.ZF →
    N.Models YesMetaZFC.SetTheory.KPi →
      ∀ (e : M.Domain → N.Domain),
        @Function.Injective M.Domain N.Domain e →
          (∀ (a : M.Domain) (y : N.Domain),
              Iff (N.mem y (e a)) (@Exists M.Domain fun b => And (M.mem b a) (@Eq N.Domain (e b) y))) →
            (∀ (a : N.Domain), N.IsOrdinal a → @Exists M.Domain fun b => N.mem a (e b)) →
              ∀ (f : YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema n) (p : YesMetaZFC.SetTheory.Env M n)
                (x : M.Domain),
                Iff
                  (@YesMetaZFC.SetTheory.InnerModel.Lp_d N n
                    (@YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema.toUnarySchema n f)
                    (@YesMetaZFC.SetTheory.image_env_l M N e n p) (e x))
                  (@YesMetaZFC.SetTheory.InnerModel.Lp_d M n
                    (@YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema.toUnarySchema n f) p x) :=
  @YesMetaZFC.SetTheory.InnerModel.lp_delta0_image_iff_l
