import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Internal.Support

/-! # 标准 ω 背景下的内部初等图

完整内部赋值只需在程序的有限坐标界内保留。将两份赋值限制到这个界，
分别用一对图中的值补全，然后用标准根的反编译传输真值。
-/

namespace YesMetaZFC.SetTheory.Internal.StackingKunenClaimThree
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF)

/-- 集合单射实现原语言初等性时，在标准 ω 的背景中保持全部内部公式码的真值。 -/
theoremₛ smap_of_standard_elementary_l {ω c C R d X S G : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (hC : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (hX : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S)
    (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) G C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val G) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ)) :
    Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X G := by
  let k := ZF.modelsKP z
  obtain_dep ⟨A, codes⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP z)) z hw
  refine ⟨inj, A, codes, ?_⟩
  intro a f g ha hf hg related
  obtain_dep ⟨n, F, r, code⟩ := (codes a).mp ha
  obtain_dep ⟨b, bw, bound⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP z)) z hw code.2.1
  have sub : M.MemberSubset b ω := hw.transitive k b bw
  obtainₛ p, pre := ⟪f ↾ b⟫ using (kp_pair_l (ZF.modelsKP z))
  obtainₛ q, post := ⟪g ↾ b⟫ using (kp_pair_l (ZF.modelsKP z))
  have hp := pre.isSetFunctionFromTo hf sub
  have hq := post.isSetFunctionFromTo hg sub
  obtain ⟨u, hu⟩ := hC.1.2.1
  obtain_dep ⟨v, hv, uv⟩ := inj.1.2.2 u hu
  obtain_dep ⟨f', fill, hf'⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP z)) z (ω := ω) hp hu
  obtain_dep ⟨g', fill', hg'⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP z)) z (ω := ω) hq hv
  have param i x y (ix : Rd_entry_d i x p) (iy : Rd_entry_d i y q) :
      Rd_entry_d x y G := by
    have ix' := (pre.2 i x).mp ix
    have iy' := (post.2 i y).mp iy
    obtain_dep ⟨w, _, xw⟩ := inj.1.2.2 x (hf.output_mem_of_pairMember ix'.2)
    have iw := related i (sub i ix'.1) x w ix'.2 xw
    exact hg.1.2 i w y iw iy'.2 ▸ xw
  obtain_dep ⟨j, nj⟩ := standard b bw
  obtain_dep ⟨l, nr⟩ := standard r (hw.transitive k n code.2.1.1 r code.2.2)
  have transport := ssat_fill_elementary_l z hC hX trC trX
    (V := fun x y => Rd_entry_d x y G) elem code nr nj hp hq fill fill' hu hv uv param
  obtain_dep ⟨E, _, _, hE, _, _, _, _, _⟩ := smdl_table_l (kp_pair_l (ZF.modelsKP z)) z hC.1 code
  obtain_dep ⟨K, _, _, hK, _, _, _, _, _⟩ := smdl_table_l (kp_pair_l (ZF.modelsKP z)) z hX.1 code
  have left : Satisfies_d (kp_pair_l (ZF.modelsKP z)) ω c a f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP z)) ω c a f' :=
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 hC.1 code hE).trans
      ((ssat_agree_l (kp_pair_l (ZF.modelsKP z)) z code.2.1 bound hE code.2.2 ((hE f).mpr hf) ((hE f').mpr hf')
        (senv_fill_agree_l (kp_pair_l (ZF.modelsKP z)) sub pre fill)).trans
          (satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 hC.1 code hE).symm)
  have right : Satisfies_d (kp_pair_l (ZF.modelsKP z)) ω d a g ↔ Satisfies_d (kp_pair_l (ZF.modelsKP z)) ω d a g' :=
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 hX.1 code hK).trans
      ((ssat_agree_l (kp_pair_l (ZF.modelsKP z)) z code.2.1 bound hK code.2.2 ((hK g).mpr hg) ((hK g').mpr hg')
        (senv_fill_agree_l (kp_pair_l (ZF.modelsKP z)) sub post fill')).trans
          (satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 hX.1 code hK).symm)
  exact left.trans (transport.trans right.symm)

end YesMetaZFC.SetTheory.Internal.StackingKunenClaimThree
