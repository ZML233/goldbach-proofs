import Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor.TopExtenderFactor
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpoint

/-! # Steel §3.2 同一顶超幂的截点

坍塌因子固定支撑界以下的序数。原移位的函数闭性沿实际图条目回到坍塌超幂。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_factor_distinct_entry_l {N Y e g h d a b a' b' : M.Domain}
    (tr : M.TransitiveSet N) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N Y)
    (mem : ∀ x y u v, Rd_entry_d x u e → Rd_entry_d y v e → (M.mem x y ↔ M.mem u v))
    (gh : Rd_entry_d g h e) (fn : Fn0_d d d h) (aa : Rd_entry_d a a' e)
    (bb : Rd_entry_d b b' e) (ne : a ≠ b) (ab : Rd_entry_d a b g) : Rd_entry_d a' b' h := by
  obtain_dep ⟨p, pair, pg⟩ := ab
  obtain_dep ⟨s, t, single, both, outer⟩ := pair
  have pN := tr g (inj.1.input_mem_of_pairMember gh) p pg
  have sp := (outer s).mpr (Or.inl rfl)
  have tp := (outer t).mpr (Or.inr rfl)
  obtain_dep ⟨p', _, pp⟩ := inj.1.2.2 p pN
  obtain_dep ⟨s', _, ss⟩ := inj.1.2.2 s (tr p pN s sp)
  obtain_dep ⟨t', _, tt⟩ := inj.1.2.2 t (tr p pN t tp)
  have ph := (mem p g p' h pp gh).mp pg
  obtain_dep ⟨x, _, y, _, pair'⟩ := fn.1 p' ph
  obtain_dep ⟨S, T, single', both', outer'⟩ := pair'
  have distinct : a' ≠ b' := fun eq => ne (inj.2 a b b' (eq ▸ aa) bb)
  have bt := (both b).mpr (Or.inr rfl)
  have at' := (mem a t a' t' aa tt).mp ((both a).mpr (Or.inl rfl))
  have bt' := (mem b t b' t' bb tt).mp bt
  have ht : t' = T := ((outer' t').mp ((mem t p t' p' tt pp).mp tp)).elim
    (fun eq => (distinct (((single' a').mp (eq ▸ at')).trans ((single' b').mp (eq ▸ bt')).symm)).elim)
    id
  have st : s ≠ t := fun eq => ne ((single b).mp (eq.symm ▸ bt)).symm
  have hs : s' = S := ((outer' s').mp ((mem s p s' p' ss pp).mp sp)).elim id
    (fun eq => (st (inj.2 s t T (eq ▸ ss) (ht ▸ tt))).elim)
  have hx := (single' a').mp (hs ▸ (mem a s a' s' aa ss).mp ((single a).mpr rfl))
  have hy : b' = y := ((both' b').mp (ht ▸ bt')).elim
    (fun eq => (distinct (hx.trans eq.symm)).elim) id
  have imagePair : KPair_d M p' x y := ⟨S, T, single', both', outer'⟩
  exact ⟨p', hx.symm ▸ hy.symm ▸ imagePair, ph⟩

/-- 原移位的严格截点在同一顶扩张子坍塌后仍有函数闭性。 -/
theoremₛ sharp4MOmega_top_cutpoint_l
    {ω X P R Y Q j κ k L q c C W ξ : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (length : Ep_length_d Z ω κ L X R j Y q c C W) (oL : M.IsOrdinal L)
    (ξL : M.mem ξ L) (cut : Je_cutpoint_d X κ k j ξ) :
    ∃ b d N i e κ', Ep_realizer_d Z ω X q b c C W d N i ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i κ κ' ∧ (∀ η, M.mem η ξ → Rd_entry_d η η e) ∧
      Je_cutpoint_d X κ κ' i ξ := by
  obtain_dep ⟨b, d, N, T, i, e, κ', hm, hn, tr, hi, inj, mem, _, triangle, _, fixed, critical, sub, realizer⟩ := length
  have fix : ∀ η, M.mem η ξ → Rd_entry_d η η e := fun η ηξ => fixed η (oL.transitive ξ ξL η ηξ)
  refine ⟨b, d, N, i, e, κ', realizer, critical, fix, sub ξ ξL, ?_⟩
  intro f fX fn g fg a aξ v av
  by_cases eq : a = v
  · exact eq ▸ aξ
  · have gFn := (Smap_d.function_l Z hw tx tr hm hn hi critical.image critical.image fg).mp fn
    have vN := tr κ' (hi.1.1.output_mem_of_pairMember critical.image) v (gFn.bound_l av).2
    obtain_dep ⟨v', _, vv⟩ := inj.1.2.2 v vN
    obtain_dep ⟨h, _, gh⟩ := inj.1.2.2 g (hi.1.1.output_mem_of_pairMember fg)
    have fh := (triangle f g h fg).mp gh
    have hFn := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit.image crit.image fh).mp fn
    have av' := momega_factor_distinct_entry_l Z tr inj mem gh hFn (fix a aξ) vv eq av
    have v'ξ := cut.2 f fX fn h fh a aξ v' av'
    exact (inj.2 v v' v' vv (fix v' v'ξ)).symm ▸ v'ξ

end YesMetaZFC.SetTheory.InnerModel
