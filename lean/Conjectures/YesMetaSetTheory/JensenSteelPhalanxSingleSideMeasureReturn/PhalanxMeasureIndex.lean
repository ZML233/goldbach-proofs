import Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn.PhalanxMeasureReturn

/-! # 稳定 phalanx 中的实际幂集编号

把单侧的实际编号视作其值域上的双射。先搬运值域，再把逆编号作为一列
序数子集搬运。目的源从这一列读回原幂集和原编号，供同一正规测度回返使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 只在一侧给出的编号经实际逆图搬运，另一侧得到的是同一编号图。 -/
theoremₛ js_phalanx_power_index_mem_l
    {ω Λ K X R K' Y S κ D e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K' Y S)
    (forward : Ea_subset_d ω Λ X Y) (small : M.MemberSubset κ Λ) (hκX : M.mem κ X)
    (bound : ∀ A, M.mem A D → M.MemberSubset A κ)
    (heX : M.mem e X) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Λ) :
    M.mem D Y ∧ M.mem e Y := by
  obtain_dep ⟨c, mx⟩ := source.code
  obtain_dep ⟨d, my⟩ := target.code
  have ef := fn0_of_function_l (ZF.modelsKP Z) index.1
  have hDX := sc_function_domain_mem_l Z source.omega source.transitive mx source.theory heX ef
  obtain_dep ⟨B, hBX, range⟩ := sc_range_source_l Z source.omega source.transitive mx source.theory heX
  have smallB : M.MemberSubset B Λ := by
    intro b hb
    obtain_dep ⟨a, ab⟩ := (range b).mp hb
    exact (ef.bound_l ab).2
  have hBY := forward.set_l Z source target hBX smallB
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D B := by
    refine ⟨⟨⟨index.1.1, index.1.2.1, ?_⟩, index.2⟩, ?_⟩
    · intro a ha
      obtain_dep ⟨b, _, ab⟩ := index.1.2.2 a ha
      exact ⟨b, (range b).mpr ⟨a, ab⟩, ab⟩
    · intro b hb
      obtain_dep ⟨a, ab⟩ := (range b).mp hb
      exact ⟨a, (ef.bound_l ab).1, ab⟩
  obtainₛ f, bf, reverse := ⟪invₛ(e)⟫ via bij
  have ff := fn0_of_function_l (ZF.modelsKP Z) bf.1.1
  have hfX := sc_inverse_mem_l Z source.omega source.transitive mx source.theory hDX hBX heX ff reverse
  have hfY := js_phalanx_subset_sequence_mem_l Z source target forward smallB small hBX hBY hκX hDX hfX ff
    (fun _ a ba => bound a (ff.bound_l ba).2)
  obtain_dep ⟨A, hAY, actualRange⟩ := sc_range_source_l Z target.omega target.transitive my target.theory hfY
  have same := Z.1.eq_of_same_members A D (fun a =>
    (actualRange a).trans ⟨fun ⟨_, ba⟩ => (ff.bound_l ba).2, fun ha => by
      obtain_dep ⟨b, _, ba⟩ := bf.2 a ha
      exact ⟨b, ba⟩⟩)
  have hDY : M.mem D Y := same ▸ hAY
  have heY := sc_inverse_mem_l Z target.omega target.transitive my target.theory hBY hDY hfY
    (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) (fun a b => (reverse b a).symm)
  exact ⟨hDY, heY⟩

/-- 在任一侧给出实际幂集编号，即可回返同一正规测度。双向一致性也
    把原幂集认作目标源中的实际相对幂集。 -/
theoremₛ js_phalanx_numbered_measure_return_l
    {ω Λ K X R K' Y S κ D e U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K' Y S)
    (agree : Ea_agree_d ω Λ X Y) (ord : M.IsOrdinal κ) (small : M.MemberSubset κ Λ)
    (hκX : M.mem κ X) (hκY : M.mem κ Y) (power : FilterZF.Source_d X κ D)
    (he : M.mem e X ∨ M.mem e Y) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Λ)
    (hU : M.mem U X) (measure : Nm_measure_d (M := rt_model_l X ⟨⟨κ, hκX⟩⟩) ⟨κ, hκX⟩ ⟨U, hU⟩) :
    M.mem D Y ∧ FilterZF.Source_d Y κ D ∧ M.mem e Y ∧
      ∃ hu : M.mem U Y, Nm_measure_d (M := rt_model_l Y ⟨⟨κ, hκY⟩⟩) ⟨κ, hκY⟩ ⟨U, hu⟩ := by
  have forward := agree.subset_l
  have back : Ea_subset_d ω Λ Y X := fun n E A hn space sub => (agree n E A hn space sub).mpr
  have bound A (hA : M.mem A D) := ((power A).mp hA).2
  have shared : M.mem e X ∧ M.mem e Y := by
    rcases he with heX | heY
    · exact ⟨heX, (js_phalanx_power_index_mem_l Z source target forward small hκX bound heX index).2⟩
    · exact ⟨(js_phalanx_power_index_mem_l Z target source back small hκY bound heY index).2, heY⟩
  obtain_dep ⟨d, my⟩ := target.code
  have hDY := sc_function_domain_mem_l Z target.omega target.transitive my target.theory shared.2
    (fn0_of_function_l (ZF.modelsKP Z) index.1)
  have targetPower : FilterZF.Source_d Y κ D := by
    intro A
    constructor
    · intro hA
      obtain ⟨hAX, sub⟩ := (power A).mp hA
      exact ⟨forward.set_l Z source target hAX (fun a ha => small a (sub a ha)), sub⟩
    · rintro ⟨hAY, sub⟩
      exact (power A).mpr ⟨back.set_l Z target source hAY (fun a ha => small a (sub a ha)), sub⟩
  exact ⟨hDY, targetPower, shared.2,
    js_phalanx_same_measure_return_l Z source target agree ord small hκX hκY power shared.1 shared.2 index hU measure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
