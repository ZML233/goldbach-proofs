import YesMetaZFC.SetTheory.LargeCardinal.Iteration.NiceReturn

/-! # 在指定的原商上读取末端自施加活动边 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ rt_source_ultrafilter_l {L} (trans : M.TransitiveSet L)
    (nl : Nonempty {x // M.mem x L}) (X D U : (rt_model_l L nl).Domain)
    (h : Sf_ultra_d X D U) : Sf_ultra_d X.val D.val U.val := by
  have subset {A B : (rt_model_l L nl).Domain}
      (hAB : (rt_model_l L nl).MemberSubset A B) : M.MemberSubset A.val B.val :=
    fun x hx => hAB ⟨x, trans A.val A.property x hx⟩ hx
  refine ⟨⟨?_, h.base.top, ?_⟩, ?_, ?_, ?_⟩
  · intro A hA
    exact subset (h.base.bounds ⟨A, trans U.val U.property A hA⟩ hA)
  · intro A B hA hB
    obtain_dep ⟨C, hC, ca, cb⟩ :=
      h.base.meet ⟨A, trans U.val U.property A hA⟩ ⟨B, trans U.val U.property B hB⟩ hA hB
    exact ⟨C.val, hC, subset ca, subset cb⟩
  · intro A hA
    obtain ⟨x, hx⟩ := h.proper ⟨A, trans U.val U.property A hA⟩ hA
    exact ⟨x.val, hx⟩
  · intro A B hA hB bd ab
    exact h.upward ⟨A, trans U.val U.property A hA⟩ ⟨B, trans X.val X.property B hB⟩
      hA hB (fun x hx => bd x.val hx) (fun x hx => ab x.val hx)
  · intro A B hA ad hB compl
    exact h.decides ⟨A, trans X.val X.property A hA⟩ ⟨B, trans X.val X.property B hB⟩
      hA (fun x hx => ad x.val hx) hB (fun x => compl x.val)

include Z

/-- 相对测度族的源内子集二择沿传递壳读取。任意内部有限支撑由壳的有限闭性回收。 -/
theoremₛ Fs_read_d.measure_family_read_l {ω L} (ambient : Fs_read_d ω L)
    (nl : Nonempty {x // M.mem x L}) (w κ ℓ X F : (rt_model_l L nl).Domain) (hw : w.val = ω)
    (h : Em_source_d w κ ℓ X F) : Em_source_d ω κ.val ℓ.val X.val F.val := by
  have trans := ambient.transitive
  have ent := rt_entry_l trans nl Z.1
  have fn := rt_fn_l trans nl Z.1
  have wL : M.mem ω L := hw ▸ w.property
  refine ⟨?_, ?_, ?_⟩
  · intro n a hn ha
    let n' : (rt_model_l L nl).Domain := ⟨n, trans ω wL n hn⟩
    let a' : (rt_model_l L nl).Domain :=
      ⟨a, ambient.functions n ℓ.val a hn (trans ℓ.val ℓ.property) ha⟩
    have hn' : (rt_model_l L nl).mem n' w := by
      change M.mem n w.val
      exact hw.symm ▸ hn
    obtain_dep ⟨U, hU⟩ := h.total n' a' hn' ((fn n' ℓ a').mpr ha)
    exact ⟨U.val, (ent a' U F).mp hU⟩
  · intro a U V hU hV
    have au := rd_entry_transitive_l trans F.property hU
    have av := rd_entry_transitive_l trans F.property hV
    exact congrArg Subtype.val (h.function ⟨a, au.1⟩ ⟨U, au.2⟩ ⟨V, av.2⟩
      ((ent ..).mpr hU) ((ent ..).mpr hV))
  · intro a U hU
    have au := rd_entry_transitive_l trans F.property hU
    obtain_dep ⟨n, D, hn, ha, ds, ultra⟩ :=
      h.measure ⟨a, au.1⟩ ⟨U, au.2⟩ ((ent ..).mpr hU)
    change M.mem n.val w.val at hn
    have hnω : M.mem n.val ω := hw ▸ hn
    exact ⟨n.val, D.val, hnω, (fn ..).mp ha, (ambient.space_read_l Z nl κ n D hnω).mp ds,
      rt_source_ultrafilter_l trans nl X D ⟨U, au.2⟩ ultra⟩

/-- 在指定投影上读取逐点常值代表。代表和箭头由原图给出。 -/
theoremₛ Fs_read_d.constant_arrow_read_l {ω L} (ambient : Fs_read_d ω L)
    (nl : Nonempty {x // M.mem x L}) (X q j : (rt_model_l L nl).Domain)
    (h : Ep_constants_d X q j) : Ep_constants_d X.val q.val j.val := by
  have trans := ambient.transitive
  have ent := rt_entry_l trans nl Z.1
  intro x E hxE
  have xe := rd_entry_transitive_l trans j.property hxE
  obtain_dep ⟨u, a, B, f, D, hd, ⟨hf, C, hc, fn⟩, constant, hfb, hp, huE⟩ :=
    h ⟨x, xe.1⟩ ⟨E, xe.2⟩ ((ent ..).mpr hxE)
  exact_pack ⟨u.val, a.val, B.val, f.val, D.val, hd,
    ⟨hf, C.val, hc, (rt_fn_l trans nl Z.1 ..).mp fn⟩,
    fun v hvD => (ent ..).mp (constant ⟨v, trans D.val D.property v hvD⟩ hvD), hfb,
    (rt_kpair_l Z.1 (KP.exists_pair (ZF.modelsKP Z)) trans nl ambient.pair ..).mp hp, (ent ..).mp huE⟩

theoremₛ Fs_read_d.payload_read_l {ω L} (ambient : Fs_read_d ω L)
    (nl : Nonempty {x // M.mem x L}) (p κ ℓ F : (rt_model_l L nl).Domain)
    (h : It_payload_d p κ ℓ F) : It_payload_d p.val κ.val ℓ.val F.val := by
  obtain_dep ⟨r, outer, inner⟩ := h
  have kp := rt_kpair_l Z.1 (KP.exists_pair (ZF.modelsKP Z)) ambient.transitive nl ambient.pair
  exact ⟨r.val, (kp ..).mp outer, (kp ..).mp inner⟩

/-- 所属模型也是实际前驱时，在已有原系统的同一个极限上恢复共同低部及活动边。
    目标只需原关系码。原投影、常值图和载荷均由调用者指定。 -/
theoremₛ Ep_system_d.self_active_l {ω κ J₀ ℓ X R F c J O V A p T W q b B S j e}
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O V A p T W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J₀ X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ ℓ F) (family : Em_source_d ω κ ℓ X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X F)
    (limit : Di_limit_d A p T W q B S) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b B S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c b X B j) (payload : It_payload_d e κ ℓ F)
    (constants : Ep_constants_d X q j) :
    It_active_d Z ω c c b j e := by
  have owned := loc
  obtain_dep ⟨_, hκ, hℓ, hF, _⟩ := owned
  have fs := source.read_source_l Z
  have agree : Ea_agree_d ω κ X X := fun _ _ _ _ _ _ => Iff.rfl
  obtain_dep ⟨z, Γ, k, numbers, agreement, zs, _, ks⟩ :=
    agree.raw_l Z fs (source.omega.transitive (ZF.modelsKP Z)) mx mx source.transitive hκ hκ
  have graph := system.toEp_graph_d.raw_l Z fs mx source.theory source mx hκ hℓ hF
    numbers zs agreement (fun x y xy => ((ks x y).mp xy).2) family coherent
  refine_pack ⟨κ, ℓ, F, X, R, X, R, payload, mx.1, mx.1,
    ω, z, Γ, k, ℓ, J, O, V, A, p, T, W, q, B, S, loc, numbers, agreement, ?_,
    graph, system.diagram, limit, model, map, ?_⟩
  · intro x
    constructor
    · intro hx
      have hX := source.transitive ℓ hℓ x hx
      exact ⟨hX, (mx.2 x ℓ).mpr ⟨hX, hℓ, hx⟩⟩
    · intro hx
      exact ((mx.2 x ℓ).mp hx.2).2.2
  · intro x y hxy
    obtain_dep ⟨u, a, C, f, D, _, ff, fc, hf, pair, hu⟩ := constants x y hxy
    exact_pack ⟨a, D, f, ff.function_l source.transitive, fc, u, C, pair, hf, hu⟩

end YesMetaZFC.SetTheory.LargeCardinal
