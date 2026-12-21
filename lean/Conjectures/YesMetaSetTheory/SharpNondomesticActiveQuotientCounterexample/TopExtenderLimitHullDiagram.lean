import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectHull
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 线性拟树的关系图沿外层初等映射回拉 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用有界箭头读取搬运同一对前驱坐标，即使下标是被移动的序数。 -/
theoremₛ ep_iteration_map_pull_l
    {ω H R b K₀ U S u J π G₀ G i₀ i k₀ k f₀ f}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K₀ H R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J U S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H R) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U S) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b u H U π)
    (gg : Rd_entry_d G₀ G π) (ii : Rd_entry_d i₀ i π) (kk : Rd_entry_d k₀ k π) (ff : Rd_entry_d f₀ f π) :
    It_map_d G₀ i₀ k₀ f₀ ↔ It_map_d G i k f := by
  let φ : Formula 1 4 := it_map0_m (.bound 3) (.bound 2) (.bound 1) .newest
  let env (A a c p : M.Domain) : Env M 4 :=
    ⟨fin_cases p (fin_cases c (fin_cases a (fun _ => A))), fun _ => A⟩
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive target.transitive mh mu outer φ
    (by simp -implicitDefEqProofs [φ]) (it_map0_delta_l ..) (env G₀ i₀ k₀ f₀) (env G i k f)
    (fin_cases ff (fin_cases kk (fin_cases ii (fun _ => gg))))
  simp only [φ, it_map0_sat_l Z.1, it_map0_iff_l] at moved
  change (It_map_d G₀ i₀ k₀ f₀ ↔ It_map_d G i k f) at moved
  exact moved

/-- 原线性序的原像就是小长度上的线性关系，包含同一个实际关系图中的
    每条自反边、真实前驱及非零极限的共尾性。 -/
theoremₛ it_linear_order_pull_l {ω H R b K₀ U S u J π γ₀ γ T₀ T}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K₀ H R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J U S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H R) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U S) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b u H U π)
    (γγ : Rd_entry_d γ₀ γ π) (tt : Rd_entry_d T₀ T π)
    (order : It_order_d γ T) (linear : It_branch_d γ T γ) :
    It_order_d γ₀ T₀ ∧ It_branch_d γ₀ T₀ γ₀ := by
  have hw := source.omega
  have ht := source.transitive
  have ut := target.transitive
  have ordMove := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw ht ut mh mu outer (KP.ord0_m (.newest : Term 1))
    (by simp -implicitDefEqProofs) (KP.ord0_delta_l _) ⟨fun _ => γ₀, fun _ => γ₀⟩
    ⟨fun _ => γ, fun _ => γ⟩ (fun _ => γγ)
  simp only [KP.ord0_sat_l (ZF.modelsKP Z)] at ordMove
  have ord : M.IsOrdinal γ₀ := ordMove.mpr order.ordinal
  let φ : Formula 1 2 := Formula.forallMem .newest (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 3) (kpair0_m (.bound 2) (.bound 1) .newest)))
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw ht ut mh mu outer φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    ⟨fin_cases T₀ (fun _ => γ₀), fun _ => γ₀⟩ ⟨fin_cases T (fun _ => γ), fun _ => γ⟩
    (fin_cases tt (fun _ => γγ))
  simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
    kpair0_sat_l Z.1] at moved
  change (∀ p, M.mem p T₀ → ∃ i, M.mem i γ₀ ∧ ∃ j, M.mem j γ₀ ∧ KPair_d M p i j) ↔
    (∀ p, M.mem p T → ∃ i, M.mem i γ ∧ ∃ j, M.mem j γ ∧ KPair_d M p i j) at moved
  have shape := moved.mpr (fun p hp => by
    obtain_dep ⟨i, j, pair⟩ := order.relation p hp
    have ij := order.bound i j ⟨p, pair, hp⟩
    exact ⟨i, ij.1, j, ij.2, pair⟩)
  have bounds i j (ij : Rd_entry_d i j T₀) : M.mem i γ₀ ∧ M.mem j γ₀ := by
    obtain_dep ⟨p, pair, hp⟩ := ij
    obtain_dep ⟨i', hi, j', hj, pair'⟩ := shape p hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨hi, hj⟩
  have read i j : Rd_entry_d i j T₀ ↔ M.mem i γ₀ ∧ M.mem j γ₀ ∧ (i = j ∨ M.mem i j) := by
    have transfer (hi : M.mem i γ₀) (hj : M.mem j γ₀) :
        Rd_entry_d i j T₀ ↔ i = j ∨ M.mem i j := by
      obtain_dep ⟨i', _, ii⟩ := outer.1.1.2.2 i (ht γ₀ (outer.1.1.input_mem_of_pairMember γγ) i hi)
      obtain_dep ⟨j', _, jj⟩ := outer.1.1.2.2 j (ht γ₀ (outer.1.1.input_mem_of_pairMember γγ) j hj)
      have hi' := (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu ii γγ).mp hi
      have hj' := (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu jj γγ).mp hj
      have eq : i = j ↔ i' = j' :=
        ⟨fun e => outer.1.1.1.2 j i' j' (e ▸ ii) jj, fun e => outer.1.2 i j j' (e ▸ ii) jj⟩
      exact (outer.entry_l Z hw ht ut mh mu ii jj tt).trans
        ((⟨order.forward i' j', linear.forward_l order hi' hj'⟩ : Rd_entry_d i' j' T ↔ i' = j' ∨ M.mem i' j').trans
          (or_congr eq.symm (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu ii jj).symm))
    exact ⟨fun ij => ⟨(bounds i j ij).1, (bounds i j ij).2,
      (transfer (bounds i j ij).1 (bounds i j ij).2).mp ij⟩, fun ⟨hi, hj, ij⟩ => (transfer hi hj).mpr ij⟩
  obtain_dep ⟨T', canonical, read', _⟩ := it_linear_order_l (ZF.modelsKP Z) ord
  have same := Z.1.eq_of_same_members T₀ T' fun p => ⟨fun hp => by
    obtain_dep ⟨i, _, j, _, code⟩ := shape p hp
    obtain_dep ⟨q, pair, hq⟩ := (read' i j).mpr ((read i j).mp ⟨p, code, hp⟩)
    exact kpair_unique_l M Z.1 pair code ▸ hq, fun hp => by
    obtain_dep ⟨i, j, code⟩ := canonical.relation p hp
    obtain_dep ⟨q, pair, hq⟩ := (read i j).mpr ((read' i j).mp ⟨p, code, hp⟩)
    exact kpair_unique_l M Z.1 pair code ▸ hq⟩
  subst T'
  refine ⟨canonical, ⟨fun _ hi => hi, ?_, fun i j ij _ => (bounds i j ij).1,
    fun i hi => ⟨i, hi, Or.inl rfl⟩⟩⟩
  intro i j hi hj
  rcases ord.compare_eq_l Z.1 hi hj with e | ij | ji
  · exact Or.inl ((read i j).mpr ⟨hi, hj, Or.inl e⟩)
  · exact Or.inl ((read i j).mpr ⟨hi, hj, Or.inr ij⟩)
  · exact Or.inr ((read j i).mpr ⟨hj, hi, Or.inr ji⟩)

/-- 真实箭头的两端沿同一壳限制。与两端限制的交换式恢复小图上所有边
    的初等性，也适用于没有良基证明的末节点。 -/
theoremₛ it_linear_diagram_pull_l
    {ω H R b K₀ U S u J C V π γ₀ γ T₀ T Q₀ Q G₀ G}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K₀ H R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J U S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H R) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U S) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b u H U π)
    (hC : M.mem C H) (ct : M.TransitiveSet C) (vt : M.TransitiveSet V) (cv : Rd_entry_d C V π)
    (qC : M.mem Q₀ C) (gC : M.mem G₀ C)
    (γγ : Rd_entry_d γ₀ γ π) (tt : Rd_entry_d T₀ T π) (qq : Rd_entry_d Q₀ Q π) (gg : Rd_entry_d G₀ G π)
    (big : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω γ T Q G) (linear : It_branch_d γ T γ) :
    It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω γ₀ T₀ Q₀ G₀ ∧ It_branch_d γ₀ T₀ γ₀ := by
  have hw := source.omega
  have ht := source.transitive
  have ut := target.transitive
  obtain ⟨order, branch⟩ := it_linear_order_pull_l Z source target mh mu outer γγ tt big.order linear
  have ownQ := (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu qq cv).mp qC
  have ownG := (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu gg cv).mp gC
  have nodes : Fn0_d γ₀ C Q₀ := (outer.function_l Z hw ht ut mh mu γγ cv qq).mpr
    (fn0_of_function_l (ZF.modelsKP Z) ⟨big.model_function, big.model_domain, fun i hi => by
      obtain_dep ⟨a, ia⟩ := (big.model_domain i).mp hi
      exact ⟨a, (rd_entry_transitive_l vt ownQ ia).2, ia⟩⟩)
  have maps : Fn0_d T₀ C G₀ := (outer.function_l Z hw ht ut mh mu tt cv gg).mpr
    (fn0_of_function_l (ZF.modelsKP Z) ⟨big.map_function, big.map_domain, fun r hr => by
      obtain_dep ⟨f, rf⟩ := (big.map_domain r).mp hr
      exact ⟨f, (rd_entry_transitive_l vt ownG rf).2, rf⟩⟩)
  have value x (hx : M.mem x C) := outer.1.1.2.2 x (ht C hC x hx)
  have index i (hi : M.mem i γ₀) := outer.1.1.2.2 i (ht γ₀ (outer.1.1.input_mem_of_pairMember γγ) i hi)
  have node {i i' a} (ii : Rd_entry_d i i' π) (ia : Rd_entry_d i a Q₀) :
      ∃ a' X P Y W, Rd_entry_d i' a' Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X P ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) a' Y W ∧
        Rd_entry_d X Y π ∧ Rd_entry_d P W π := by
    obtain_dep ⟨a', _, aa⟩ := value a (nodes.bound_l ia).2
    have ia' := (outer.entry_l Z hw ht ut mh mu ii aa qq).mp ia
    obtain_dep ⟨Y, W, my⟩ := big.models i' a' ia'
    obtain_dep ⟨X, P, mx, xx, pp⟩ := ep_set_model_pull_l Z hw ht ut mh mu outer aa my
    exact ⟨a', X, P, Y, W, ia', mx, my, xx, pp⟩
  have edgeIndex {i j f} (hf : It_map_d G₀ i j f) : M.mem i γ₀ ∧ M.mem j γ₀ := by
    obtain_dep ⟨r, pair, rf⟩ := hf
    exact order.bound i j ⟨r, pair, (maps.bound_l rf).1⟩
  have edgeValue {i j f x y} (edge : It_map_d G₀ i j f) (xy : Rd_entry_d x y f) : M.mem x C ∧ M.mem y C := by
    obtain_dep ⟨r, _, rf⟩ := edge
    exact rd_entry_transitive_l ct (maps.bound_l rf).2 xy
  have edge {i i' j j' f} (ii : Rd_entry_d i i' π) (jj : Rd_entry_d j j' π) (hf : It_map_d G₀ i j f) :
      ∃ f', It_map_d G i' j' f' ∧ Rd_entry_d f f' π := by
    obtain_dep ⟨r, pair, rf⟩ := hf
    obtain_dep ⟨f', _, ff⟩ := value f (maps.bound_l rf).2
    exact ⟨f', (ep_iteration_map_pull_l Z source target mh mu outer gg ii jj ff).mp ⟨r, pair, rf⟩, ff⟩
  refine ⟨⟨order, (fn0_function_l (ZF.modelsKP Z) nodes).1, (fn0_function_l (ZF.modelsKP Z) nodes).2.1, ?_,
    (fn0_function_l (ZF.modelsKP Z) maps).1, (fn0_function_l (ZF.modelsKP Z) maps).2.1, ?_, ?_, ?_⟩, branch⟩
  · intro i a ia
    obtain_dep ⟨i', _, ii⟩ := index i (nodes.bound_l ia).1
    obtain_dep ⟨_, X, P, _, _, _, mx, _, _, _⟩ := node ii ia
    exact ⟨X, P, mx⟩
  · intro i j f a X P d Y W hf ha hd mx my
    obtain_dep ⟨i', _, ii⟩ := index i (nodes.bound_l ha).1
    obtain_dep ⟨j', _, jj⟩ := index j (nodes.bound_l hd).1
    obtain_dep ⟨a', X₀, P₀, X', P', ha', ma, ma', hX, hP⟩ := node ii ha
    obtain_dep ⟨d', Y₀, W₀, Y', W', hd', md, md', hY, hW⟩ := node jj hd
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ma mx
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md my
    obtain_dep ⟨f', hf', ff⟩ := edge ii jj hf
    exact ep_set_map_pull_l Z source target mh mu outer mx ma' my md' hX hP hY hW ff
      (big.elementary i' j' f' a' X' P' d' Y' W' hf' ha' hd' ma' md')
  · intro i f hf x y xy
    obtain_dep ⟨i', _, ii⟩ := index i (edgeIndex hf).1
    obtain_dep ⟨f', hf', ff⟩ := edge ii ii hf
    obtain_dep ⟨x', _, xx⟩ := value x (edgeValue hf xy).1
    obtain_dep ⟨y', _, yy⟩ := value y (edgeValue hf xy).2
    have eq := big.identity i' f' hf' x' y' ((outer.entry_l Z hw ht ut mh mu xx yy ff).mp xy)
    exact outer.1.2 x y y' (eq ▸ xx) yy
  · intro i j k f g h hf hg hh x y z xy yz
    obtain_dep ⟨i', _, ii⟩ := index i (edgeIndex hf).1
    obtain_dep ⟨j', _, jj⟩ := index j (edgeIndex hf).2
    obtain_dep ⟨k', _, kk⟩ := index k (edgeIndex hg).2
    obtain_dep ⟨f', hf', ff⟩ := edge ii jj hf
    obtain_dep ⟨g', hg', gg'⟩ := edge jj kk hg
    obtain_dep ⟨h', hh', hh₀⟩ := edge ii kk hh
    obtain_dep ⟨x', _, xx⟩ := value x (edgeValue hf xy).1
    obtain_dep ⟨y', _, yy⟩ := value y (edgeValue hf xy).2
    obtain_dep ⟨z', _, zz⟩ := value z (edgeValue hg yz).2
    exact (outer.entry_l Z hw ht ut mh mu xx zz hh₀).mpr
      (big.comp i' j' k' f' g' h' hf' hg' hh' x' y' z'
        ((outer.entry_l Z hw ht ut mh mu xx yy ff).mp xy)
        ((outer.entry_l Z hw ht ut mh mu yy zz gg').mp yz))

end YesMetaZFC.SetTheory.LargeCardinal
