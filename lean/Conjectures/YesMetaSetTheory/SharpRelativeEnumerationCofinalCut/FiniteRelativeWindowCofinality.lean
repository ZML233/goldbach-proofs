import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteRelativeWindows

/-! # 有限后继锐锋的共尾窗口

限制源枚举并复合逆坍塌。复合图的值域并给出序数截口，逐行读法和指标
初段性识别截口内的全类坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v w

section

variable {M : Structure.{u}} {P : Structure.{w}} {N : Structure.{v}} (Z : M.Models ZF)

/-- 复合图同时读取原源坐标行及同一指标下的全类坐标。 -/
theoremₛ sharp_relative_prefix_composite_l
    {η δ X H Y E G : M.Domain} (sub : M.MemberSubset δ η)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E η H) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y)
    (value : {k // M.mem k δ} → M.Domain)
    (read : ∀ (k : {k // M.mem k δ}) x, Rd_entry_d k.val x E → Rd_entry_d x (value k) G) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F δ Y ∧
      (∀ k y, Rd_entry_d k y F ↔ M.mem k δ ∧ ∃ x, Rd_entry_d k x E ∧ Rd_entry_d x y G) ∧
      ∀ (k : {k // M.mem k δ}) y, Rd_entry_d k.val y F → y = value k := by
  obtainₛ E₀, restriction := ⟪E ↾ δ⟫ using (kp_pair_l (ZF.modelsKP Z))
  have restricted := restriction.isSetFunctionFromTo enum sub
  have intoSource : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E₀ δ X :=
    ⟨restricted.1, restricted.2.1, fun k hk => (restricted.2.2 k hk).imp fun x hx =>
      ⟨graph.input_mem_of_pairMember (read ⟨k, hk⟩ x ((restriction.2 k x).mp hx.2).2), hx.2⟩⟩
  obtainₛ F, fn, composition := ⟪G ∘ E₀⟫ via intoSource, graph
  have rows k y : Rd_entry_d k y F ↔ M.mem k δ ∧ ∃ x, Rd_entry_d k x E ∧ Rd_entry_d x y G :=
    (composition k y).trans
      ⟨fun ⟨hk, x, kx, xy⟩ => ⟨hk, x, ((restriction.2 k x).mp kx).2, xy⟩,
       fun ⟨hk, x, kx, xy⟩ => ⟨hk, x, (restriction.2 k x).mpr ⟨hk, kx⟩, xy⟩⟩
  refine ⟨F, fn, rows, ?_⟩
  intro k y ky
  obtain ⟨_, x, kx, xy⟩ := (rows k.val y).mp ky
  exact graph.1.2 x y (value k) xy (read k x kx)

private theorem sharp_relative_prefix_range_cofinal_l {δ F V Y : M.Domain}
    (limit : M.IsLimitOrdinal δ) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F δ Y) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) V F)
    (ord : ∀ {k y}, Rd_entry_d k y F → M.IsOrdinal y)
    (moves : ∀ {k l y z}, M.mem k l → Rd_entry_d k y F → Rd_entry_d l z F → M.mem y z) :
    ∃ α, M.IsCofinalSubset V α := by
  obtain ⟨α, union⟩ := KP.exists_union (ZF.modelsKP Z) V
  have sub : M.MemberSubset V α := by
    intro y hy
    obtain ⟨k, ky⟩ := (range y).mp hy
    obtain ⟨l, hl, kl⟩ := limit.2.2 k (fn.input_mem_of_pairMember ky)
    obtain ⟨z, _, lz⟩ := fn.2.2 l hl
    exact (union y).mpr ⟨z, (range z).mpr ⟨l, lz⟩, moves kl ky lz⟩
  have ordinal : M.IsOrdinal α := Structure.IsOrdinal.of_union (ZF.modelsKP Z) union (fun y hy => by
    obtain ⟨_, ky⟩ := (range y).mp hy
    exact ord ky)
  refine ⟨α, ⟨ordinal, ?_, ?_⟩, sub, union⟩
  · obtain ⟨k, hk⟩ := limit.2.1
    obtain ⟨y, _, ky⟩ := fn.2.2 k hk
    exact ⟨y, sub y ((range y).mpr ⟨k, ky⟩)⟩
  · intro a ha
    obtain ⟨y, hy, ay⟩ := (union a).mp ha
    exact ⟨y, sub y hy, ay⟩

/-- 复合图的初段值域严格共尾于它的并。若指标重编号的像向下封闭，
    截口内的全类坐标恰是源坐标的逆坍塌像。 -/
theoremₛ sharp_relative_ordinal_graph_cut_l
    {η δ X H Y E G : M.Domain} (prefixLimit : M.IsLimitOrdinal δ) (sub : M.MemberSubset δ η)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E η H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E η) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y)
    (graphOrder : ∀ {x w y z : M.Domain}, M.mem x H → M.mem w H →
      Rd_entry_d x y G → Rd_entry_d w z G → M.mem x w → M.mem y z)
    {θ : P.Domain} (indexExt : Extensional P) (indexOrd : P.IsOrdinal θ)
    (index : {k // M.mem k δ} → {j // P.mem j θ})
    (initial : ∀ (k : {k // M.mem k δ}) (j : {j // P.mem j θ}),
      P.mem j.val (index k).val → ∃ l, index l = j)
    (g : {j // P.mem j θ} → M.Domain) (ords : ∀ j, M.IsOrdinal (g j))
    (ordered : ∀ j l, P.mem j.val l.val → M.mem (g j) (g l))
    (read : ∀ (k : {k // M.mem k δ}) x, Rd_entry_d k.val x E → Rd_entry_d x (g (index k)) G) :
    ∃ α, M.IsLimitOrdinal α ∧
      (∀ a, M.mem a α → ∃ y x, M.mem y α ∧ M.mem a y ∧ M.mem x H ∧ Rd_entry_d x y G) ∧
      ∀ y, M.mem y α → ((∃ x, M.mem x H ∧ Rd_entry_d x y G) ↔ ∃ j, g j = y) := by
  let en := enum.1.1
  obtain ⟨F, fn, rows, readF⟩ :=
    sharp_relative_prefix_composite_l Z sub en graph (g ∘ index) read
  have advances {k l x w y z : M.Domain} (kl : M.mem k l)
      (kx : Rd_entry_d k x E) (lw : Rd_entry_d l w E)
      (xy : Rd_entry_d x y G) (wz : Rd_entry_d w z G) : M.mem y z :=
    graphOrder (en.output_mem_of_pairMember kx) (en.output_mem_of_pairMember lw) xy wz
      (inc.2 k (en.input_mem_of_pairMember kx) l (en.input_mem_of_pairMember lw) kl x w kx lw)
  have ordinal {k y : M.Domain} (ky : Rd_entry_d k y F) : M.IsOrdinal y := by
    let a : {k // M.mem k δ} := ⟨k, fn.input_mem_of_pairMember ky⟩
    exact (readF a y ky).symm ▸ ords (index a)
  have increasing {k l y z : M.Domain} (kl : M.mem k l)
      (ky : Rd_entry_d k y F) (lz : Rd_entry_d l z F) : M.mem y z := by
    obtain ⟨_, x, kx, xy⟩ := (rows k y).mp ky
    obtain ⟨_, w, lw, wz⟩ := (rows l z).mp lz
    exact advances kl kx lw xy wz
  obtainₛ V, range := ⟪ranₛ(F)⟫
  obtain ⟨α, cofinal⟩ := sharp_relative_prefix_range_cofinal_l Z prefixLimit fn range
    (fun {_ _} ky => ordinal ky) (fun {_ _ _ _} kl ky lz => increasing kl ky lz)
  refine ⟨α, cofinal.1, ?_, ?_⟩
  · intro a ha
    obtain ⟨y, hy, ay⟩ := (cofinal.2.2 a).mp ha
    obtain ⟨k, ky⟩ := (range y).mp hy
    obtain ⟨_, x, kx, xy⟩ := (rows k y).mp ky
    exact ⟨y, x, cofinal.2.1 y hy, ay, en.output_mem_of_pairMember kx, xy⟩
  · intro y below
    obtain ⟨z, hz, yz⟩ := (cofinal.2.2 y).mp below
    obtain ⟨l, lz⟩ := (range z).mp hz
    obtain ⟨hl, w, lw, wz⟩ := (rows l z).mp lz
    constructor
    · rintro ⟨x, hx, xy⟩
      obtain ⟨k, kη, kx⟩ := enum.2 x hx
      have kδ : M.mem k δ := by
        rcases inc.1.1.1.compare_eq_l Z.1 kη (en.input_mem_of_pairMember lw) with eq | kl | lk
        · exact eq.symm ▸ hl
        · exact prefixLimit.1.transitive l hl k kl
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) z ((ordinal lz).transitive y yz z (advances lk lw kx wz xy))).elim
      let a : {k // M.mem k δ} := ⟨k, kδ⟩
      exact ⟨index a, (readF a y ((rows k y).mpr ⟨kδ, x, kx, xy⟩)).symm⟩
    · rintro ⟨j, rfl⟩
      let a : {k // M.mem k δ} := ⟨l, hl⟩
      have zRead : z = g (index a) := readF a z lz
      have gj : M.mem (g j) (g (index a)) :=
        Eq.mp (congrArg (M.mem (g j)) zRead) yz
      have before : P.mem j.val (index a).val := by
        rcases indexOrd.compare_eq_l indexExt j.property (index a).property with eq | lt | gt
        · have same : j = index a := Subtype.ext eq
          rw [same] at gj
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) (g (index a)) gj).elim
        · exact lt
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) (g j)
            ((ords j).transitive (g (index a)) (ordered (index a) j gt) (g j) gj)).elim
      obtain ⟨b, hb⟩ := initial a j before
      obtain ⟨x, hx, bx⟩ := en.2.2 b.val (sub b.val b.property)
      exact ⟨x, hx, hb ▸ read b x bx⟩

end

variable {M P : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)

/-- 源枚举与全类坐标逐行相容时，内部复合图供给有限阶段所需的有界窗口。 -/
theoremₛ SharpFiniteCodeHistory_d.class_step_of_enumerated_ordinal_graph_l
    {𝒞 : OrderedPairConvention} (IP : 𝒞.Interpretation P)
    (wf : WellFounded M.mem)
    {ω zero A₀ length C Xs Bs Hs F s t A κ c X R B H Y G η δ E : M.Domain}
    (history : SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ length C Xs Bs Hs F)
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero)
    (next : M.SuccessorOf t s) (tIn : M.mem t length) (prior : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F)
    (sourceRow : Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs s c X B H)
    (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (localInd : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    {nx : Nonempty {x // M.mem x X}} (hAX : M.mem A X)
    (extX : Extensional (rt_model_l X nx))
    (W : N.Models ZF) (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    {A' : N.Domain} (name : i A' = A)
    (e : (rt_model_l X nx).Domain → (ja_model_l W A').Domain)
    (elem : Pe_d (M := rt_model_l X nx) (N := ja_model_l W A') e)
    (nameE : (e ⟨A, hAX⟩).val = A')
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y)
    (reads : ∀ x : (rt_model_l X nx).Domain, M.mem x.val H → Rd_entry_d x.val (i (e x).val) G)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E η H)
    (enumInc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E η)
    (prefixLimit : M.IsLimitOrdinal δ) (sub : M.MemberSubset δ η)
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models KP)
    (index : {k // M.mem k δ} → {j // P.mem j θ})
    (initial : ∀ (k : {k // M.mem k δ}) (j : {j // P.mem j θ}),
      P.mem j.val (index k).val → ∃ l, index l = j)
    {β : Type u} :
    let L := ja_model_l Z A
    let named : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw (history.real_row prior)⟩
    ∀ (base : β → L.Domain) (g : {x // P.mem x θ} → L.Domain),
      SharpRelativeIndiscernibles_d (M := P) (N := L) named base g →
      (∀ x : L.Domain, ∃ u : Wt_term_m (β ⊕ {x // P.mem x θ}) (St_label_m IP ωP T),
        St_term_native_d IP (Sum.elim base g) named u x) →
      (∀ x, M.IsOrdinal (g x).val) →
      (∀ x y, P.mem x.val y.val → M.mem (g x).val (g y).val) →
      (∀ x, M.IsOrdinal x → ∃ y, M.mem x (g y).val) →
      (∃ b, base b = named) →
      (∀ x : L.Domain, x.val = ω ∨ M.mem x.val ω → ∃ b, base b = x) →
      (∀ (k : {k // M.mem k δ}) x, Rd_entry_d k.val x E → Rd_entry_d x (g (index k)).val G) →
      ∃ (D : M.Domain) (j : L.Domain → L.Domain) (γ : L.Domain)
        (h : {x // P.mem x θ} → {x // P.mem x θ}),
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F ∧ Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D ∧
        Pe_d (M := L) (N := L) j ∧ M.IsOrdinal γ.val ∧ M.mem ω γ.val ∧
        M.mem γ.val (j γ).val ∧ (∀ x : L.Domain, M.mem x.val γ.val → j x = x) ∧
        j named = named ∧
        (∀ x, P.SuccessorOf (h x).val x.val ∧ j (g x) = g (h x)) ∧
        ∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed →
          ∃ len q l Q r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l Q r ∧
            Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
            ∀ (u : Fin n → {x // P.mem x θ}), (∀ a b, a < b → P.mem (u a).val (u b).val) →
              let pred (y : L.Domain) := M.mem y.val A
              let ρ : Env L n := ⟨g ∘ u, fun _ => named⟩
              (M.mem bit D ↔ lp_expanded_satisfies_l pred ρ p) ∧
              (M.mem bit D ↔ lp_expanded_satisfies_l pred (image_env_l j ρ) p) := by
  dsimp only
  intro base g ind covers ords ordered cofinalG containsA containsNat read
  have graphOrder {x w y z : M.Domain} (hx : M.mem x H) (hwH : M.mem w H)
      (xy : Rd_entry_d x y G) (wz : Rd_entry_d w z G) (xw : M.mem x w) : M.mem y z := by
    let S := rt_model_l X nx
    let a : S.Domain := ⟨x, graph.input_mem_of_pairMember xy⟩
    let b : S.Domain := ⟨w, graph.input_mem_of_pairMember wz⟩
    let ρ : Env S 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    have sourceTruth : Formula.satisfies ρ φ :=
      (Formula.satisfies_mem_iff ρ .newest (.bound 1)).mpr xw
    have moved : N.mem (e a).val (e b).val :=
      (Formula.satisfies_mem_iff (image_env_l e ρ) .newest (.bound 1)).mp
        ((elem φ ⟨rfl, rfl⟩ ρ).mp sourceTruth)
    have image := (KP.kp_mem_image_l i inj full).mpr moved
    have ay : i (e a).val = y := graph.1.2 x _ _ (reads a hx) xy
    have bz : i (e b).val = z := graph.1.2 w _ _ (reads b hwH) wz
    exact ay ▸ bz ▸ image
  obtain ⟨α, bound, cofinalGraph, agree⟩ :=
    sharp_relative_ordinal_graph_cut_l Z prefixLimit sub enum enumInc graph
      (fun {_ _ _ _} hx hwH xy wz xw => graphOrder hx hwH xy wz xw) indexKP.1 limit.1 index initial
      (fun j => (g j).val) ords ordered read
  exact history.class_step_of_ordinal_graph_l Z IP wf hw empty next tIn prior sourceRow ord source localInd
    hBX hHκ hAX extX W i inj full cofinal name e elem nameE graph reads bound cofinalGraph
    (ωP := ωP) (T := T) limit indexKP base g ind covers ords ordered cofinalG containsA containsNat agree

end YesMetaZFC.SetTheory.InnerModel
