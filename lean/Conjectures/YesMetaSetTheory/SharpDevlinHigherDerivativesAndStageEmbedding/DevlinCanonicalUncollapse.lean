import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeReadback
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinMixedUncollapse
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.RemarkableEmbeddings

/-! # 原顶部类型产生同一坐标图上的两族逆坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

private theoremₛ devlin_top_cardinal_l (Z : M.Models ZF) {ω κ θ τ χ U F W γ : M.Domain}
    (hw : M.IsOmega ω)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP Z)) τ U F)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ x ∧
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP Z)) γ x)
    (top : Rd_entry_d θ W F) (point : M.mem κ W) (length : M.IsLimitOrdinal θ) :
    M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω κ := by
  let k := ZF.modelsKP Z
  have κroot := (root κ).mp ((history.read θ W top κ).mp point).1
  have card := κroot.2.2.1.1
  obtain ⟨i, hi⟩ := length.2.1
  have θτ := (history.sequence.2.2 θ).mpr ⟨W, top⟩
  obtain ⟨V, iV⟩ := (history.sequence.2.2 i).mp (history.sequence.1.transitive θ θτ i hi)
  obtain ⟨_, A, cut, J, inj⟩ := history.edge_l hi iV top point
  obtain ⟨x, xA, _⟩ := inj.1.2.2 γ κroot.2.1
  obtain ⟨xV, xκ⟩ := (cut x).mp xA
  have xTyped := ((root x).mp ((history.read i V iV x).mp xV).1).2.2
  obtain ⟨μ, _, cf⟩ := xTyped.2
  obtain ⟨S, cofinal⟩ := cf.hasCofinalSequence
  have ox := xTyped.1.1.1
  refine ⟨card, ?_⟩
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ox with eq | lt | gt
  · exact eq.symm ▸ xκ
  · exact card.1.transitive x xκ ω lt
  · exact (KP.mem_irrefl_d k x ((hw.subset_limitOrdinal k cofinal.isLimitOrdinal) x gt)).elim

/-- Devlin V.4.2 的 Claim 1 和 Claim 2 使用同一实际导集图与坐标图。
    每行容量由原顶部条目给出，原层序数高度和成员真值模型亦在证明中构造。 -/
theoremₛ sharp_devlin_canonical_uncollapse_l (ZC : M.Models ZFC)
    {ω κ θ τ χ U F W : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (layer : Jh_value_d κ C)
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val κ →
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x.val → e x = x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ U F)
    (ord : M.IsOrdinal χ)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ.val x ∧
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x)
    (top : Rd_entry_d θ W F) (point : M.mem κ W) (length : M.IsLimitOrdinal θ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ c R T G d E H D,
      Smem_d I c C R ∧ M.IsUncountableCardinal I ω κ ∧ M.MemberSubset H C ∧
      (∀ x, M.mem x T ↔ M.mem x κ ∧ Sharp_gamma_zero_d I γ.val x) ∧ SharpTailHistory_d I θ T G ∧
      (∀ i A, Rd_entry_d i A G ↔ M.mem i θ ∧ ∃ V, Rd_entry_d i V F ∧
        ∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧
      M.mem d C ∧ (∀ x, ¬ M.mem x d) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ i y, Rd_entry_d i y E ↔ M.mem i θ ∧ Sharp_history_coordinate_d I ω c C d γ.val G i y) ∧
      (∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) ∧
      (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
      Mc_shift_d I ω c C d d H ∧ Mc_indiscernible_d I ω c C d d H ∧
      Sharp_pure_real_d I ω C R H D ∧
      (∀ i a, Rd_entry_d i a E → ∃ A X P Q c' R',
        Rd_entry_d i A G ∧ SharpOrdinalHull_d hn γ A X ∧ Mc_iso_d X C P ∧
        Smem_d I c' C R' ∧ M.IsSetBijectionFromTo I Q C X ∧ Smap_d I ω c' c' C C Q ∧
        (∀ x y, Rd_entry_d x y Q ↔ Rd_entry_d y x P) ∧ ¬ M.mem γ.val X ∧
        ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val P) ∧
          (j γ).val = a ∧ Rd_entry_d γ.val a Q ∧
          (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → j x = x) ∧
          M.IsOrdinal a ∧ M.mem γ.val a ∧ M.mem a X ∧
          (∀ x, M.mem x X → M.mem x a → M.mem x γ.val) ∧
          ∀ l B, M.mem i l → Rd_entry_d l B G →
            (∀ x, M.mem x B → Rd_entry_d x x Q ∧
              ∃ K L O, McOrdinalSection_d I X P x x K L O ∧ M.IsWellOrderType I L K x) ∧
            ∃ Y, SharpOrdinalHull_d hn γ B Y ∧ M.MemberSubset Y X ∧
              (∀ x, M.mem x Y → Rd_entry_d x x Q) ∧
              ∀ b, Rd_entry_d l b E → M.mem b Y ∧ M.mem a b ∧ Rd_entry_d b b Q) ∧
      (∀ i l a b, M.mem i l → Rd_entry_d i a E → Rd_entry_d l b E →
        ∃ B X P Q, ∃ a' b' : ((rt_model_l C hn)).Domain, Rd_entry_d l B G ∧ a'.val = a ∧ b'.val = b ∧
          SharpOrdinalHull_d hn a' B X ∧ Mc_iso_d X C P ∧
          M.IsSetBijectionFromTo I Q C X ∧ Smap_d I ω c c C C Q ∧
          (∀ x y, Rd_entry_d x y Q ↔ Rd_entry_d y x P) ∧
          ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val P) ∧
            j a' = b' ∧ Rd_entry_d a b Q ∧
            (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val a'.val → j x = x) ∧
            ∀ r z, M.mem l r → Rd_entry_d r z E → Rd_entry_d z z Q ∧
              ∃ W Y, Rd_entry_d r W G ∧ SharpOrdinalHull_d hn γ W Y ∧ M.mem z Y ∧
                M.MemberSubset Y X ∧ ∀ x, M.mem x Y → Rd_entry_d x x Q) ∧
      SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have card := devlin_top_cardinal_l Z hw history root top point length
  have cut := jh_uncountable_cardinal_height_l ZC hw card.1 card.2 layer
  have height (x : M.Domain) (hx : M.IsOrdinal x) : M.mem x C ↔ M.mem x κ :=
    ⟨fun h => (cut x).mpr ⟨h, hx⟩, fun h => ((cut x).mp h).1⟩
  obtain_dep ⟨c, R, src, readSrc⟩ := smdl_membership_l I Z (X := C) ⟨γ.val, γ.property⟩
  have model : Smem_d I c C R := ⟨src, readSrc⟩
  obtain_dep ⟨T, G, d, E, H, D, typed, restricted, read, dC, empty, bij, inc, coords,
      range, bounds, _, _, real, rows⟩ :=
    sharp_devlin_derivative_readback_l ZC hw standard model card.2 layer height γ critical
      e elem moved fixedLower fixedZero history ord root top point length
  have inside : M.MemberSubset H C := fun x hx => ((cut x).mp (bounds x hx).1).1
  have base x (hx : M.mem x T) : M.mem x κ ∧ M.IsCardinal I x :=
    let h := (typed x).mp hx
    ⟨h.1, h.2.1.1⟩
  have capacity {l B : M.Domain} (lB : Rd_entry_d l B G) : M.CardinalLessOrEqual I κ B := by
    obtain ⟨hl, V, lV, bCut⟩ := (read l B).mp lB
    obtain ⟨A, J, aCut, bijA, _⟩ :=
      SharpTailHistory_d.derivative_prefix_l I Z history root hl lV top κ point
    have same := Z.1.eq_of_same_members A B (fun x => (aCut x).trans (bCut x).symm)
    exact ⟨J, same ▸ bijA.1⟩
  have mixed (i l a b : M.Domain) (il : M.mem i l) (ia : Rd_entry_d i a E) (lb : Rd_entry_d l b E) :
      ∃ B X P Q, ∃ a' b' : ((rt_model_l C hn)).Domain, Rd_entry_d l B G ∧ a'.val = a ∧ b'.val = b ∧
        SharpOrdinalHull_d hn a' B X ∧ Mc_iso_d X C P ∧
        M.IsSetBijectionFromTo I Q C X ∧ Smap_d I ω c c C C Q ∧
        (∀ x y, Rd_entry_d x y Q ↔ Rd_entry_d y x P) ∧
        ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val P) ∧
          j a' = b' ∧ Rd_entry_d a b Q ∧
          (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val a'.val → j x = x) ∧
          ∀ r z, M.mem l r → Rd_entry_d r z E → Rd_entry_d z z Q ∧
            ∃ W Y, Rd_entry_d r W G ∧ SharpOrdinalHull_d hn γ W Y ∧ M.mem z Y ∧
              M.MemberSubset Y X ∧ ∀ x, M.mem x Y → Rd_entry_d x x Q := by
    obtain_dep ⟨_, _, _, P₀, Q₀, _, _, _, iso₀, _, _, _, reverse₀, _, j₀, elementary₀,
        graph₀, image, _, oa, γa, _, _, _, later₀⟩ := rows i a ia
    obtain_dep ⟨B, lB, Y, _, _, _, _, child, _, _, _, _, _, _, _, _, _, _, _, ob, _, bY,
        _, leastB, _⟩ := rows l b lb
    obtain_dep ⟨tails, _, _, _, _, points⟩ := later₀ l B il lB
    let b' : ((rt_model_l C hn)).Domain := ⟨b, child.subset b bY⟩
    have fixDiag (x : ((rt_model_l C hn)).Domain) (hx : Rd_entry_d x.val x.val Q₀) : j₀ x = x :=
      Subtype.ext (iso₀.injective _ _ _ (graph₀ x) ((reverse₀ _ _).mp hx))
    obtain ⟨_, ab, bb⟩ := points b lb
    have ordered : M.mem (j₀ γ).val b'.val := image.symm ▸ ab
    obtain_dep ⟨X, P, Q, shell, iso, bijQ, map, reverse, j, elementary, graph,
        move, edge, lower, later⟩ := SharpTailHistory_d.devlin_mixed_uncollapse_l ZC
      hw standard model card.1 card.2 layer restricted base lB (capacity lB)
      elementary₀ child (image.symm ▸ oa) ob (image.symm ▸ γa) ordered
      (fixDiag b' bb) (fun x hx => fixDiag x (tails x.val hx).1) bY leastB
    refine ⟨B, X, P, Q, j₀ γ, b', lB, image, rfl, shell, iso, bijQ, map, reverse,
      j, elementary, graph, move, image ▸ edge, lower, ?_⟩
    intro r z lr rz
    have hr := ((coords r z).mp rz).1
    obtain ⟨W, rW⟩ := (restricted.sequence.2.2 r).mp hr
    have ir := (length.1.mem hr).transitive l lr i il
    obtain_dep ⟨_, J, lateShell, _, _, latePoint⟩ := later₀ r W ir rW
    obtain ⟨includes, fixed⟩ := later r W lr rW J lateShell
    have zJ := (latePoint z rz).1
    exact ⟨fixed z zJ, W, J, rW, lateShell, zJ, includes, fixed⟩
  have precedes {i l a b : M.Domain} (ia : Rd_entry_d i a E) (lb : Rd_entry_d l b E)
      (ab : M.mem a b) : M.mem i l := by
    have hi := ((coords i a).mp ia).1
    have hl := ((coords l b).mp lb).1
    rcases length.1.compare_eq_l Z.1 hi hl with eq | il | li
    · subst l
      have same := inc.1.1.2.1.2 i a b ia lb
      exact (KP.mem_irrefl_d k a (same.symm ▸ ab)).elim
    · exact il
    · have ba := inc.2 l hl i hi li b a lb ia
      exact (KP.mem_irrefl_d k a ((inc.1.2 i hi a ia).transitive b ba a ab)).elim
  have hOrd (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := card.1.1.mem (bounds x hx).1
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  have shifts : Mc_shift_d I ω c C d d H := by
    intro a b ha hb ab
    obtain ⟨i, ia⟩ := (range a).mp ha
    obtain ⟨l, lb⟩ := (range b).mp hb
    obtain_dep ⟨_, _, _, Q, _, _, _, av, _, _, _, _, map, reverse, _, _, graph,
      _, edge, lower, later⟩ := mixed i l a b (precedes ia lb ab) ia lb
    have low (x : M.Domain) (hx : M.mem x a) : Rd_entry_d x x Q := by
      let v : ((rt_model_l C hn)).Domain := ⟨x, tr a (inside a ha) x hx⟩
      have hit := graph v
      have fixed := lower v (av.symm ▸ hx)
      rw [fixed] at hit
      exact (reverse _ _).mpr hit
    have da := (hOrd a ha).empty_mem_of_nonempty k ⟨γ.val, (bounds a ha).2⟩ empty
    refine ⟨Q, map, edge, low d da, fun x hx => (empty x hx).elim, ?_⟩
    intro z hz outside
    rcases outside with za | bz
    · exact low z za
    · obtain ⟨r, rz⟩ := (range z).mp hz
      exact (later r z (precedes lb rz bz) rz).1
  have ind := Mc_shift_d.indiscernible_l Z hw model inside hOrd shifts
  have moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) := by
    intro a b ha hb ab
    obtain ⟨i, ia⟩ := (range a.val).mp ha
    obtain ⟨l, lb⟩ := (range b.val).mp hb
    obtain_dep ⟨_, _, _, _, a', b', _, av, bv, _, iso, _, _, reverse, j, elementary,
        graph, move, _, low, later⟩ := mixed i l a.val b.val (precedes ia lb ab) ia lb
    have sameA : a' = a := Subtype.ext av
    have sameB : b' = b := Subtype.ext bv
    rw [sameA, sameB] at move
    rw [sameA] at low
    refine ⟨j, elementary, move, low, ?_⟩
    intro y hy by'
    obtain ⟨r, ry⟩ := (range y.val).mp hy
    have diag := (later r y.val (precedes lb ry by') ry).1
    exact Subtype.ext (iso.injective _ _ _ (graph y) ((reverse _ _).mp diag))
  refine ⟨c, R, T, G, d, E, H, D, model, card, inside, typed, restricted, read,
    dC, empty, bij, inc, coords, range, bounds, shifts, ind, real, ?_, mixed, moves⟩
  intro i a ia
  obtain_dep ⟨A, iA, X, P, Q, c', R', shell, iso, model', bijQ, map, reverse, absent,
    j, elementary, graph, image, low, oa, high, aX, edge, least, later⟩ := rows i a ia
  exact ⟨A, X, P, Q, c', R', iA, shell, iso, model', bijQ, map, reverse, absent,
    j, elementary, graph, image, edge, low, oa, high, aX, least, later⟩

end YesMetaZFC.SetTheory.InnerModel
