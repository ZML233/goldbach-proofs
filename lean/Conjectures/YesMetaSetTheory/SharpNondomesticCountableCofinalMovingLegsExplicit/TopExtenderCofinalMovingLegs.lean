import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageImages

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_moving_cofinal_read_l {ω α H}
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) H ω α) (i : M.Domain) :
    M.mem i α ↔ ∃ n k, Rd_entry_d n k H ∧ M.mem i k := by
  obtain_dep ⟨R, ran, un⟩ := cof.2.2.1.2.2
  exact (un i).trans ⟨fun ⟨k, hk, ik⟩ => by
    obtain_dep ⟨n, nk⟩ := (ran k).mp hk
    exact ⟨n, k, nk, ik⟩,
    fun ⟨n, k, nk, ik⟩ => ⟨k, (ran k).mpr ⟨n, nk⟩, ik⟩⟩

private theoremₛ nd_top_moving_later_common_l
    {ω c₀ α T Q G E C H i j}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) H ω α)
    (hi : M.mem i α) (hj : M.mem j α) :
    ∃ n k, Rd_entry_d n k H ∧ M.mem k α ∧ M.mem i k ∧ M.mem j k := by
  have later r (hr : M.mem r α) :
      ∃ n k, Rd_entry_d n k H ∧ M.mem k α ∧ M.mem r k := by
    obtain_dep ⟨n, k, nk, rk⟩ := (nd_top_moving_cofinal_read_l Z cof r).mp hr
    have seq := cof.2.1.1.1
    have hn := (seq.2.2 n).mpr ⟨k, nk⟩
    exact ⟨n, k, nk, cof.2.2.2 n hn k nk, rk⟩
  have below {r s k} (rs : Rd_entry_d r s T) (hk : M.mem k α)
      (sk : M.mem s k) : M.mem r k := by
    rcases h.tree.diagram.order.forward r s rs with eq | lt
    · exact eq.symm ▸ sk
    · exact (lim.1.mem hk).transitive s sk r lt
  rcases h.linear.chain i j hi hj with ij | ji
  · obtain_dep ⟨n, k, nk, hk, jk⟩ := later j hj
    exact ⟨n, k, nk, hk, below ij hk jk, jk⟩
  · obtain_dep ⟨n, k, nk, hk, ik⟩ := later i hi
    exact ⟨n, k, nk, hk, ik, below ji hk ik⟩

private theoremₛ nd_top_moving_two_values_l
    {ω c₀ α T Q G E C d N W P x y}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (hx : M.mem x N) (hy : M.mem y N) :
    ∃ i f u v, Rd_entry_d i f P ∧ Rd_entry_d u x f ∧ Rd_entry_d v y f := by
  obtain_dep ⟨i, f, u, hf, ux⟩ := cone.cover x hx
  obtain_dep ⟨j, g, v, hg, vy⟩ := cone.cover y hy
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  have hj := (cone.domain j).mpr ⟨g, hg⟩
  rcases h.linear.chain i j hi hj with ij | ji
  · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z ij
    have comp := cone.toIt_embedding_d.comp_l Z h.tree.diagram (fun _ hs => hs) edge hf hg
    obtain_dep ⟨u', _, u'x⟩ := (comp.2 u x).mp ux
    exact ⟨j, g, u', v, hg, u'x, vy⟩
  · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z ji
    have comp := cone.toIt_embedding_d.comp_l Z h.tree.diagram (fun _ hs => hs) edge hg hf
    obtain_dep ⟨v', _, v'y⟩ := (comp.2 v y).mp vy
    exact ⟨i, f, u, v', hf, ux, v'y⟩

private set_predicate Nd_top_moving_stage_d / nd_top_moving_stage_m
    (A B H P n i) in M :=
  ⟪∃ x y b f u v, Rd_entry_d(n, x, A) ∧ Rd_entry_d(n, y, B) ∧
    Rd_entry_d(n, b, H) ∧ b ∈ i ∧ Rd_entry_d(i, f, P) ∧
    Rd_entry_d(u, x, f) ∧ Rd_entry_d(v, y, f)⟫

/-- Two internal countable data graphs have cofinally moving common legs.
Each selected stage has a later selected stage joined by an original payload-carrying edge. -/
theoremₛ Nd_top_predicate_history_d.limit_countable_cofinal_moving_legs_l
    {ω c₀ α T Q G E C d N W P H A B}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (stageCofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) H ω α)
    (a : Fn0_d ω N A) (b : Fn0_d ω N B) :
    ∃ H₀, Fn0_d ω α H₀ ∧
      (∀ n i x y, Rd_entry_d n i H₀ → Rd_entry_d n x A → Rd_entry_d n y B →
        ∃ f u v, Rd_entry_d i f P ∧ Rd_entry_d u x f ∧ Rd_entry_d v y f) ∧
      (∀ j, M.mem j α → ∃ n i, Rd_entry_d n i H₀ ∧ M.mem j i) ∧
      ∀ n i κ p L F, Rd_entry_d n i H₀ → Rd_entry_d i κ C →
        Rd_entry_d i p E → It_payload_d p κ L F →
        ∃ m k σ μ q L' F',
          Rd_entry_d m k H₀ ∧ M.mem i k ∧ It_map_d G i k σ ∧
          Rd_entry_d k μ C ∧ Rd_entry_d k q E ∧ It_payload_d q μ L' F' ∧
          Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ := by
  let η : Env M 4 :=
    ⟨Fin.cases P (Fin.cases H (Fin.cases B (fun _ => A))), fun _ => A⟩
  let ψ : BinarySchema 4 := { code := closedₛ (nd_top_moving_stage_m
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat n i : ψ.denote η n i ↔ Nd_top_moving_stage_d A B H P n i :=
    readₛ nd_top_moving_stage_sat_l Z.1 ..
  obtain_dep ⟨H₀, fn, chosen⟩ :=
    dc_uniformize_formula_l Z ψ η h.tree.omega dc (X := α) (fun n hn => by
      obtain_dep ⟨x, hx, nx⟩ := a.2.1 n hn
      obtain_dep ⟨y, hy, ny⟩ := b.2.1 n hn
      have seq := stageCofinal.2.1.1.1
      obtain_dep ⟨β, nβ⟩ := (seq.2.2 n).mp hn
      have hβ := stageCofinal.2.2.2 n hn β nβ
      obtain_dep ⟨r, f, u, v, rf, ux, vy⟩ := nd_top_moving_two_values_l Z h cone hx hy
      have hr := (cone.domain r).mpr ⟨f, rf⟩
      obtain_dep ⟨m, i, mi, hi, ri, βi⟩ :=
        nd_top_moving_later_common_l Z h lim stageCofinal hr hβ
      obtain_dep ⟨g, ig⟩ := (cone.domain i).mp hi
      obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z
        (h.linear.forward_l h.tree.diagram.order hr hi (Or.inr ri))
      have comp := cone.toIt_embedding_d.comp_l Z h.tree.diagram (fun _ hs => hs) edge rf ig
      obtain_dep ⟨u', _, u'x⟩ := (comp.2 u x).mp ux
      obtain_dep ⟨v', _, v'y⟩ := (comp.2 v y).mp vy
      exact ⟨i, hi, (sat n i).mpr ⟨x, y, β, g, u', v', nx, ny, nβ, βi, ig, u'x, v'y⟩⟩)
  have chosenStage n i (ni : Rd_entry_d n i H₀) := (sat n i).mp (chosen n i ni)
  have cover n i x y (ni : Rd_entry_d n i H₀)
      (nx : Rd_entry_d n x A) (ny : Rd_entry_d n y B) :
      ∃ f u v, Rd_entry_d i f P ∧ Rd_entry_d u x f ∧ Rd_entry_d v y f := by
    obtain_dep ⟨x₀, y₀, β, f, u, v, nx₀, ny₀, nβ, βi, hf, ux, vy⟩ := chosenStage n i ni
    have ex := (fn0_function_l (ZF.modelsKP Z) a).1.2 n x₀ x nx₀ nx
    have ey := (fn0_function_l (ZF.modelsKP Z) b).1.2 n y₀ y ny₀ ny
    subst x₀ y₀
    exact ⟨f, u, v, hf, ux, vy⟩
  have cofinal j (hj : M.mem j α) : ∃ n i, Rd_entry_d n i H₀ ∧ M.mem j i := by
    obtain_dep ⟨n, β, nβ, jβ⟩ := (nd_top_moving_cofinal_read_l Z stageCofinal j).mp hj
    have seq := stageCofinal.2.1.1.1
    have hn := (seq.2.2 n).mpr ⟨β, nβ⟩
    obtain_dep ⟨i, hi, ni⟩ := fn.2.1 n hn
    obtain_dep ⟨x, y, β', f, u, v, nx, ny, nβ', β'i, hf, ux, vy⟩ := chosenStage n i ni
    have eq := seq.2.1.2 n β' β nβ' nβ
    subst β'
    exact ⟨n, i, ni, (lim.1.mem hi).transitive β β'i j jβ⟩
  refine_pack ⟨H₀, fn, cover, cofinal, ?_⟩
  intro n i κ p L F ni ik ip pay
  obtain_dep ⟨m, k, mk, lt⟩ := cofinal i (fn.bound_l ni).2
  have hi := (fn.bound_l ni).2
  have hk := (fn.bound_l mk).2
  obtain_dep ⟨μ, km⟩ := (h.criticals.1.2.2 k).mp hk
  obtain_dep ⟨d', Y, S, J, L', F', A', q, kd, my, target, family', trace', kq, pay', loc'⟩ :=
    h.limit_stage_owned_l Z lim km
  obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z
    (h.linear.forward_l h.tree.diagram.order hi hk (Or.inr lt))
  have images := h.limit_stage_length_measure_images_l Z lim edge ik km ip kq pay pay'
  exact ⟨m, k, σ, μ, q, L', F', mk, lt, edge, km, kq, pay', images.1, images.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
