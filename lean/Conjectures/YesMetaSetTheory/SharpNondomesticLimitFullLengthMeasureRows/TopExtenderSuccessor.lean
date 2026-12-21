import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # non-domestic 见证沿实际顶扩张子后继的搬运

Stacking mice §0 的两个无界性条件分别在被动截段和整个主动层中解释。
强性公式的参数依次为候选基数与截段高度。Woodin 性固定使用库中的公式。
把每个无界性条件整体编码后再使用初等性，因而目标中的下界可在嵌入像之外。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

private def nd_cut_env {N : Structure.{u}} (κ : N.Domain) : Env N 1 :=
  ⟨fun _ => κ, fun _ => κ⟩

private def nd_cardinal_env {N : Structure.{u}} (κ β : N.Domain) : Env N 2 :=
  ⟨Fin.cases β (fun _ => κ), fun _ => κ⟩

private def nd_cardinal_slots : Fin 2 → Fin 3 :=
  Fin.cases 0 (fun _ => 2)

/-- 在同一截段高度以下，任意较低的模型元素都有更大的候选基数。 -/
def Nd_cardinals_cofinal_d {N : Structure.{u}} (φ : Formula 1 2) (κ : N.Domain) : Prop :=
  ∀ α, N.mem α κ → ∃ β, N.mem β κ ∧ N.mem α β ∧
    Formula.satisfies (nd_cardinal_env κ β) φ

private def nd_cardinals_cofinal_m (φ : Formula 1 2) : Formula 1 1 :=
  Formula.forallMem .newest
    (Formula.existsMem (.bound 1)
      (.conj (.mem (.bound 1) .newest) (φ.rename nd_cardinal_slots)))

private theorem nd_cardinals_cofinal_closed_l {φ : Formula 1 2} (hφ : φ.FreeClosed) :
    (nd_cardinals_cofinal_m φ).FreeClosed := by
  have body : (φ.rename nd_cardinal_slots).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun i => .bound (nd_cardinal_slots i)) (fun _ => rfl) φ).mpr hφ
  simp -implicitDefEqProofs [nd_cardinals_cofinal_m, Formula.forallMem, Formula.existsMem,
    Definitional.Formula.FreeClosed, body]

private theorem nd_cardinal_reindex_l {N : Structure.{u}} (κ α β : N.Domain) :
    Env.reindex (((nd_cut_env κ).push α).push β) nd_cardinal_slots = nd_cardinal_env κ β := by
  have same : (Env.reindex (((nd_cut_env κ).push α).push β) nd_cardinal_slots).bound =
      (nd_cardinal_env κ β).bound := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact congrArg (fun bound => (⟨bound, fun _ => κ⟩ : Env N 2)) same

private theorem nd_cardinals_cofinal_sat_l {N : Structure.{u}} (φ : Formula 1 2) (κ : N.Domain) :
    Formula.satisfies (nd_cut_env κ) (nd_cardinals_cofinal_m φ) ↔ Nd_cardinals_cofinal_d φ κ := by
  simp only [nd_cardinals_cofinal_m, Nd_cardinals_cofinal_d, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_rename, nd_cardinal_reindex_l] <;> rfl

noncomputable def nd_woodin_m : Formula 1 2 :=
  woodin_m (𝒞 := kpair_convention_l) .newest

private theorem nd_woodin_closed_l : nd_woodin_m.FreeClosed :=
  woodin_closed_l .newest rfl

/-- Woodin 性在整个阶段的隶属结构中读取。 -/
theoremₛ nd_woodin_cofinal_l {N : Structure.{u}} (J : kpair_convention_l.Interpretation N)
    (hE : Extensional N) (κ : N.Domain) :
    Nd_cardinals_cofinal_d nd_woodin_m κ ↔
      ∀ α, N.mem α κ → ∃ β, N.mem β κ ∧ N.mem α β ∧ Woodin_d J β := by
  simp only [Nd_cardinals_cofinal_d, nd_woodin_m, woodin_sat_l J hE, nd_cardinal_env] <;> rfl

variable (Z : M.Models ZF)

private theoremₛ nd_cardinals_cofinal_map_l {ω c d X R Y S j κ κ'}
    (hω : M.IsOmega ω) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (image : Rd_entry_d κ κ' j)
    (hκX : M.mem κ X) (hκ'Y : M.mem κ' Y) {φ : Formula 1 2} (hφ : φ.FreeClosed) :
    Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.2.1) φ ⟨κ, hκX⟩ ↔
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.2.1) φ ⟨κ', hκ'Y⟩ := by
  have trans := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my map (nd_cardinals_cofinal_m φ)
    (nd_cardinals_cofinal_closed_l hφ) (nd_cut_env ⟨κ, hκX⟩) (nd_cut_env ⟨κ', hκ'Y⟩)
    (fun _ => image)
  exact (nd_cardinals_cofinal_sat_l φ _).symm.trans
    (trans.trans (nd_cardinals_cofinal_sat_l φ _))

/-- 同一张实际塌缩超幂图计算临界点像、支撑界，并把两个无界性条件传入后继。 -/
theoremₛ It_ultra_d.nondomestic_successor_l {ω κ K L X R F c d Y S j}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (atoms : Ea_atoms_d ω κ L F)
    (normal : En_source_d ω κ L X F) (principal : Ep_positive_d ω κ X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L) (hκL : M.mem κ L)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    {strongAtCut : Formula 1 2} (hStrong : strongAtCut.FreeClosed)
    (strong : Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1)
      strongAtCut ⟨κ, source.cardinal_mem⟩)
    (woodin : Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1)
      nd_woodin_m ⟨κ, source.cardinal_mem⟩) :
    ∃ (κ' : M.Domain) (hκ'Y : M.mem κ' Y),
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ' ∧ M.mem κ κ' ∧
        Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.1.2.1)
          strongAtCut ⟨κ', hκ'Y⟩ ∧
        Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.1.2.1)
          nd_woodin_m ⟨κ', hκ'Y⟩ := by
  have map := ultra.elementary_l Z mx.1 my.1
  obtain_dep ⟨κ', hκ'Y, image⟩ := map.1.1.2.2 κ source.cardinal_mem
  have critical := It_ultra_d.critical_source_l Z source family coherent atoms normal hκ hL
    principal hκL mx my ultra image
  have support := It_ultra_d.support_l Z source family coherent atoms normal hκ hL mx my ultra image
  have preserve {φ : Formula 1 2} (hφ : φ.FreeClosed) :=
    nd_cardinals_cofinal_map_l Z source.omega mx.1 my.1 map image source.cardinal_mem hκ'Y hφ
  exact ⟨κ', hκ'Y, critical, support κ hκL, (preserve hStrong).mp strong,
    (preserve nd_woodin_closed_l).mp woodin⟩

/-- 从枝锥的实际图取两条腿。后继的临界点像在两条腿上汇合，
无界性则由同一个后继阶段的规范极限腿传到汇合后的截点。 -/
theoremₛ It_cone_d.nondomestic_top_edge_l {ω κ K L X R F c d Y S σ B Q G n N W P i k}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (atoms : Ea_atoms_d ω κ L F)
    (normal : En_source_d ω κ L X F) (principal : Ep_positive_d ω κ X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L) (hκL : M.mem κ L)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d σ)
    {strongAtCut : Formula 1 2} (hStrong : strongAtCut.FreeClosed)
    (strong : Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1)
      strongAtCut ⟨κ, source.cardinal_mem⟩)
    (woodin : Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1)
      nd_woodin_m ⟨κ, source.cardinal_mem⟩)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G n N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N W)
    (tn : M.TransitiveSet N) (hi : M.mem i B) (hk : M.mem k B)
    (hd : Rd_entry_d k d Q) (edge : It_map_d G i k σ) :
    ∃ (f g κ' ν : M.Domain) (hν : M.mem ν N),
      Rd_entry_d i f P ∧ Rd_entry_d k g P ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X σ κ κ' ∧ M.mem κ κ' ∧
        Rd_entry_d κ' ν g ∧ Rd_entry_d κ ν f ∧ M.IsOrdinal ν ∧
        Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1)
          strongAtCut ⟨ν, hν⟩ ∧
        Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1)
          nd_woodin_m ⟨ν, hν⟩ := by
  obtain_dep ⟨κ', hκ'Y, critical, moved, strong', woodin'⟩ :=
    It_ultra_d.nondomestic_successor_l Z source family coherent atoms normal principal
      hκ hL hκL mx my ultra hStrong strong woodin
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  obtain_dep ⟨g, hg⟩ := (cone.domain k).mp hk
  have leg := cone.elementary k g d Y S hg hd my.1
  obtain_dep ⟨ν, hν, image⟩ := leg.1.1.2.2 κ' hκ'Y
  have agrees := cone.commute i k σ f g edge hf hg κ κ' ν critical.image image
  have ord := leg.ordinal_l Z source.omega (ultra.transitive_l Z my.1) tn my mn
    image critical.ordinal_image
  have preserve {φ : Formula 1 2} (hφ : φ.FreeClosed) :=
    nd_cardinals_cofinal_map_l Z source.omega my.1 mn.1 leg image hκ'Y hν hφ
  exact ⟨f, g, κ', ν, hν, hf, hg, critical, moved, image, agrees, ord,
    (preserve hStrong).mp strong', (preserve nd_woodin_closed_l).mp woodin'⟩

end YesMetaZFC.SetTheory.LargeCardinal
