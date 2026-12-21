import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullCoordinateTail
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullFixedLayer

/-! # 最小可移动坐标层中的壳共尾性

假定一个壳序数界住坐标。从该界唯一确定更早 Jensen 层，并以原正则长度
重编尾坐标。尾部逐点移动固定定义该层的全部参数，限制后仍是初等自嵌入。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- Devlin §2.16(b) 的最小层下降，采用宏观极限 Jensen 层和尾部移动假设。
    较早层上禁止的是同一长度的实际坐标及其逐点移动。 -/
theoremₛ sharp_minimal_jensen_hull_cofinal_l (Z : M.Models ZF)
    {ω α θ H E b : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal α) (layer : Jh_value_d α C) (bC : M.mem b C)
    (empty : ∀ x, ¬ M.mem x b) (HC : M.MemberSubset H C)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H))
    (minimal : ∀ β D, M.mem β α → Jh_value_d β D →
      ∀ (nd : Nonempty {x // M.mem x D}) V G, M.MemberSubset V D →
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V →
        M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ →
        ¬ SharpTailMoves_d (fun x : (rt_model_l D nd).Domain => M.mem x.val V)) :
    ∃ X, SharpOrdinalHull_d hn (⟨b, bC⟩ : ((rt_model_l C hn)).Domain) H X ∧
      SharpHullCofinal_d X H ∧ SharpTermCofinal_d hn H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let bottom : ((rt_model_l C hn)).Domain := ⟨b, bC⟩
  have trC := jh_value_transitive_l K layer
  have ord (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, ix⟩ := enum.2 x hx
    exact inc.1.2 i hi x ix
  have ne : ∃ x, M.mem x H := by
    obtain_dep ⟨i, hi⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨x, hx, _⟩ := enum.1.1.2.2 i hi
    exact ⟨x, hx⟩
  have next (x : M.Domain) (hx : M.mem x H) : ∃ y, M.mem y H ∧ M.mem x y := by
    obtain_dep ⟨i, hi, ix⟩ := enum.2 x hx
    obtain_dep ⟨j, hj, ij⟩ := reg.isLimitOrdinal.2.2 i hi
    obtain_dep ⟨y, hy, jy⟩ := enum.1.1.2.2 j hj
    exact ⟨y, hy, inc.2 i hi j hj ij x y ix jy⟩
  obtain_dep ⟨X, shell⟩ := sharp_ordinal_hull_exists_l Z hw standard lim.1 layer bottom HC
  have cofinal : SharpHullCofinal_d X H := by
    intro x hx ox
    apply Classical.byContradiction
    intro bounded
    let a : ((rt_model_l C hn)).Domain := ⟨x, shell.subset _ hx⟩
    have defined := (sharp_definable_blocks_l
      (fun y : ((rt_model_l C hn)).Domain => M.mem y.val b) (fun y : ((rt_model_l C hn)).Domain => M.mem y.val H) a).mpr
      ((shell.generated a).mp hx)
    obtain_dep ⟨n, p, φ, seeds, unique⟩ := defined
    have onlyH (i : Fin n) : M.mem (p i).val H := (seeds i).resolve_left (empty (p i).val)
    obtain_dep ⟨t, ht, above⟩ := sharp_finite_upper_l k ord ne next (fun i => (p i).val) onlyH
    obtain_dep ⟨i, _, it⟩ := enum.2 t ht
    let d : ((rt_model_l C hn)).Domain := ⟨t, HC _ ht⟩
    obtain_dep ⟨P, lower⟩ := sharp_ordinal_hull_exists_l Z hw standard lim.1 layer d (U := b)
      (fun y hy => (empty y hy).elim)
    have defLow : SharpDefinableFrom_d (fun y : ((rt_model_l C hn)).Domain => M.mem y.val d.val ∨ M.mem y.val b) a :=
      ⟨n, p, φ, fun j => Or.inl (above j), unique⟩
    have xP := (lower.generated a).mpr ((sharp_definable_blocks_l _ _ a).mp defLow)
    obtain_dep ⟨D, β, βα, hD, xd, ψ, dRead⟩ := sharp_earlier_jensen_from_parameter_l K lim layer a
    have Dp : M.mem D.val P := by
      let ρ : Env ((rt_model_l C hn)) 1 := ⟨fun _ => a, fun _ => a⟩
      obtain_dep ⟨Y, hy, witness⟩ := lower.witness ψ ρ (fun _ => xP) ⟨D, (dRead D).mpr rfl⟩
      exact (dRead Y).mp witness ▸ hy
    obtain_dep ⟨V, G, cut, bij, vi⟩ := sharp_regular_coordinate_tail_l Z reg enum inc it
    have trD := jh_value_transitive_l K hD
    have cover : M.MemberSubset V D.val := by
      intro y hy
      have yH := ((cut y).mp hy).1
      rcases KP.ordinal_trichotomy_l k (ord y yH) ox with eq | lt | gt
      · exact eq.symm ▸ xd
      · exact trD x xd y lt
      · exact (bounded ⟨y, yH, gt⟩).elim
    have tV : M.mem t V := (cut t).mpr ⟨ht, Or.inl rfl⟩
    let nd : Nonempty {y // M.mem y D.val} := ⟨⟨t, cover t tV⟩⟩
    let L := rt_model_l D.val nd
    let lift (y : L.Domain) : ((rt_model_l C hn)).Domain := ⟨y.val, trC D.val D.property y.val y.property⟩
    apply minimal β D.val βα hD nd V G cover bij vi
    intro y z hy hz yz
    obtain_dep ⟨e, elem, action, low, later⟩ := moves (lift y) (lift z) ((cut y.val).mp hy).1 ((cut z.val).mp hz).1 yz
    have fixedD : e D = D := by
      apply lower.fixed_l elem _ (fun w wb => (empty w.val wb).elim) D Dp
      intro w wt
      apply low w
      rcases ((cut y.val).mp hy).2 with eq | ty
      · change M.mem w.val y.val
        exact eq ▸ (show M.mem w.val t from wt)
      · exact (ord y.val ((cut y.val).mp hy).1).transitive t ty w.val wt
    obtain_dep ⟨j, elementary, read⟩ := sharp_fixed_layer_elementary_l trC D trD nd elem fixedD
    refine ⟨j, elementary, Subtype.ext ((read y).trans (congrArg Subtype.val action)), ?_, ?_⟩
    · intro w wy
      exact Subtype.ext ((read w).trans (congrArg Subtype.val (low (lift w) wy)))
    · intro w hw zw
      exact Subtype.ext ((read w).trans (congrArg Subtype.val (later (lift w) ((cut w.val).mp hw).1 zw)))
  exact ⟨X, shell, cofinal, (shell.term_cofinal_iff_l k empty ord ne next moves).mp cofinal⟩

end YesMetaZFC.SetTheory.InnerModel
