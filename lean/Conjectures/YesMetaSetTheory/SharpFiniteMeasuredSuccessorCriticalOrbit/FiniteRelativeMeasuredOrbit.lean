import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedWindow

/-! # 原正规对角的有限临界轨道 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

namespace Sharp_relative_measured_window_m

variable {M : Structure.{u}} {Z : M.Models ZF} {ω κ U a : M.Domain}
  {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

/-- 从原集合 x 出发沿同一正规对角取有限次像。 -/
def image_iterate_l (x : M.Domain) (n : Nat) : M.Domain :=
  Nat.rec x (fun _ y => window.image y) n

/-- 命名全类中的原临界点及其在同一个自嵌入下的有限轨道。 -/
def critical_orbit_l (n : Nat) : (ja_model_l Z a).Domain :=
  Nat.rec ⟨κ, ja_member_ordinal_l Z a source.limit.1⟩ (fun _ x => window.shift x) n

/-- The ambient image of each iterate is the same ordinal as in the named class. -/
theoremₛ critical_orbit_value_l (n : Nat) :
    (window.critical_orbit_l n).val = window.image_iterate_l κ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (window.action (window.critical_orbit_l n)).trans (congrArg window.image ih)

/-- Bounded elementarity transports genuine subset inclusions between ambient sets. -/
theoremₛ subset_image_l {X Y : M.Domain} (sub : M.MemberSubset X Y) :
    M.MemberSubset (window.image X) (window.image Y) := by
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => Y), fun _ => X⟩
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  have closed : φ.FreeClosed := (Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩
  exact (Formula.satisfies_subset_iff (image_env_l window.image ρ) .newest (.bound 1)).mp
    ((window.delta φ closed (.atom ..) ρ).mp
      ((Formula.satisfies_subset_iff ρ .newest (.bound 1)).mpr sub))

private theoremₛ ordinal_image_l {x : M.Domain} (ord : M.IsOrdinal x) :
    M.IsOrdinal (window.image x) := by
  let K := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  let φ : Formula 1 1 := KP.ord0_m .newest
  exact (KP.ord0_sat_l K (image_env_l window.image ρ) .newest).mp
    ((window.delta φ (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) ρ).mp
      ((KP.ord0_sat_l K ρ .newest).mpr ord))

private theoremₛ tail_iterate_subset_l (n : Nat) :
    M.MemberSubset (window.image_iterate_l source.H n) (window.image_iterate_l source.H (n + 1)) := by
  induction n with
  | zero =>
    intro x hx
    have below := source.measure.ultra.1.1 source.H source.large x hx
    have moved := (window.member_image_l x source.H).mp hx
    change M.mem x (window.image source.H)
    simpa only [window.fixed_below x below] using moved
  | succ n ih => exact window.subset_image_l ih

/-- Every earlier ordinal of the actual critical orbit occurs in the same iterated tail set. -/
theoremₛ critical_orbit_mem_l {n k : Nat} (before : n < k) :
    M.mem (window.critical_orbit_l n).val (window.image_iterate_l source.H k) := by
  have entry (i : Nat) :
      M.mem (window.image_iterate_l κ i) (window.image_iterate_l source.H (i + 1)) := by
    induction i with
    | zero => exact window.critical_in_window
    | succ i ih => exact (window.member_image_l _ _).mp ih
  rw [window.critical_orbit_value_l]
  induction k with
  | zero => exact (Nat.not_lt_zero _ before).elim
  | succ k ih =>
    by_cases same : n = k
    · subst n
      exact entry k
    · exact window.tail_iterate_subset_l k _ (ih (by omega))

/-- The tuple order of the same critical orbit is the ordinal order in the background. -/
theoremₛ critical_orbit_increasing_l {n k : Nat} (before : n < k) :
    M.mem (window.critical_orbit_l n).val (window.critical_orbit_l k).val := by
  have ord (i : Nat) : M.IsOrdinal (window.image_iterate_l κ i) := by
    induction i with
    | zero => exact source.limit.1
    | succ i ih => exact window.ordinal_image_l ih
  have next (i : Nat) :
      M.mem (window.image_iterate_l κ i) (window.image_iterate_l κ (i + 1)) := by
    induction i with
    | zero => exact window.critical_move
    | succ i ih => exact (window.member_image_l _ _).mp ih
  rw [window.critical_orbit_value_l n, window.critical_orbit_value_l k]
  induction k with
  | zero => exact (Nat.not_lt_zero _ before).elim
  | succ k ih =>
    by_cases same : n = k
    · subst n
      exact next k
    · exact (ord (k + 1)).transitive _ (next k) _ (ih (by omega))

end Sharp_relative_measured_window_m
end YesMetaZFC.SetTheory.InnerModel
