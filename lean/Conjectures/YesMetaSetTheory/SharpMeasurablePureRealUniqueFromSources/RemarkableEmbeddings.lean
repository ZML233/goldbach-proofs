import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailCoordinates

/-! # Devlin 的尾块搬运

混合壳的逆坍缩固定较小坐标下方的整个初段。先移动最右的尾坐标，
再向左合成，可以搬运整段尾块并逐点固定原首坐标以下的元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M N : Structure.{u}}

/-- 逐坐标初等嵌入保留原坐标下方的全部元素及目标坐标之后的指定点。 -/
def SharpTailMoves_d (P : N.Domain → Prop) : Prop :=
  ∀ a b, P a → P b → N.mem a b →
    ∃ e : N.Domain → N.Domain, Pe_d e ∧ e a = b ∧
      (∀ x, N.mem x a → e x = x) ∧
      ∀ y, P y → N.mem b y → e y = y

/-- 从右到左合成逐坐标嵌入。首坐标下方的全部元素由同一个合成固定。 -/
theoremₛ SharpTailMoves_d.move_block_l {P : N.Domain → Prop} (moves : SharpTailMoves_d P)
    {n : Nat} (a b : Fin (n + 1) → N.Domain)
    (ha : ∀ i, P (a i)) (hb : ∀ i, P (b i))
    (ia : ∀ i k : Fin (n + 1), i.val < k.val → N.mem (a i) (a k))
    (ib : ∀ i k : Fin (n + 1), i.val < k.val → N.mem (b i) (b k))
    (ab : ∀ i, N.mem (a i) (b i)) (tr : ∀ i, N.TransitiveSet (a i)) :
    ∃ e : N.Domain → N.Domain, Pe_d e ∧ (∀ i, e (a i) = b i) ∧
      ∀ x, N.mem x (a 0) → e x = x := by
  let coord (k : Nat) (i : Fin (n + 1)) := if i.val < k then a i else b i
  have lift (p : Fin (n + 1)) (x : N.Domain) (hx : N.mem x (a 0)) : N.mem x (a p) := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le p.val) with eq | pos
    · have same : p = 0 := Fin.ext eq.symm
      exact same.symm ▸ hx
    · exact tr p (a 0) (ia 0 p pos) x hx
  have build (k : Nat) (hk : k ≤ n + 1) :
      ∃ e : N.Domain → N.Domain, Pe_d e ∧ (∀ i, e (coord k i) = b i) ∧
        ∀ x, N.mem x (a 0) → e x = x := by
    induction k with
    | zero =>
      refine ⟨id, fun φ closed ρ => Formula.closed_env_l φ closed rfl, ?_, fun _ _ => rfl⟩
      intro i
      simp only [coord, Nat.not_lt_zero, if_false, id_eq]
    | succ k ih =>
      have less : k < n + 1 := Nat.lt_of_succ_le hk
      let p : Fin (n + 1) := ⟨k, less⟩
      obtain_dep ⟨e, elem, action, fixed⟩ := ih (Nat.le_of_lt less)
      obtain_dep ⟨f, el, move, low, late⟩ := moves (a p) (b p) (ha p) (hb p) (ab p)
      have step (i : Fin (n + 1)) : f (coord (k + 1) i) = coord k i := by
        change f (if i.val < k + 1 then a i else b i) = (if i.val < k then a i else b i)
        rcases Nat.lt_trichotomy i.val k with before | equal | after
        · rw [ite_eq_left (Nat.lt_trans before (Nat.lt_succ_self k)), ite_eq_left before]
          exact low (a i) (ia i p before)
        · have same : i = p := Fin.ext equal
          rw [same, ite_eq_left (show p.val < k + 1 from Nat.lt_succ_self k),
            ite_eq_right (show ¬ p.val < k from Nat.lt_irrefl k)]
          exact move
        · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_of_lt after)),
            ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt after))]
          exact late (b i) (hb i) (ib p i after)
      refine ⟨fun x => e (f x), fun φ closed ρ =>
        (el φ closed ρ).trans (elem φ closed (image_env_l f ρ)), ?_, ?_⟩
      · intro i
        exact (congrArg e (step i)).trans (action i)
      · intro x hx
        exact (congrArg e (low x (lift p x hx))).trans (fixed x hx)
  obtain_dep ⟨e, elem, action, fixed⟩ := build (n + 1) (Nat.le_refl _)
  exact ⟨e, elem, fun i => by simpa only [coord, ite_eq_left i.isLt] using action i, fixed⟩

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 重读实际尾历史的最小坐标。混合壳的移动作用于原图值域，
    因而可以在原公式实数所用的同一坐标集上搬运项值。 -/
theoremₛ sharp_tail_history_moves_l (ZC : M.Models ZFC)
    {ω κ θ U F c R b E H : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e) (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U F)
    (large : ∀ i V, Rd_entry_d i V F →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V)
    (bC : M.mem b C) (empty : ∀ x, ¬ M.mem x b)
    (read : ∀ i x, Rd_entry_d i x E ↔
      M.mem i θ ∧ Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
        ω c C b γ.val F i x)
    (range : ∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) :
    (∀ x, M.mem x H → M.IsOrdinal x) ∧
      SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) := by
  let Z := ZFC.models_zf_l ZC
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let Stage := {i : M.Domain // M.mem i θ}
  let earlier (i j : Stage) := M.mem i.val j.val
  have rows (i : Stage) : ∃ V, Rd_entry_d i.val V F :=
    (history.sequence.2.2 i.val).mp i.property
  obtain_dep ⟨V, readV⟩ := Classical.axiomOfChoice rows
  have root (i : Stage) : M.MemberSubset (V i) U :=
    fun x hx => ((history.read i.val (V i) (readV i) x).mp hx).1
  have tails (i : Stage) : M.MemberSubset (V i) C := fun x hx =>
    (height x (base x (root i x hx)).2.1).mpr (base x (root i x hx)).1
  have nested {i j : Stage} (ij : earlier i j) := history.density_l ij (readV i) (readV j)
  have d : SharpDevlinTails_d ZC hn earlier κ ω γ e V :=
    ⟨hw, card, wκ, layer, height, critical, elem, moved, fixedLower,
      fun i x hx => fixedBase x (root i x.val hx),
      fun i j ij => (nested ij).1, fun i => large i.val (V i) (readV i),
      fun i j ij x hx => ⟨(base x (root j x hx)).2, (nested ij).2 x hx⟩,
      fun a _ i => sharp_ordinal_hull_exists_l Z hw standard card.1 layer a (tails i)⟩
  obtain_dep ⟨s, ord, inc, shell, collapse⟩ := d.coordinate_uncollapses_with_shells_l ZC
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  let bottom : ((rt_model_l C hn)).Domain := ⟨b, bC⟩
  have point (i : Stage) : Sharp_history_coordinate_d I ω c C b γ.val F i.val (s i).val := by
    obtain_dep ⟨X, hull, inShell, least⟩ := shell i
    exact ⟨V i, readV i, hull.coordinate_l Z hw standard model tr bottom empty
      (s i) (ord i).1 (ord i).2 inShell least⟩
  have bind (i : Stage) (x : M.Domain) (ix : Rd_entry_d i.val x E) : (s i).val = x := by
    obtain_dep ⟨W, iW, hx⟩ := ((read i.val x).mp ix).2
    obtain_dep ⟨W', iW', hs⟩ := point i
    have same := history.sequence.2.1.2 i.val W W' iW iW'
    subst W'
    exact Sharp_hull_coordinate_d.unique_l Z hs hx
  have pick (x : M.Domain) (hx : M.mem x H) : ∃ i : Stage, (s i).val = x := by
    obtain_dep ⟨i, ix⟩ := (range x).mp hx
    let j : Stage := ⟨i, ((read i x).mp ix).1⟩
    exact ⟨j, bind j x ix⟩
  have precedes {i j : Stage} (m : M.mem (s i).val (s j).val) : earlier i j := by
    rcases history.sequence.1.compare_eq_l Z.1 i.property j.property with eq | lt | gt
    · have eq' : i = j := Subtype.ext eq
      subst j
      exact (KP.mem_irrefl_d K _ m).elim
    · exact lt
    · exact (KP.mem_irrefl_d K _ ((ord j).1.transitive _ m _ (inc j i gt))).elim
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain_dep ⟨i, rfl⟩ := pick x hx
    exact (ord i).1
  · intro a b' ha hb ab
    obtain_dep ⟨p, ap⟩ := pick a.val ha
    obtain_dep ⟨q, bq⟩ := pick b'.val hb
    have ap' : s p = a := Subtype.ext ap
    have bq' : s q = b' := Subtype.ext bq
    subst a
    subst b'
    obtain_dep ⟨_, _, _, _, j, hj, move, fix, late, _⟩ :=
      collapse p q (precedes ab)
    refine ⟨j, hj, move, fix, ?_⟩
    intro y hy qy
    obtain_dep ⟨i, eq⟩ := pick y.val hy
    have same : s i = y := Subtype.ext eq
    subst y
    exact late i (precedes qy)

end YesMetaZFC.SetTheory.InnerModel
