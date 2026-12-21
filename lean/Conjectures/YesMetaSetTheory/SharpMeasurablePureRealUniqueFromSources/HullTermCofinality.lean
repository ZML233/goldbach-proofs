import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullCoordinatesCollapse
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.RemarkableEmbeddings

/-! # Devlin §2.3 的下一坐标判据 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 每条唯一值图式的序数值都小于严格位于其参数之后的坐标。
    参数可以重复，故也覆盖壳的原始有限参数呈现。 -/
def SharpTermCofinal_d (hn : Nonempty {x // M.mem x C}) (H : M.Domain) : Prop :=
  ∀ {n : Nat} (p : Fin n → (rt_model_l C hn).Domain)
    (a x : (rt_model_l C hn).Domain) (φ : UnarySchema n),
    (∀ i, M.mem (p i).val H) → M.mem a.val H → (∀ i, M.mem (p i).val a.val) →
    M.IsOrdinal x.val → (∀ y, φ.denote ⟨p, fun _ => x⟩ y ↔ y = x) → M.mem x.val a.val

/-- 无最大元的序数集在每个标准有限元组上方仍有一点。 -/
theoremₛ sharp_finite_upper_l (k : M.Models KP) {H : M.Domain}
    (ord : ∀ x, M.mem x H → M.IsOrdinal x) (ne : ∃ x, M.mem x H)
    (next : ∀ x, M.mem x H → ∃ y, M.mem y H ∧ M.mem x y)
    {n : Nat} (p : Fin n → M.Domain) (inside : ∀ i, M.mem (p i) H) :
    ∃ a, M.mem a H ∧ ∀ i, M.mem (p i) a := by
  induction n with
  | zero => exact ne.imp fun a ha => ⟨ha, fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨a, ha, above⟩ := ih (fun i => p i.succ) (fun i => inside i.succ)
    rcases KP.ordinal_trichotomy_l k (ord (p 0) (inside 0)) (ord a ha) with eq | lt | gt
    · obtain_dep ⟨b, hb, ab⟩ := next a ha
      exact ⟨b, hb, Fin.cases (eq.symm ▸ ab)
        (fun i => (ord b hb).transitive a ab (p i.succ) (above i))⟩
    · exact ⟨a, ha, Fin.cases lt above⟩
    · obtain_dep ⟨b, hb, pb⟩ := next (p 0) (inside 0)
      have ab := (ord b hb).transitive (p 0) pb a gt
      exact ⟨b, hb, Fin.cases pb (fun i => (ord b hb).transitive a ab (p i.succ) (above i))⟩

private theoremₛ sharp_move_bound_l {H : M.Domain} {n : Nat}
    (moves : SharpTailMoves_d (fun a : ((rt_model_l C hn)).Domain => M.mem a.val H))
    (φ : UnarySchema n) (p : Fin n → ((rt_model_l C hn)).Domain)
    (a c x : ((rt_model_l C hn)).Domain) (aH : M.mem a.val H) (cH : M.mem c.val H)
    (ac : M.mem a.val c.val) (before : ∀ i, M.mem (p i).val a.val)
    (value : ∀ y, φ.denote ⟨p, fun _ => x⟩ y ↔ y = x) (xc : M.mem x.val c.val) :
    M.mem x.val a.val := by
  obtain_dep ⟨e, elem, moved, lower, _⟩ := moves a c aH cH ac
  let ρ : Env ((rt_model_l C hn)) n := ⟨p, fun _ => x⟩
  have same : (image_env_l e (ρ.push x)).bound = (ρ.push (e x)).bound :=
    funext (Fin.cases rfl (fun i => lower (p i) (before i)))
  have fix : e x = x := (value (e x)).mp ((UnarySchema.denote_iff φ ρ (e x)).mpr
    ((Formula.closed_env_l φ.code.erase φ.code.closed same).mp
      ((elem φ.code.erase φ.code.closed (ρ.push x)).mp
        ((UnarySchema.denote_iff φ ρ x).mp ((value x).mpr rfl)))))
  let τ : Env ((rt_model_l C hn)) 2 := ⟨Fin.cases x (fun _ => a), fun _ => a⟩
  let ψ : Formula 1 2 := .mem .newest (.bound 1)
  have above : ((rt_model_l C hn)).mem (e x) (e a) := by
    rw [fix, moved]
    exact xc
  exact (Formula.satisfies_mem_iff τ .newest (.bound 1)).mp
    ((elem ψ ⟨rfl, rfl⟩ τ).mpr ((Formula.satisfies_mem_iff (image_env_l e τ) .newest (.bound 1)).mpr above))

/-- 共尾时，把测试坐标移到序数值之上，唯一取值和原参数保持。
    反向在壳的原生成图式上应用判据。 -/
theoremₛ SharpOrdinalHull_d.term_cofinal_iff_l (k : M.Models KP)
    {b : ((rt_model_l C hn)).Domain} {H X : M.Domain} (h : SharpOrdinalHull_d hn b H X)
    (empty : ∀ x, ¬ M.mem x b.val) (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (ne : ∃ x, M.mem x H) (next : ∀ x, M.mem x H → ∃ y, M.mem y H ∧ M.mem x y)
    (moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H)) :
    SharpHullCofinal_d X H ↔ SharpTermCofinal_d hn H := by
  constructor
  · intro cofinal n p a x φ seeds aH before ox value
    have definable : SharpDefinableFrom_d (fun y : ((rt_model_l C hn)).Domain => M.mem y.val b.val ∨ M.mem y.val H) x :=
      ⟨n, p, φ, fun i => Or.inr (seeds i), value⟩
    have xX := (h.generated x).mpr ((sharp_definable_blocks_l _ _ x).mp definable)
    obtain_dep ⟨y, hy, xy⟩ := cofinal x.val xX ox
    obtain_dep ⟨z, hz, az⟩ := next a.val aH
    have larger : ∃ v, M.mem v H ∧ M.mem a.val v ∧ M.mem x.val v := by
      rcases KP.ordinal_trichotomy_l k (ord y hy) (ord z hz) with eq | yz | zy
      · exact ⟨z, hz, az, eq ▸ xy⟩
      · exact ⟨z, hz, az, (ord z hz).transitive y yz x.val xy⟩
      · exact ⟨y, hy, (ord y hy).transitive z zy a.val az, xy⟩
    obtain_dep ⟨v, hv, av, xv⟩ := larger
    exact sharp_move_bound_l moves φ p a ⟨v, h.subset _ (h.tail _ hv)⟩ x aH hv av before value xv
  · intro terms x hx ox
    let v : ((rt_model_l C hn)).Domain := ⟨x, h.subset _ hx⟩
    obtain_dep ⟨n, m, p, q, φ, low, high, read⟩ := (h.generated v).mp hx
    let a : Fin (n + m) → ((rt_model_l C hn)).Domain := Fin.addCases p q
    have all (i : Fin (n + m)) : M.mem (a i).val H := by
      refine Fin.addCases (motive := fun j => M.mem (a j).val H) ?_ ?_ i
      · intro j
        exact (empty (p j).val (low j)).elim
      · intro j
        simpa only [a, Fin.addCases_right] using high j
    obtain_dep ⟨y, hy, above⟩ := sharp_finite_upper_l k ord ne next (fun i => (a i).val) all
    exact ⟨y, hy, terms a ⟨y, h.subset _ (h.tail _ hy)⟩ v φ all hy above ox read⟩

/-- 从第 10 轮的实际枚举构造纯尾壳。这里额外给出环境层的精确基数高度，
    并要求枚举长度就是该基数。每个有界首段都会给出该基数到较小序数的单射。 -/
theoremₛ sharp_full_length_hull_cofinal_l (Z : M.Models ZF) {ω κ b H E : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ)
    (lim : M.IsLimitOrdinal κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ)) (bC : M.mem b C)
    (empty : ∀ x, ¬ M.mem x b) (subH : M.MemberSubset H κ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E κ)
    (moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H)) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ X β B F δ V G, SharpOrdinalHull_d hn (⟨b, bC⟩ : ((rt_model_l C hn)).Domain) H X ∧
      SharpHullCofinal_d X H ∧ SharpTermCofinal_d hn H ∧ J_d β B ∧ Mc_iso_d X B F ∧
      (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo I G κ V ∧ M.IsIncreasingOrdinalSequence I G κ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧ M.IsCofinalSubset V δ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let fe := enum.1.1
  have ordinal (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, ix⟩ := enum.2 x hx
    exact inc.1.2 i hi x ix
  have hC : M.MemberSubset H C := fun x hx => (height x (ordinal x hx)).mpr (subH x hx)
  obtain_dep ⟨X, shell⟩ := sharp_ordinal_hull_exists_l (hn := hn) Z hw standard card.1 layer
    (⟨b, bC⟩ : ((rt_model_l C hn)).Domain) hC
  have cofinal : SharpHullCofinal_d X H := by
    intro x xX ox
    apply Classical.byContradiction
    intro no
    have xκ := (height x ox).mp (shell.subset _ xX)
    obtain_dep ⟨s, _, step⟩ := KP.ordinal_successor_l k ox
    obtain_dep ⟨y, yκ, xy⟩ := lim.2.2 x xκ
    have sub : M.MemberSubset s y := fun v hv => ((step v).mp hv).elim
      (fun vx => (card.1.mem yκ).transitive x xy v vx) (fun e => (Z.1.eq_of_same_members v x e).symm ▸ xy)
    have side {i w} (iw : Rd_entry_d i w E) : M.mem w s := by
      rcases KP.ordinal_trichotomy_l k (inc.1.2 i (fe.input_mem_of_pairMember iw) w iw) ox with eq | lt | gt
      · exact eq.symm ▸ step.predecessor_mem
      · exact (step w).mpr (Or.inl lt)
      · exact (no ⟨w, fe.output_mem_of_pairMember iw, gt⟩).elim
    have small : M.IsSetInjectionFromTo I E κ y :=
      ⟨⟨fe.1, fe.2.1, fun i hi => (fe.2.2 i hi).imp fun v iv => ⟨sub v (side iv.2), iv.2⟩⟩, enum.1.2⟩
    exact ZF.cardinal_not_le_member_l I Z card yκ ⟨E, small⟩
  obtain_dep ⟨β, B, F, δ, V, G, level, iso, _, cut, bij, increasing, read, equivalence⟩ :=
    shell.collapse_coordinates_l Z card.1 layer lim enum inc
  have ne : ∃ x, M.mem x H := by
    obtain_dep ⟨i, hi⟩ := lim.2.1
    obtain_dep ⟨x, hx, _⟩ := fe.2.2 i hi
    exact ⟨x, hx⟩
  have next (x : M.Domain) (hx : M.mem x H) : ∃ y, M.mem y H ∧ M.mem x y := by
    obtain_dep ⟨i, hi, ix⟩ := enum.2 x hx
    obtain_dep ⟨j, hj, ij⟩ := lim.2.2 i hi
    obtain_dep ⟨y, hy, jy⟩ := fe.2.2 j hj
    exact ⟨y, hy, inc.2 i hi j hj ij x y ix jy⟩
  have terms : SharpTermCofinal_d hn H := by
    intro n
    exact @Iff.mp _ _ (shell.term_cofinal_iff_l k empty ordinal ne next moves) cofinal n
  exact ⟨X, β, B, F, δ, V, G, shell, cofinal, terms, level, iso, cut, bij, increasing, read, equivalence.mp cofinal⟩

end YesMetaZFC.SetTheory.InnerModel
