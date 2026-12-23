import Mathlib

theorem Conjectures.CenterManuscripts.MordellWeilIndex : (by
  classical
  exact ∀ (G : Type) [AddCommGroup G] [Module.Finite ℤ G] (d : ℕ), 0 < d → let m := nsmulAddMonoidHom (α := G) d; Finite (G ⧸ m.range) ∧ Nat.card (G ⧸ m.range) = d ^ Module.finrank ℤ G * Nat.card m.ker) := by
  classical
  intro G _ hm d hd m
  letI : AddGroup.FG G := AddGroup.fg_def.mpr
    ((Submodule.fg_iff_addSubgroup_fg (⊤ : Submodule ℤ G)).mp hm.fg_top)
  refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mp
    (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G hd.ne'), ?_⟩
  let T := Submodule.torsion ℤ G
  let A := T.toAddSubgroup
  letI : AddGroup.FG A := (AddGroup.fg_iff_addSubgroup_fg A).mpr
    ((Submodule.fg_iff_addSubgroup_fg T).mp (IsNoetherian.noetherian T))
  letI : Finite A := AddCommGroup.finite_of_fg_torsion A
    (isAddTorsion_iff_isTorsion_int.mpr (Submodule.torsion_isTorsion (R := ℤ) (M := G)))
  have ht (g : G) : g ∈ A ↔ ∃ n : ℕ, 0 < n ∧ n • g = 0 := by
    dsimp [A, T]
    rw [Submodule.torsion_int, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  have hk : m.ker ≤ A := by
    intro x hx
    exact (ht x).mpr ⟨d, hd, AddMonoidHom.mem_ker.mp hx⟩
  let r := nsmulAddMonoidHom (α := A) d
  have hkr : r.ker = m.ker.addSubgroupOf A := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    constructor
    · intro h
      exact congrArg (fun z : A => (z : G)) h
    · intro h
      exact Subtype.ext h
  have hrr : m.range.addSubgroupOf A = r.range := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨g,hg⟩
      have hag : m g ∈ A := by rw [hg]; exact x.property
      obtain ⟨n,hn,he⟩ := (ht (m g)).mp hag
      have hg' : g ∈ A := (ht g).mpr ⟨n*d, Nat.mul_pos hn hd, by rw [mul_smul]; exact he⟩
      exact ⟨⟨g,hg'⟩, Subtype.ext hg⟩
    · rintro ⟨y,hy⟩
      exact ⟨y, congrArg (fun z : A => (z : G)) hy⟩
  have hrel : m.range.relIndex A = Nat.card m.ker := by
    change (m.range.addSubgroupOf A).index = _
    rw [hrr]
    have hcard : r.range.index = Nat.card r.ker := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥r.range))
      exact r.range.index_mul_card.trans (AddSubgroup.card_ker_mul_card_range r).symm
    rw [hcard, hkr]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hk).toEquiv
  let q := QuotientAddGroup.mk' A
  have hq : Function.Surjective q := QuotientAddGroup.mk_surjective
  let z := nsmulAddMonoidHom (α := G ⧸ A) d
  have hz : m.range.map q = z.range := by
    ext x
    rw [AddSubgroup.mem_map, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨y,rfl⟩ := AddMonoidHom.mem_range.mp ha
      exact ⟨q y, (map_nsmul q d y).symm⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨a,rfl⟩ := hq w
      exact ⟨m a, AddMonoidHom.mem_range.mpr ⟨a,rfl⟩, map_nsmul q d a⟩
  have hi := m.range.index_map q
  have hker : q.ker = A := QuotientAddGroup.ker_mk' A
  rw [hz, hker, AddMonoidHom.range_eq_top.mpr hq, AddSubgroup.index_top, mul_one] at hi
  rw [← AddSubgroup.index_eq_card, ← AddSubgroup.relIndex_mul_index
    (show m.range ≤ m.range ⊔ A from le_sup_left), AddSubgroup.relIndex_sup_left,
    hrel, ← hi, mul_comm]
  have hf := AddSubgroup.index_range_nsmul (G ⧸ Submodule.torsion ℤ G) d
  rw [finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ G) le_rfl] at hf
  exact congrArg (fun v : ℕ => v * Nat.card m.ker) hf
