import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

private theorem normApply {G C : Type*} [Group G] [CommGroup C] [Fintype G]
    (ρ : G →* Monoid.End C) (x : C) :
    (∏ h : G, (show C →* C from ρ h)) x = ∏ h : G, ρ h x := by
  let u : G → (C →* C) := fun a => ρ a
  exact MonoidHom.finsetProd_apply u Finset.univ x

private theorem normBoth {G C : Type*} [Group G] [CommGroup C] [Fintype G]
    (ρ : G →* Monoid.End C) (g : G) :
    let N := ∏ h : G, (show C →* C from ρ h)
    let D := MonoidHom.id C / (show C →* C from ρ g)
    D.range ≤ N.ker ∧ N.range ≤ D.ker := by
  constructor
  · rintro _ ⟨x,rfl⟩
    change (∏ h : G, (show C →* C from ρ h)) (x / ρ g x) = 1
    rw [normApply]
    simp_rw [map_div]
    rw [Finset.prod_div_distrib,div_eq_one]
    exact (Equiv.prod_comp (Equiv.mulRight g) (fun a => ρ a x)).symm.trans
      (Finset.prod_congr rfl (fun a _ => by rw [Equiv.coe_mulRight,map_mul]; rfl))
  · rintro _ ⟨x,rfl⟩
    let y := (∏ h : G, (show C →* C from ρ h)) x
    change y / ρ g y = 1
    have hy : y = ∏ h : G, ρ h x := normApply ρ x
    rw [div_eq_one,hy,map_prod]
    exact (Equiv.prod_comp (Equiv.mulLeft g) (fun a => ρ a x)).symm.trans
      (Finset.prod_congr rfl (fun a _ => by rw [Equiv.coe_mulLeft,map_mul]; rfl))

theorem Conjectures.Bsd.ClosureHerbrandTransfer : (by classical exact ∀ {G A B : Type*} [Group G] [CommGroup A] [CommGroup B] [Fintype G] (ρ : G →* Monoid.End A) (σ : G →* Monoid.End B) (g : G), (∀ a : G, a ∈ Subgroup.zpowers g) → (∏ h : G, (show A →* A from ρ h)).ker ≤ (MonoidHom.id A / (show A →* A from ρ g)).range → (∏ h : G, (show B →* B from σ h)).ker ≤ (MonoidHom.id B / (show B →* B from σ g)).range → ∀ (i : A →* B), Function.Injective i → i.range.index ≠ 0 → (∀ (a : G) (x : A), σ a (i x) = i (ρ a x)) → (∏ h : G, (show A →* A from ρ h)).range.relIndex (MonoidHom.id A / (show A →* A from ρ g)).ker = (∏ h : G, (show B →* B from σ h)).range.relIndex (MonoidHom.id B / (show B →* B from σ g)).ker) := by
  classical
  intro G A B _ _ _ _ ρ σ g _ hA hB i hi hfin he
  let NA := ∏ h : G, (show A →* A from ρ h)
  let NB := ∏ h : G, (show B →* B from σ h)
  let DA := MonoidHom.id A / (show A →* A from ρ g)
  let DB := MonoidHom.id B / (show B →* B from σ g)
  change NA.range.relIndex DA.ker = NB.range.relIndex DB.ker
  have ka : NA.ker = DA.range := le_antisymm hA (normBoth ρ g).1
  have kb : NB.ker = DB.range := le_antisymm hB (normBoth σ g).1
  have hprod (T : A →* A) (U : B →* B) (h : ∀ y, U (i y) = i (T y)) :
      T.ker.map i ≤ U.ker ∧ T.range.map i ≤ U.range ∧
      (T.ker.map i).relIndex U.ker * (T.range.map i).relIndex U.range = i.range.index := by
    have hk : T.ker.map i = i.range ⊓ U.ker := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,rfl⟩,by change U (i x) = 1; rw [h,MonoidHom.mem_ker.mp hx,map_one]⟩
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨x, MonoidHom.mem_ker.mpr (hi (by rw [← h,MonoidHom.mem_ker.mp hx,map_one])), rfl⟩
    have hr : T.range.map i = i.range.map U := by
      rw [MonoidHom.map_range, MonoidHom.map_range]
      exact congrArg MonoidHom.range (MonoidHom.ext fun x => (h x).symm)
    rw [hk,hr,Subgroup.inf_relIndex_right]
    refine ⟨inf_le_right, i.range.map_le_range U, ?_⟩
    have hri : (i.range.map U).relIndex U.range = (i.range ⊔ U.ker).index := by
      rw [MonoidHom.range_eq_map U,Subgroup.relIndex_map_map,top_sup_eq,Subgroup.relIndex_top_right]
    rw [hri, ← Subgroup.relIndex_sup_left U.ker i.range]
    exact Subgroup.relIndex_mul_index le_sup_left
  obtain ⟨hd,_,hD⟩ := hprod DA DB (by
    intro y
    change i y / σ g (i y) = i (y / ρ g y)
    rw [he,map_div])
  obtain ⟨_,hn,hN⟩ := hprod NA NB (by
    intro y
    have h1 : NB (i y) = ∏ a : G, σ a (i y) := normApply σ (i y)
    have h2 : NA y = ∏ a : G, ρ a y := normApply ρ y
    rw [h1,h2,map_prod]
    exact Finset.prod_congr rfl (fun a _ => he a y))
  rw [ka,kb] at hN
  have hk : (DA.ker.map i).relIndex DB.ker = (NA.range.map i).relIndex NB.range := by
    have hnz : (DA.range.map i).relIndex DB.range ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hD
      exact hfin hD.symm
    exact mul_right_cancel₀ hnz (hD.trans ((mul_comm _ _).trans hN).symm)
  have hk0 : (DA.ker.map i).relIndex DB.ker ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hD
    exact hfin hD.symm
  have H := (Subgroup.relIndex_mul_relIndex _ _ _
    (Subgroup.map_mono (f := i) (normBoth ρ g).2) hd).trans
      (Subgroup.relIndex_mul_relIndex _ _ _ hn (normBoth σ g).2).symm
  rw [Subgroup.relIndex_map_map_of_injective _ _ hi, ← hk,mul_comm _ ((DA.ker.map i).relIndex DB.ker)] at H
  exact mul_left_cancel₀ hk0 H
