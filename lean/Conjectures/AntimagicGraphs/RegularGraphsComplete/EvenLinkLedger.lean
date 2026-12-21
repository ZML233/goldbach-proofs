import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenLinkActual
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenAdjacentGeometry

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
noncomputable section

namespace Context
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

theorem linkInc_iff {i : ℕ} {v : V} {e : Sym2 V} :
    e∈D.scheme.linkInc i v ↔
    ∃ a : (D.slices i).centers × Bool, e=(D.slices i).rawLink a ∧
      (v=((D.slices i).center a.1).val ∨ v=((D.slices i).endVertex a).val) := by
  classical
  unfold Scheme.linkInc
  rw [mem_inter]
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨a,rfl⟩ := (D.mem_link_iff i).mp he
    have H := (G.mem_incidenceFinset.mp hv).2
    exact ⟨a,rfl,Sym2.mem_iff.mp H⟩
  · rintro ⟨a,rfl,hv⟩
    have hv' := Sym2.mem_iff.mpr hv
    exact ⟨G.mem_incidenceFinset.mpr
      ⟨Scheme.cross_to_edgeSet i ((D.slices i).rawLink_cross a),hv'⟩,
      (D.mem_link_iff i).mpr ⟨a,rfl⟩⟩

theorem far_linkInc_iff {i : ℕ} {v : V} {e : Sym2 V}
    (hv : level G root v=i+1) :
    e∈D.scheme.linkInc i v ↔
    ∃ a : (D.slices i).centers × Bool, e=(D.slices i).rawLink a ∧
      v=((D.slices i).endVertex a).val := by
  rw [D.linkInc_iff]
  constructor
  · rintro ⟨a,rfl,h|h⟩
    · have h' := (mem_layer G root).mp ((D.slices i).center a.1).prop
      rw [← h] at h'
      omega
    · exact ⟨a,rfl,h⟩
  · rintro ⟨a,rfl,h⟩
    exact ⟨a,rfl,Or.inr h⟩

theorem near_linkInc_iff {i : ℕ} {v : V} {e : Sym2 V}
    (hv : level G root v=i) :
    e∈D.scheme.linkInc i v ↔
    ∃ a : (D.slices i).centers × Bool, e=(D.slices i).rawLink a ∧
      v=((D.slices i).center a.1).val := by
  rw [D.linkInc_iff]
  constructor
  · rintro ⟨a,rfl,h|h⟩
    · exact ⟨a,rfl,h⟩
    · have h' := (mem_layer G root).mp ((D.slices i).endVertex a).prop
      rw [← h] at h'
      omega
  · rintro ⟨a,rfl,h⟩
    exact ⟨a,rfl,Or.inl h⟩

theorem far_linkInc_card {i : ℕ} {v : V} (hv : level G root v=i+1) :
    (D.scheme.linkInc i v).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨a,rfl,ha⟩ := (D.far_linkInc_iff hv).mp he
  obtain ⟨b,rfl,hb⟩ := (D.far_linkInc_iff hv).mp hf
  have H : a=b := (D.slices i).links.endpoint.injective (Subtype.ext (ha.symm.trans hb))
  rw [H]

theorem far_linkInc_single {i : ℕ} {v : V} (hv : level G root v=i+1)
    (a : (D.slices i).centers × Bool) (ha : v=((D.slices i).endVertex a).val) :
    D.scheme.linkInc i v = { (D.slices i).rawLink a } := by
  classical
  ext e
  rw [D.far_linkInc_iff hv,mem_singleton]
  constructor
  · rintro ⟨b,rfl,hb⟩
    have H : a=b := (D.slices i).links.endpoint.injective (Subtype.ext (ha.symm.trans hb))
    rw [H]
  · rintro rfl
    exact ⟨a,rfl,ha⟩

theorem near_linkInc_pair {i : ℕ} {v : V} (hv : level G root v=i)
    (a : (D.slices i).centers) (ha : v=((D.slices i).center a).val) :
    D.scheme.linkInc i v = {(D.slices i).rawLink (a,false),(D.slices i).rawLink (a,true)} := by
  classical
  ext e
  rw [D.near_linkInc_iff hv, mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨b,z⟩,rfl,hb⟩
    have H : a=b := Subtype.ext (Subtype.ext (Subtype.ext (ha.symm.trans hb)))
    subst b
    cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨(a,false),rfl,ha⟩
    · exact ⟨(a,true),rfl,ha⟩

theorem near_linkInc_ledger {i : ℕ} {v : V} (hv : level G root v=i)
    (f : Sym2 V → ℕ) :
    D.scheme.linkInc i v=∅ ∨ ∃ a : (D.slices i).centers,
      (D.scheme.linkInc i v).card=2 ∧
      (∑ e ∈ D.scheme.linkInc i v, f e)=f ((D.slices i).rawLink (a,false))+f ((D.slices i).rawLink (a,true)) := by
  classical
  by_cases hz : D.scheme.linkInc i v=∅
  · exact Or.inl hz
  · obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hz
    obtain ⟨a,_,ha⟩ := (D.near_linkInc_iff hv).mp he
    have hne : (D.slices i).rawLink (a.1,false)≠(D.slices i).rawLink (a.1,true) :=
      fun h => Bool.false_ne_true (congrArg Prod.snd ((D.slices i).rawLink_injective h))
    refine Or.inr ⟨a.1,?_,?_⟩ <;> rw [D.near_linkInc_pair hv a.1 ha] <;> simp [hne]

end Context
end
end AntimagicResearch.RegularEven
