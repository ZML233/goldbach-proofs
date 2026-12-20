import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesFinish
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryRealize
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryFixed
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFixed
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFreeGeometry

/-! Assemble the actual early prime counts with the ordinary window
construction. No simultaneous list count is an extra hypothesis. -/

namespace GN06.ColumnGraph.Concrete.Joint

open GN06.Segments

noncomputable section

variable {S : Segment} {s j : ℕ}

theorem placement (st : Stage S s j) (hd : Distribution S s j) :
    Placement S s j := by
  intro ρ C c hl D T base hb w I X Y hp
  exact st.joint_geometry hd hl hb hp

theorem counts (st : Stage S s j) (hd : Distribution S s j) : Counts S s j := by
  intro ρ C hC v hv hb G I X Y z p W hf
  refine ⟨?_,fun i _ _ _ => hf.consecutive st hd hC v i⟩
  intro i _
  refine st.joint_fixed (p := p i) hd (hf.positive i true) (hf.positive i false) (hf.fixedClass i) ?_ ?_
  · intro L hL
    obtain ⟨hi,hj,hn,rfl⟩ := before_eq.mp hL
    have h := hf.rawLeft st hd hC hv hb hj hn
    rwa [Nat.sub_add_cancel hi] at h
  · intro R hR
    obtain ⟨hj,hn,rfl⟩ := after_eq.mp hR
    exact hf.rawRight st hd hC hv hb hj hn

theorem complete (st : Stage S s j) (hd : Distribution S s j) : Completion S s j 0 :=
  completion st hd (placement st hd) (counts st hd)

theorem windows (s j₀ : ℕ) : JointWindows s j₀ 0 :=
  fun _ _ _ st hd => complete st hd

end
end GN06.ColumnGraph.Concrete.Joint
