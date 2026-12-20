import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.JointFiber

/-! # 贯穿过渡图下的有限支撑原像

Schimmerling 引理 4.6 的活跃侧使用低序数和固定的 Dodd 参数。
内部有限支撑的原像可从过渡图逐坐标构造，再由替代收集成一条实际序列。
源和目标的支撑范围由实际可用的低序数与参数成员界定。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω τ X A c R Y B d S j L L' e e' : M.Domain}
variable (hw : M.IsOmega ω)
variable (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
variable (σ : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
variable (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
variable (nat : M.MemberSubset ω X)
include hw σ tx ty cl nat

private theoremₛ thread_dodd_support_preimage_l
    (low : M.MemberSubset τ L) (high : M.MemberSubset e L)
    (ee : Rd_entry_d e e' j) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω e)
    (fixed : ∀ z, M.mem z τ → Rd_entry_d z z j)
    {n a : M.Domain} (hn : M.mem n ω) (fa : Fn0_d n L' a)
    (split : ∀ i y, Rd_entry_d i y a → M.mem y τ ∨ M.mem y e') :
    ∃ b, Rd_entry_d b a j ∧ Fn0_d n L b ∧
      ∀ i x y, Rd_entry_d i x b → Rd_entry_d i y a →
        Rd_entry_d x y j ∧ (M.mem y τ → x = y) ∧ (M.mem x e ↔ M.mem y e') := by
  let k := (ZF.modelsKP Z)
  let interp := (kp_pair_l (ZF.modelsKP Z))
  have params := (σ.finite_image_l Z hw sx sy tx ty cl nat ee fin).2
  have preimage i y (iy : Rd_entry_d i y a) : ∃ x, M.mem x L ∧ Rd_entry_d x y j := by
    rcases split i y iy with hy | hy
    · exact ⟨y, low y hy, fixed y hy⟩
    · exact ((params y).mp hy).imp fun x h => ⟨high x h.1, h.2⟩
  obtainₛ b, bf, read := ⟪i ∈ n ↦ x ∈ L |
    ∃ y, Rd_entry_d(i, y, a) ∧ Rd_entry_d(x, y, j)⟫ using interp
  case total =>
    intro i hi
    obtain ⟨y, _, iy⟩ := fa.2.1 i hi
    obtain ⟨x, _, xy⟩ := preimage i y iy
    exact ⟨x, y, iy, xy⟩
  case unique =>
    rintro i _ x x' ⟨y, iy, xy⟩ ⟨y', iy', x'y'⟩
    have eq := (fn0_function_l k fa).1.2 i y y' iy iy'
    exact σ.inject.2 x x' y' (eq ▸ xy) x'y'
  case bound =>
    rintro i x _ ⟨y, iy, xy⟩
    obtain ⟨v, hv, vy⟩ := preimage i y iy
    exact (σ.inject.2 x v y xy vy).symm ▸ hv
  have fb := fn0_of_function_l k bf
  have bIn : Fn0_d n X b := fb.retarget_l (fun i x ix => by
    obtain ⟨y, _, xy⟩ := ((read i x).mp ix).2
    exact σ.inject.1.input_mem_of_pairMember xy)
  have aIn : Fn0_d n Y a := fa.retarget_l (fun i y iy =>
    (preimage i y iy).elim fun _ h => σ.inject.1.output_mem_of_pairMember h.2)
  have bIntoX := fn0_function_l k bIn
  have bX := rd_finite_seq_mem_l Z hw cl (σ.inject.1.input_mem_of_pairMember ee) hn bIntoX
  obtain ⟨a', _, ba'⟩ := σ.inject.1.2.2 b bX
  have naturals := σ.nat_fixed_l Z hw sx sy tx ty nat
  have fa' := fn0_of_function_l k (σ.function_image_l k sx sy tx ty cl (naturals n hn) ba' bIntoX)
  have eq : a' = a := by
    apply fa'.ext_l Z.1 aIn
    intro i hi
    obtain ⟨x, _, ix⟩ := fb.2.1 i hi
    obtain ⟨y, iy, xy⟩ := ((read i x).mp ix).2
    have ii := naturals i (hw.transitive k n hn i hi)
    exact ⟨y, (σ.entry_l k sx sy tx ty ii xy ba').mp ix, iy⟩
  refine ⟨b, eq ▸ ba', fb, fun i x y ix iy => ?_⟩
  obtain ⟨v, iv, xv⟩ := ((read i x).mp ix).2
  have same := (fn0_function_l k fa).1.2 i v y iv iy
  have xy : Rd_entry_d x y j := same ▸ xv
  exact ⟨xy, fun low => σ.inject.2 x y y xy (fixed y low), σ.mem_l k sx sy xy ee⟩

/-- 稍后壳内的实际原像支撑列逐行保留低坐标和 Dodd 参数成员关系。 -/
theoremₛ stacking_thread_dodd_support_sequence_l
    {J J' F : M.Domain}
    (low : M.MemberSubset τ L) (high : M.MemberSubset e L)
    (ee : Rd_entry_d e e' j) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω e)
    (fixed : ∀ z, M.mem z τ → Rd_entry_d z z j)
    (indices : ∀ b, M.mem b J ↔ Ei_d ω L b)
    (indices' : ∀ a, M.mem a J' ↔ Ei_d ω L' a)
    (seq : Fn0_d ω J' F)
    (split : ∀ i a n y, Rd_entry_d i a F → Rd_entry_d n y a → M.mem y τ ∨ M.mem y e') :
    ∃ G, Fn0_d ω J G ∧
      ∀ i b a, Rd_entry_d i b G → Rd_entry_d i a F →
        Rd_entry_d b a j ∧ ∃ n, M.mem n ω ∧ Fn0_d n L b ∧ Fn0_d n L' a ∧
          ∀ m x y, Rd_entry_d m x b → Rd_entry_d m y a →
            Rd_entry_d x y j ∧ (M.mem y τ → x = y) ∧ (M.mem x e ↔ M.mem y e') := by
  let k := (ZF.modelsKP Z)
  let interp := (kp_pair_l (ZF.modelsKP Z))
  have rows i a (ia : Rd_entry_d i a F) :
      ∃ b, M.mem b J ∧ Rd_entry_d b a j ∧
        ∃ n, M.mem n ω ∧ Fn0_d n L b ∧ Fn0_d n L' a ∧
          ∀ m x y, Rd_entry_d m x b → Rd_entry_d m y a →
            Rd_entry_d x y j ∧ (M.mem y τ → x = y) ∧ (M.mem x e ↔ M.mem y e') := by
    obtain ⟨n, hn, fa, inj⟩ := (indices' a).mp (seq.bound_l ia).2
    obtain ⟨b, ba, fb, coords⟩ :=
      thread_dodd_support_preimage_l Z hw sx sy σ tx ty cl nat low high ee fin fixed hn fa (fun m y => split i a m y ia)
    have unique p q x (px : Rd_entry_d p x b) (qx : Rd_entry_d q x b) : p = q := by
      obtain ⟨y, _, py⟩ := fa.2.1 p (fb.bound_l px).1
      obtain ⟨v, _, qv⟩ := fa.2.1 q (fb.bound_l qx).1
      have eq := σ.inject.1.1.2 x y v (coords p x y px py).1 (coords q x v qx qv).1
      exact inj p q y py (eq.symm ▸ qv)
    exact ⟨b, (indices b).mpr ⟨n, hn, fb, unique⟩, ba, n, hn, fb, fa, coords⟩
  obtainₛ G, gf, read := ⟪i ∈ ω ↦ b ∈ J |
    ∃ a, Rd_entry_d(i, a, F) ∧ Rd_entry_d(b, a, j)⟫ using interp
  case total =>
    intro i hi
    obtain ⟨a, _, ia⟩ := seq.2.1 i hi
    obtain ⟨b, _, ba, _⟩ := rows i a ia
    exact ⟨b, a, ia, ba⟩
  case unique =>
    rintro i _ b v ⟨a, ia, ba⟩ ⟨x, ix, vx⟩
    have eq := (fn0_function_l k seq).1.2 i a x ia ix
    exact σ.inject.2 b v x (eq ▸ ba) vx
  case bound =>
    rintro i b _ ⟨a, ia, ba⟩
    obtain ⟨v, vJ, va, _⟩ := rows i a ia
    exact (σ.inject.2 b v a ba va).symm ▸ vJ
  refine ⟨G, fn0_of_function_l k gf, fun i b a ib ia => ?_⟩
  obtain ⟨v, iv, bv⟩ := ((read i b).mp ib).2
  have eq := (fn0_function_l k seq).1.2 i v a iv ia
  have ba : Rd_entry_d b a j := eq ▸ bv
  obtain ⟨w, _, wa, data⟩ := rows i a ia
  exact ⟨ba, σ.inject.2 w b a wa ba ▸ data⟩

end YesMetaZFC.SetTheory.Ideal
