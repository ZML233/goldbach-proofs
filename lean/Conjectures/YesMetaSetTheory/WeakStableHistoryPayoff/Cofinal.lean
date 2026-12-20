import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative

/-! # 共尾子系统的直极限

对任意内部共尾指标集，限制实际带标号载体及过渡图。限制后的投影仍满射到原商，
且同值与商隶属均可在共尾子系统中见证。
-/
namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theorem di_cofinal_system_l {J L A p T R H : M.Domain}
    (h : Di_system_d J L A p T R) (inside : M.MemberSubset H J)
    (cofinal : ∀ i, M.mem i J → ∃ k, M.mem k H ∧ Rd_entry_d i k L) :
    ∃ L₀ B p₀ T₀ R₀, Di_system_d H L₀ B p₀ T₀ R₀ ∧ M.MemberSubset B A ∧
      (∀ x i, Rd_entry_d x i p₀ ↔ M.mem x A ∧ M.mem i H ∧ Rd_entry_d x i p) ∧
      (∀ x y, Rd_entry_d x y T₀ ↔ M.mem x B ∧ M.mem y B ∧ Rd_entry_d x y T) ∧
      (∀ x y, Rd_entry_d x y R₀ ↔ M.mem x B ∧ M.mem y B ∧ Rd_entry_d x y R) ∧
      ∀ x, M.mem x A → ∃ y, M.mem y B ∧ Rd_entry_d x y T := by
  obtainₛ B, members := ⟪x ∈ A | ∃ i ∈ H, Rd_entry_d(x, i, p)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub : M.MemberSubset B A := fun x hx => ((members x).mp hx).1
  obtainₛ L₀, _orderGraph, readL := ⟪i, j ∈ H | Rd_entry_d(i, j, L)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ p₀, readP := ⟪p ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ T₀, _transitionGraph, readT := ⟪x, y ∈ B | Rd_entry_d(x, y, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ R₀, _relationGraph, readR := ⟪x, y ∈ B | Rd_entry_d(x, y, R)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have labelInTail {x i} (hx : M.mem x B) (xi : Rd_entry_d x i p) : M.mem i H := by
    obtain ⟨_, j, hj, xj⟩ := (members x).mp hx
    exact (fn0_function_l (ZF.modelsKP Z) h.index).1.2 x j i xj xi ▸ hj
  have inTail {x i} (xi : Rd_entry_d x i p) (hi : M.mem i H) : M.mem x B :=
    (members x).mpr ⟨(h.index.bound_l xi).1, i, hi, xi⟩
  have index : Fn0_d B H p₀ := by
    apply (fn0_of_function_l (ZF.modelsKP Z) (readP.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) h.index) sub)).retarget_l
    intro x i xi
    obtain ⟨hx, original⟩ := (readP.2 x i).mp xi
    exact labelInTail hx original
  have labels (x i) : Rd_entry_d x i p₀ ↔ M.mem x A ∧ M.mem i H ∧ Rd_entry_d x i p := by
    constructor
    · intro xi
      obtain ⟨hx, original⟩ := (readP.2 x i).mp xi
      exact ⟨sub x hx, labelInTail hx original, original⟩
    · rintro ⟨_, hi, xi⟩
      exact (readP.2 x i).mpr ⟨inTail xi hi, xi⟩
  have original {x i} (xi : Rd_entry_d x i p₀) : Rd_entry_d x i p :=
    ((labels x i).mp xi).2.2
  have order : Di_order_d H L₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (readL i i).mpr ⟨hi, hi, h.order.refl i (inside i hi)⟩
    · intro i j k ij jk
      obtain ⟨hi, _, ij⟩ := (readL i j).mp ij
      obtain ⟨_, hk, jk⟩ := (readL j k).mp jk
      exact (readL i k).mpr ⟨hi, hk, h.order.trans i j k ij jk⟩
    · intro i j ij
      obtain ⟨hi, hj, _⟩ := (readL i j).mp ij
      exact ⟨hi, hj⟩
    · intro i j hi hj
      obtain ⟨k, hk, ik, jk⟩ := h.order.directed i j (inside i hi) (inside j hj)
      obtain ⟨l, hl, kl⟩ := cofinal k hk
      exact ⟨l, hl, (readL i l).mpr ⟨hi, hl, h.order.trans i k l ik kl⟩,
        (readL j l).mpr ⟨hj, hl, h.order.trans j k l jk kl⟩⟩
  have move {x y} (xy : Rd_entry_d x y T₀) : Rd_entry_d x y T := ((readT x y).mp xy).2.2
  have moveBound {x y} (xy : Rd_entry_d x y T₀) : M.mem x B ∧ M.mem y B :=
    ⟨((readT x y).mp xy).1, ((readT x y).mp xy).2.1⟩
  refine ⟨L₀, B, p₀, T₀, R₀, ?_, sub, labels, readT, readR, ?_⟩
  · refine ⟨order, index, fun _ _ xy => moveBound xy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y i j xi yj xy
      exact (readL i j).mpr ⟨(index.bound_l xi).2, (index.bound_l yj).2,
        h.forward x y i j (original xi) (original yj) (move xy)⟩
    · intro x hx
      exact (readT x x).mpr ⟨hx, hx, h.identity x (sub x hx)⟩
    · intro x y z xy yz
      exact (readT x z).mpr ⟨(moveBound xy).1, (moveBound yz).2, h.comp x y z (move xy) (move yz)⟩
    · intro x i j xi ij
      obtain ⟨_, hj, originalOrder⟩ := (readL i j).mp ij
      obtain ⟨y, yj, xy⟩ := h.total x i j (original xi) originalOrder
      exact ⟨y, (labels y j).mpr ⟨(h.index.bound_l yj).1, hj, yj⟩,
        (readT x y).mpr ⟨(index.bound_l xi).1, inTail yj hj, xy⟩⟩
    · intro x y z j yj zj xy xz
      exact h.unique x y z j (original yj) (original zj) (move xy) (move xz)
    · intro x y z i xi yi xz yz
      exact h.injective x y z i (original xi) (original yi) (move xz) (move yz)
    · intro x y xy
      obtain ⟨hx, hy, xy⟩ := (readR x y).mp xy
      obtain ⟨i, xi, yi⟩ := h.locality x y xy
      have hi := labelInTail hx xi
      exact ⟨i, (labels x i).mpr ⟨sub x hx, hi, xi⟩, (labels y i).mpr ⟨sub y hy, hi, yi⟩⟩
    · intro x y i a b j xi yi aj bj xa yb
      have fromTail : Rd_entry_d x y R₀ ↔ Rd_entry_d x y R :=
        ⟨fun xy => ((readR x y).mp xy).2.2,
          fun xy => (readR x y).mpr ⟨(index.bound_l xi).1, (index.bound_l yi).1, xy⟩⟩
      have toTail : Rd_entry_d a b R₀ ↔ Rd_entry_d a b R :=
        ⟨fun ab => ((readR a b).mp ab).2.2,
          fun ab => (readR a b).mpr ⟨(index.bound_l aj).1, (index.bound_l bj).1, ab⟩⟩
      exact fromTail.trans ((h.relation x y i a b j (original xi) (original yi)
        (original aj) (original bj) (move xa) (move yb)).trans toTail.symm)
  · intro x hx
    obtain ⟨i, hi, xi⟩ := h.index.2.1 x hx
    obtain ⟨j, hj, ij⟩ := cofinal i hi
    obtain ⟨y, yj, xy⟩ := h.total x i j xi ij
    exact ⟨y, inTail yj hj, xy⟩

include Z in
/-- 共尾限制与原系统可用同一套商元素和隶属图。商投影按代表域限制。 -/
theorem di_cofinal_limit_l {J L A p T R H q C S : M.Domain}
    (h : Di_system_d J L A p T R) (limit : Di_limit_d A p T R q C S)
    (inside : M.MemberSubset H J)
    (cofinal : ∀ i, M.mem i J → ∃ k, M.mem k H ∧ Rd_entry_d i k L) :
    ∃ L₀ B p₀ T₀ R₀ q₀, Di_system_d H L₀ B p₀ T₀ R₀ ∧ Di_limit_d B p₀ T₀ R₀ q₀ C S ∧
      M.MemberSubset B A ∧ ∀ x c, Rd_entry_d x c q₀ ↔ M.mem x B ∧ Rd_entry_d x c q := by
  obtain ⟨L₀, B, p₀, T₀, R₀, system, sub, labels, moves, edges, advance⟩ :=
    di_cofinal_system_l Z h inside cofinal
  obtainₛ q₀, read := ⟪q ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  have projection := fn0_of_function_l (ZF.modelsKP Z) (read.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) limit.projection) sub)
  refine ⟨L₀, B, p₀, T₀, R₀, q₀, system,
    ⟨projection, ?_, ?_, ?_, limit.bounded, limit.graph⟩, sub, read.2⟩
  · intro c
    constructor
    · intro hc
      obtain ⟨x, xc⟩ := (limit.range c).mp hc
      obtain ⟨y, hy, xy⟩ := advance x (limit.projection.bound_l xc).1
      obtain ⟨d, _, yd⟩ := limit.projection.2.1 y (sub y hy)
      have same := Di_limit_d.commute_l h limit xy xc yd
      exact ⟨y, (read.2 y c).mpr ⟨hy, same.symm ▸ yd⟩⟩
    · rintro ⟨x, xc⟩
      exact (limit.range c).mpr ⟨x, ((read.2 x c).mp xc).2⟩
  · intro x y c d xc yd
    obtain ⟨hx, xc⟩ := (read.2 x c).mp xc
    obtain ⟨hy, yd⟩ := (read.2 y d).mp yd
    refine (limit.kernel x y c d xc yd).trans ⟨?_, ?_⟩
    · rintro ⟨v, xv, yv⟩
      obtain ⟨w, hw, vw⟩ := advance v (h.bound x v xv).2
      exact ⟨w, (moves x w).mpr ⟨hx, hw, h.comp x v w xv vw⟩,
        (moves y w).mpr ⟨hy, hw, h.comp y v w yv vw⟩⟩
    · rintro ⟨v, xv, yv⟩
      exact ⟨v, ((moves x v).mp xv).2.2, ((moves y v).mp yv).2.2⟩
  · intro x y c d xc yd
    obtain ⟨hx, xc⟩ := (read.2 x c).mp xc
    obtain ⟨hy, yd⟩ := (read.2 y d).mp yd
    refine (limit.relation x y c d xc yd).trans ⟨?_, ?_⟩
    · rintro ⟨i, a, b, ai, bi, xa, yb, ab⟩
      obtain ⟨j, hj, ij⟩ := cofinal i (h.index.bound_l ai).2
      obtain ⟨s, sj, aToS⟩ := h.total a i j ai ij
      obtain ⟨t, tj, bToT⟩ := h.total b i j bi ij
      have sTail := (labels s j).mpr ⟨(h.index.bound_l sj).1, hj, sj⟩
      have tTail := (labels t j).mpr ⟨(h.index.bound_l tj).1, hj, tj⟩
      have hs := (system.index.bound_l sTail).1
      have ht := (system.index.bound_l tTail).1
      exact ⟨j, s, t, sTail, tTail, (moves x s).mpr ⟨hx, hs, h.comp x a s xa aToS⟩,
        (moves y t).mpr ⟨hy, ht, h.comp y b t yb bToT⟩,
        (edges s t).mpr ⟨hs, ht, (h.relation a b i s t j ai bi sj tj aToS bToT).mp ab⟩⟩
    · rintro ⟨i, a, b, ai, bi, xa, yb, ab⟩
      exact ⟨i, a, b, ((labels a i).mp ai).2.2, ((labels b i).mp bi).2.2,
        ((moves x a).mp xa).2.2, ((moves y b).mp yb).2.2, ((edges a b).mp ab).2.2⟩

end YesMetaZFC.SetTheory.Internal
