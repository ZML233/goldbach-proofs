import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMoveTreeSyntax

/-! # 从原数字树序恢复拟树的序数树序 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一阶段双射传递树序的六条规则，含后继处分叉和极限处共尾。
    序数后继与极限在原编号上使用严格树长顺序来识别。 -/
theorem it_weak_raw_tree_order_iff_l {ω α D L e T t : M.Domain}
    (ord : M.IsOrdinal α) (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α) (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) T α)
    (strict : ∀ a b x y, Rd_entry_d a x e → Rd_entry_d b y e → (Rd_entry_d a b L ↔ M.mem x y))
    (read : ∀ a b x y, Rd_entry_d a x e → Rd_entry_d b y e →
      (Rd_entry_d x y T ↔ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b)) :
    It_weak_raw_tree_order_d (kp_pair_l (ZF.modelsKP Z)) ω D L t ↔ It_order_d α T := by
  classical
  let coordinate := enum.1.1
  have eqv {a b x y : M.Domain} (ax : Rd_entry_d a x e) (byf : Rd_entry_d b y e) :
      a = b ↔ x = y := by
    constructor
    · intro eq
      subst b
      exact coordinate.1.2 a x y ax byf
    · intro eq
      subst y
      exact enum.1.2 a b x ax byf
  have succ {a b x y : M.Domain} (ax : Rd_entry_d a x e) (byf : Rd_entry_d b y e) :
      It_weak_raw_order_succ_d D L a b ↔ M.SuccessorOf y x := by
    constructor
    · intro sd w
      have one (hw : M.mem w α) : M.mem w y ↔ M.mem w x ∨ M.SameMembers w x := by
        obtain ⟨c, hc, cw⟩ := enum.2 w hw
        exact (strict c b w y cw byf).symm.trans ((sd c hc).trans
          (or_congr (strict c a w x cw ax) ((eqv cw ax).trans
            ⟨fun eq => eq ▸ fun _ => Iff.rfl, Z.1.eq_of_same_members w x⟩)))
      constructor
      · intro wy
        exact (one (ord.transitive y (coordinate.output_mem_of_pairMember byf) w wy)).mp wy
      · intro wx
        have wα : M.mem w α := wx.elim
          (ord.transitive x (coordinate.output_mem_of_pairMember ax) w)
          (fun same => (Z.1.eq_of_same_members w x same).symm ▸ coordinate.output_mem_of_pairMember ax)
        exact (one wα).mpr wx
    · intro sy c hc
      obtain ⟨w, _, cw⟩ := coordinate.2.2 c hc
      exact (strict c b w y cw byf).trans ((sy w).trans
        (or_congr (strict c a w x cw ax).symm
          ⟨fun same => (eqv cw ax).mpr (Z.1.eq_of_same_members w x same),
            fun eq => (eqv cw ax).mp eq ▸ fun _ => Iff.rfl⟩))
  have limit {b y : M.Domain} (byf : Rd_entry_d b y e) :
      It_weak_raw_order_limit_d D L b ↔ M.IsLimitOrdinal y := by
    have hy := coordinate.output_mem_of_pairMember byf
    constructor
    · rintro ⟨⟨a, ha, ab⟩, larger⟩
      obtain ⟨x, _, ax⟩ := coordinate.2.2 a ha
      refine ⟨ord.mem hy, ⟨x, (strict a b x y ax byf).mp ab⟩, ?_⟩
      intro u uy
      obtain ⟨c, hc, cu⟩ := enum.2 u (ord.transitive y hy u uy)
      obtain ⟨d, hd, cd, db⟩ := larger c hc ((strict c b u y cu byf).mpr uy)
      obtain ⟨w, _, dw⟩ := coordinate.2.2 d hd
      exact ⟨w, (strict d b w y dw byf).mp db, (strict c d u w cu dw).mp cd⟩
    · rintro ⟨_, ⟨x, xy⟩, larger⟩
      obtain ⟨a, ha, ax⟩ := enum.2 x (ord.transitive y hy x xy)
      refine ⟨⟨a, ha, (strict a b x y ax byf).mpr xy⟩, ?_⟩
      intro c hc cb
      obtain ⟨u, _, cu⟩ := coordinate.2.2 c hc
      obtain ⟨w, wy, uw⟩ := larger u ((strict c b u y cu byf).mp cb)
      obtain ⟨d, hd, dw⟩ := enum.2 w (ord.transitive y hy w wy)
      exact ⟨d, hd, (strict c d u w cu dw).mpr uw, (strict d b w y dw byf).mpr wy⟩
  have pred {c b u y : M.Domain} (cu : Rd_entry_d c u e) (byf : Rd_entry_d b y e) :
      It_pred_d T u y ↔ Rd_entry_d c b L ∧ ∀ d, M.mem d D →
        (It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t d b ↔ d = b ∨ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t d c) := by
    have atIndex (d w : M.Domain) (dw : Rd_entry_d d w e) :
        (Rd_entry_d w y T ↔ w = y ∨ Rd_entry_d w u T) ↔
          (It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t d b ↔ d = b ∨ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t d c) :=
      iff_congr (read d b w y dw byf) (or_congr (eqv dw byf).symm (read d c w u dw cu))
    constructor
    · rintro ⟨uy, all⟩
      refine ⟨(strict c b u y cu byf).mpr uy, ?_⟩
      intro d hd
      obtain ⟨w, _, dw⟩ := coordinate.2.2 d hd
      exact (atIndex d w dw).mp (all w)
    · rintro ⟨cb, all⟩
      refine ⟨(strict c b u y cu byf).mp cb, fun w => ?_⟩
      by_cases already : M.mem w α
      · obtain ⟨d, hd, dw⟩ := enum.2 w already
        exact (atIndex d w dw).mpr (all d hd)
      · constructor
        · intro wy
          exact (already (rel.2 w y wy).1).elim
        · rintro (eq | wu)
          · exact (already (eq.symm ▸ coordinate.output_mem_of_pairMember byf)).elim
          · exact (already (rel.2 w u wu).1).elim
  constructor
  · rintro ⟨⟨refl, forward, trans, chain⟩, predecessor, cofinal⟩
    refine ⟨ord, rel.1, rel.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, ax⟩ := enum.2 x hx
      exact (read a a x x ax ax).mpr (refl a ha)
    · intro x y u xy yu
      obtain ⟨a, ha, ax⟩ := enum.2 x (rel.2 x y xy).1
      obtain ⟨b, hb, byf⟩ := enum.2 y (rel.2 x y xy).2
      obtain ⟨c, hc, cu⟩ := enum.2 u (rel.2 y u yu).2
      exact (read a c x u ax cu).mpr (trans a ha b hb c hc
        ((read a b x y ax byf).mp xy) ((read b c y u byf cu).mp yu))
    · intro x y xy
      obtain ⟨a, ha, ax⟩ := enum.2 x (rel.2 x y xy).1
      obtain ⟨b, hb, byf⟩ := enum.2 y (rel.2 x y xy).2
      exact (forward a ha b hb ((read a b x y ax byf).mp xy)).elim
        (fun eq => Or.inl ((eqv ax byf).mp eq)) (fun ab => Or.inr ((strict a b x y ax byf).mp ab))
    · intro x y u xu yu
      obtain ⟨a, ha, ax⟩ := enum.2 x (rel.2 x u xu).1
      obtain ⟨b, hb, byf⟩ := enum.2 y (rel.2 y u yu).1
      obtain ⟨c, hc, cu⟩ := enum.2 u (rel.2 x u xu).2
      exact (chain a ha b hb c hc ((read a c x u ax cu).mp xu) ((read b c y u byf cu).mp yu)).elim
        (fun ab => Or.inl ((read a b x y ax byf).mpr ab)) (fun ba => Or.inr ((read b a y x byf ax).mpr ba))
    · intro x y hy sy
      obtain ⟨a, ha, ax⟩ := enum.2 x (ord.transitive y hy x sy.predecessor_mem)
      obtain ⟨b, hb, byf⟩ := enum.2 y hy
      obtain ⟨c, hc, cb, previous⟩ := predecessor a ha b hb ((succ ax byf).mpr sy)
      obtain ⟨u, _, cu⟩ := coordinate.2.2 c hc
      exact ⟨u, (pred cu byf).mpr ⟨cb, previous⟩⟩
    · intro y hy lim x xy
      obtain ⟨a, ha, ax⟩ := enum.2 x (ord.transitive y hy x xy)
      obtain ⟨b, hb, byf⟩ := enum.2 y hy
      obtain ⟨c, hc, cb, edge, above⟩ := cofinal b hb ((limit byf).mpr lim) a ha
        ((strict a b x y ax byf).mpr xy)
      obtain ⟨u, _, cu⟩ := coordinate.2.2 c hc
      exact ⟨u, (strict c b u y cu byf).mp cb, (read c b u y cu byf).mpr edge,
        above.elim (fun eq => Or.inl ((eqv ax cu).mp eq)) (fun ac => Or.inr ((strict a c x u ax cu).mp ac))⟩
  · intro order
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨x, hx, ax⟩ := coordinate.2.2 a ha
      exact (read a a x x ax ax).mp (order.refl x hx)
    · intro a ha b hb ab
      obtain ⟨x, _, ax⟩ := coordinate.2.2 a ha
      obtain ⟨y, _, byf⟩ := coordinate.2.2 b hb
      exact (order.forward x y ((read a b x y ax byf).mpr ab)).elim
        (fun eq => Or.inl ((eqv ax byf).mpr eq)) (fun xy => Or.inr ((strict a b x y ax byf).mpr xy))
    · intro a ha b hb c hc ab bc
      obtain ⟨x, _, ax⟩ := coordinate.2.2 a ha
      obtain ⟨y, _, byf⟩ := coordinate.2.2 b hb
      obtain ⟨u, _, cu⟩ := coordinate.2.2 c hc
      exact (read a c x u ax cu).mp (order.trans x y u
        ((read a b x y ax byf).mpr ab) ((read b c y u byf cu).mpr bc))
    · intro a ha b hb c hc ac bc
      obtain ⟨x, _, ax⟩ := coordinate.2.2 a ha
      obtain ⟨y, _, byf⟩ := coordinate.2.2 b hb
      obtain ⟨u, _, cu⟩ := coordinate.2.2 c hc
      exact (order.chain x y u ((read a c x u ax cu).mpr ac) ((read b c y u byf cu).mpr bc)).elim
        (fun xy => Or.inl ((read a b x y ax byf).mp xy)) (fun yx => Or.inr ((read b a y x byf ax).mp yx))
    · intro a ha b hb ab
      obtain ⟨x, _, ax⟩ := coordinate.2.2 a ha
      obtain ⟨y, hy, byf⟩ := coordinate.2.2 b hb
      obtain ⟨u, previous⟩ := order.predecessor x y hy ((succ ax byf).mp ab)
      obtain ⟨c, hc, cu⟩ := enum.2 u (ord.transitive y hy u previous.1)
      exact ⟨c, hc, (pred cu byf).mp previous⟩
    · intro b hb lim a ha ab
      obtain ⟨y, hy, byf⟩ := coordinate.2.2 b hb
      obtain ⟨x, _, ax⟩ := coordinate.2.2 a ha
      obtain ⟨u, uy, uyT, above⟩ := order.cofinal y hy ((limit byf).mp lim) x
        ((strict a b x y ax byf).mp ab)
      obtain ⟨c, hc, cu⟩ := enum.2 u (ord.transitive y hy u uy)
      exact ⟨c, hc, (strict c b u y cu byf).mpr uy, (read c b u y cu byf).mp uyT,
        above.elim (fun eq => Or.inl ((eqv ax cu).mpr eq)) (fun xu => Or.inr ((strict a c x u ax cu).mpr xu))⟩

end YesMetaZFC.SetTheory.LargeCardinal
