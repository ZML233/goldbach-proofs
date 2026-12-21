import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessCuts
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessHull

/-! # 较早返回值的局部核验

原选择图的排除义务限制在包含该值的微层内。完整性由每个候选的向下见证提供。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ momega_active_row_iff_l {ω c X zero W T S G p x t s a i}
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (xX : M.mem x X) (tT : M.mem t T) (sS : M.mem s S)
    (tag : KPair_d M p t s) (label : KPair_d M t a i) :
    Rd_entry_d p x G ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x ∧
      ∀ y, M.mem y X → Rd_entry_d y x W → ¬ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s y := by
  refine (table p x).trans ?_
  constructor
  · rintro ⟨_, t', _, s', _, a', i', tag', label', yes, least⟩
    obtain ⟨eqt, eqs⟩ := kpair_injective_l M tag' tag
    subst t' s'
    obtain ⟨eqa, eqi⟩ := kpair_injective_l M label' label
    subst a' i'
    exact ⟨yes, least⟩
  · rintro ⟨yes, least⟩
    exact ⟨xX, t, tT, s, sS, a, i, tag, label, yes, least⟩

def Ra_momega_earlier_d (k : M.Models KP) (L S x U D Q V u a i s : M.Domain) : Prop :=
  ∀ y, M.mem y L → Rd_entry_d y x S → ¬ Ra_swc_d k y U D Q V u a i s

noncomputable def ra_momega_earlier_m {d} (L S x U D Q V u a i s : Term d) : Formula 1 d :=
  Formula.forallMem L (.imp (rd_entry0_m .newest x.weaken S.weaken)
    (.neg (ra_swc_m .newest U.weaken D.weaken Q.weaken V.weaken u.weaken a.weaken i.weaken s.weaken)))

theoremₛ ra_momega_earlier_sat_l (k : M.Models KP) {d} (ρ : Env M d) (L S x U D Q V u a i s : Term d) :
    Formula.satisfies ρ (ra_momega_earlier_m L S x U D Q V u a i s) ↔
      Ra_momega_earlier_d k (L.eval ρ) (S.eval ρ) (x.eval ρ) (U.eval ρ) (D.eval ρ) (Q.eval ρ)
        (V.eval ρ) (u.eval ρ) (a.eval ρ) (i.eval ρ) (s.eval ρ) := by
  refine (Formula.satisfies_forallMem_iff ρ L _).trans (forall_congr' fun y => ?_)
  apply imp_congr Iff.rfl
  refine (Formula.satisfies_imp_iff (ρ.push y) _ _).trans (imp_congr ?_ ?_)
  · simpa only [Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using
      (rd_entry0_sat_l k.1 (ρ.push y) .newest x.weaken S.weaken)
  · refine (Formula.satisfies_neg_iff (ρ.push y) _).trans (not_congr ?_)
    simpa only [Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using
      (ra_swc_sat_l k (ρ.push y) .newest U.weaken D.weaken Q.weaken V.weaken u.weaken a.weaken i.weaken s.weaken)

theoremₛ ra_momega_earlier_m_freeClosed {d} (L S x U D Q V u a i s : Term d)
    (hL : L.freeSupport = []) (hS : S.freeSupport = []) (hx : x.freeSupport = [])
    (hU : U.freeSupport = []) (hD : D.freeSupport = []) (hQ : Q.freeSupport = []) (hV : V.freeSupport = [])
    (hu : u.freeSupport = []) (ha : a.freeSupport = []) (hi : i.freeSupport = []) (hs : s.freeSupport = []) :
    (ra_momega_earlier_m L S x U D Q V u a i s).FreeClosed := by
  have lift (t : Term d) (h : t.freeSupport = []) : t.weaken.freeSupport = [] := by
    simpa only [Definitional.Term.weaken, Definitional.Term.freeSupport_rename] using h
  exact (Formula.forallMem_freeClosed L _).mpr ⟨hL,
    ⟨rd_entry0_m_freeClosed _ _ _ rfl (lift x hx) (lift S hS),
      ra_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl (lift U hU) (lift D hD) (lift Q hQ) (lift V hV)
        (lift u hu) (lift a ha) (lift i hi) (lift s hs)⟩⟩

set_predicate_rule Ra_momega_earlier_d := ra_momega_earlier_sat_l

theoremₛ ra_momega_earlier_delta_l {d} (L S x U D Q V u a i s : Term d) :
    (ra_momega_earlier_m L S x U D Q V u a i s).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (ra_swc_delta_l ..)))

/-- 在原良序的初段上核验实际图的一行。截面保证局部正证书可以上推，
`down` 要求每个更早值的原层真见证都能由所给共同界核验。 -/
theoremₛ momega_active_row_of_earlier_cert_l
    {ω E α X A c R zero β W T S G p t s a i n F r x b L S₀}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hX : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (ol : M.IsOrdinal b) (seg : Ra_order_value_d E b L S₀) (lX : M.mem L X) (xL : M.mem x L)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (aX : M.mem a X) (zeroX : M.mem zero X) (iw : M.mem i ω)
    (yes : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x)
    (U D Q V : {y // M.mem y X}) (cut : Ra_cut_d A U.val D.val)
    (down : ∀ y, M.mem y L → Rd_entry_d y x S₀ → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s y →
      Ra_swc_d (ZF.modelsKP Z) y U.val D.val Q.val V.val zero a i s) :
    Ra_momega_earlier_d (ZF.modelsKP Z) L S₀ x U.val D.val Q.val V.val zero a i s ↔ Rd_entry_d p x G := by
  have segEnd := ra_order_inside_l (ZF.models_kpi_l Z) ol ob seg whole lX
  have row := momega_active_row_iff_l Z table (segEnd.1 x xL) tT sS tag label
  constructor
  · intro loc
    apply row.mpr
    refine ⟨yes, fun y _ before witness => ?_⟩
    obtain ⟨yL, rowL⟩ := (segEnd.2 y x xL).mp before
    exact loc y yL rowL (down y yL rowL witness)
  · intro hit y yL rowL cert
    have yX := segEnd.1 y yL
    have before := (segEnd.2 y x xL).mpr ⟨yL, rowL⟩
    have valid := (ja_s1_witness_cert_of_cuts_l Z hw oa hX hs amen ha aX zeroX iw yX (s := s)).mpr
      ⟨U, D, Q, V, cut, cert⟩
    exact (row.mp hit).2 y yX before valid

/-- 两值查询总允许较晚值。原图选中它当且仅当较早值的真值条件为假。 -/
theoremₛ momega_active_row_later_iff_l {ω c X zero W T S G p t s a i e₀ e₁}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X) (early : Rd_entry_d e₀ e₁ W)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i)
    (e₀X : M.mem e₀ X) (e₁X : M.mem e₁ X) {P : Prop}
    (test : ∀ y, M.mem y X → (Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s y ↔ (y = e₀ ∧ P) ∨ y = e₁)) :
    Rd_entry_d p e₁ G ↔ ¬ P := by
  have row := momega_active_row_iff_l Z table e₁X tT sS tag label
  constructor
  · intro decided yes
    exact (row.mp decided).2 e₀ e₀X early ((test e₀ e₀X).mpr (.inl ⟨rfl, yes⟩))
  · intro no
    refine row.mpr ⟨(test e₁ e₁X).mpr (.inr rfl), fun y yX before witness => ?_⟩
    rcases (test y yX).mp witness with ⟨_, hit⟩ | eq
    · exact no hit
    · exact order.linear.2.1.1 e₁ e₁X (eq ▸ before)

end YesMetaZFC.SetTheory.InnerModel
