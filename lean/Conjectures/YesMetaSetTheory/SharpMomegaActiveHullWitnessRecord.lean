import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullWitnessSelection

theorem Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω α β X E F zero one A c R W C T S dom G H B D j a i s b n P r x : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z;
  let J := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k;
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M);
  let witness := YesMetaZFC.SetTheory.Internal.Ssk_wit_d J ω c X zero;
  let record (w : M.Domain) (v : Fin 5 → M.Domain) : Prop :=
    ∃ T' p', YesMetaZFC.SetTheory.KPair_d M w T' p' ∧ (∀ l, M.mem (v l) T') ∧
      YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d (M := M) v p' ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M) A (v 1) (v 2) ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_swc_d k (v 0) (v 1) (v 2) (v 3) (v 4) zero a i s;
  ∀ (hw : M.IsOmega ω), M.IsOrdinal α → YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M) E α X →
    M.IsOrdinal β → YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d (M := M) E β X W →
    YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d (M := M) X E F zero one A → zero ≠ one →
    ∀ (hs : YesMetaZFC.SetTheory.Internal.Spred_d J c X A R),
      (∀ U, M.mem U X → M.TransitiveSet U → ∀ D', YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M) A U D' →
        M.mem D' X) →
      (∀ a', M.mem a' C ↔ ∃ n' P' r', YesMetaZFC.SetTheory.Internal.Ss1_formula_d J ω a' n' P' r') →
      M.IsCartesianProduct J T C ω → YesMetaZFC.SetTheory.Fseq_space_d J ω X S →
      M.IsSetFunctionFromTo J G dom X →
      (∀ p y, edge p y G ↔ YesMetaZFC.SetTheory.InnerModel.Ra_s1_select_d J ω c X zero W T S p y) →
      ∀ (hull : YesMetaZFC.SetTheory.Fc_hull_d J ω X T G ω H)
        (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d (M := M) H),
        M.TransitiveSet B → YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d J B D X A j →
        M.IsSetBijectionFromTo J j B H →
        ∀ (zeroH : M.mem zero H) (ha : YesMetaZFC.SetTheory.Internal.Ss1_formula_d J ω a n P r)
          (iw : M.mem i ω) (bw : M.mem b ω) (fs : M.IsSetFunctionFromTo J s b H),
          M.mem x X → witness a i s x →
          let aH := YesMetaZFC.SetTheory.InnerModel.rd_sformula_mem_l Z hw rud hull.1 ha.1;
          let sH := YesMetaZFC.SetTheory.InnerModel.rd_finite_seq_mem_l Z hw rud zeroH bw fs;
          let V := {y : M.Domain // M.mem y X};
          let z : V := ⟨zero, hull.2.1 zero zeroH⟩;
          let N := YesMetaZFC.SetTheory.Internal.smdl_structure_l J (X := X) (R := R) hs.1.2.1;
          let ρ : YesMetaZFC.SetTheory.Env N 4 :=
            ⟨fun l => (List.cons z (List.cons ⟨a, hull.2.1 a aH⟩
              (List.cons ⟨i, hull.2.1 i (hull.1 i iw)⟩ (List.cons ⟨s, hull.2.1 s sH⟩ List.nil)))).get l,
              fun _ => z⟩;
          let Tm := YesMetaZFC.SetTheory.Definitional.Project.Term;
          let Fm := YesMetaZFC.SetTheory.Definitional.Project.Formula 1;
          let bnd : (d : Nat) → Fin d → Tm d := @YesMetaZFC.SetTheory.Definitional.Term.bound;
          let pair : (d : Nat) → Tm d → Tm d → Tm d → Fm d := @YesMetaZFC.SetTheory.kpair0_m;
          let lift : (d n : Nat) → Tm d → Tm (d + n) := @YesMetaZFC.SetTheory.Internal.rt_lift_m;
          let base : (d : Nat) → Fm d → Fm d := @YesMetaZFC.SetTheory.InnerModel.pr_base_m;
          let boundedExists : (d : Nat) → Tm d → Fm (d + 1) → Fm d :=
            @YesMetaZFC.SetTheory.InnerModel.pr_some_m;
          let T' : Tm 8 := .bound 1;
          let body : Fm 13 :=
            .conj (base 13 (YesMetaZFC.SetTheory.Internal.rt_tuple0_m
              (fun l : Fin 5 => .bound ⟨l.val, Nat.lt_trans l.isLt (by decide)⟩) (lift 8 5 .newest)))
              (YesMetaZFC.SetTheory.InnerModel.pr_swc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
                (lift 8 5 (.bound 4)) (lift 8 5 (.bound 5)) (lift 8 5 (.bound 6)) (lift 8 5 (.bound 7)));
          let payload : Fm 8 :=
            boundedExists 8 (lift 8 0 T') (boundedExists 9 (lift 8 1 T') (boundedExists 10 (lift 8 2 T')
              (boundedExists 11 (lift 8 3 T') (boundedExists 12 (lift 8 4 T') body))));
          let φ : Fm 5 :=
            boundedExists 5 (.bound 0) (boundedExists 6 .newest (boundedExists 7 (.bound 1)
              (.conj (base 8 (pair 8 (.bound 3) (.bound 1) .newest)) payload)));
          let args (m : Nat) (index : Fin (6 + m)) : Fin 5 → Tm (6 + m) :=
            Fin.cases (bnd (6 + m) index) (fun l => bnd (6 + m) ⟨m + l.succ.succ.val, by omega⟩);
          let e : Tm 14 := .bound 9;
          let carrier : Tm 14 := .bound 3;
          let cutDomain : Tm 14 := .bound 1;
          let cutValue : Tm 14 := .newest;
          let traceValue : Tm 14 := .bound 2;
          let y : Tm 16 := (bnd 15 0).weaken;
          let allMem : (d : Nat) → Tm d → Fm (d + 1) → Fm d :=
            @YesMetaZFC.SetTheory.Definitional.Project.Formula.forallMem;
          let exMem : (d : Nat) → Tm d → Fm (d + 1) → Fm d :=
            @YesMetaZFC.SetTheory.Definitional.Project.Formula.existsMem;
          let trace : Fm 14 :=
            .conj (allMem 14 traceValue (.mem .newest carrier.weaken))
              (allMem 14 carrier (exMem 15 cutDomain.weaken
                (.conj (pair 16 .newest e.weaken.weaken y)
                  (.iff (.mem y traceValue.weaken.weaken) (.mem .newest cutValue.weaken.weaken)))));
          let order : Fm 14 :=
            .conj (YesMetaZFC.SetTheory.InnerModel.pr_cut_m cutDomain cutValue)
              (base 14 (.conj trace (YesMetaZFC.SetTheory.InnerModel.ra_osc_m
                traceValue (.bound 5) (.bound 4) carrier (.bound 7) (.bound 6))));
          let earlier : Fm 14 :=
            YesMetaZFC.SetTheory.InnerModel.pr_all_m (.bound 7)
              (.imp (base 15 (YesMetaZFC.SetTheory.InnerModel.rd_entry0_m .newest (.bound 9) (.bound 7)))
                (.neg (φ.bind (args 9 0))));
          let ψ : Fm 6 :=
            YesMetaZFC.SetTheory.Internal.rt_exists_m (d := 6) 8
              (.conj order (.conj (YesMetaZFC.SetTheory.InnerModel.pr_mem_m (.bound 8) (.bound 7))
                (.conj (φ.bind (args 8 8)) earlier)));
          ∃ (p : M.Domain) (w : V) (v : Fin 5 → M.Domain),
            M.mem w.val H ∧ edge p w.val G ∧ record w.val v ∧ (∀ l, M.mem (v l) H) ∧
            witness a i s (v 0) ∧
            (∀ y : V, YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ((ρ.push z).push y) ψ ↔
              edge p y.val G) ∧
            ∀ (y : V) (v' : Fin 5 → M.Domain), edge p y.val G → record y.val v' → v' = v := by
  exact @YesMetaZFC.SetTheory.InnerModel.momega_hull_select_witness_record_l
