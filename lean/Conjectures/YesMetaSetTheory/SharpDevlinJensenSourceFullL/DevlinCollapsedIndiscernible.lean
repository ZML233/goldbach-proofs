import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullTermCofinality
import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import YesMetaZFC.Model.SetTheory.EM.TailRegression

/-! # Internal formula truth on the collapsed Devlin coordinates -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C B : M.Domain}
variable {hn : Nonempty {x // M.mem x C}} {hb : Nonempty {x // M.mem x B}}

private theoremₛ sharp_empty_image_l {U V : Structure.{u}} {g : U.Domain → V.Domain}
    (el : Pe_d g) (u : U.Domain) (empty : ∀ x, ¬ U.mem x u) :
    ∀ y, ¬ V.mem y (g u) := by
  let ρ : Env U 1 := ⟨fun _ => u, fun _ => u⟩
  let φ : Formula 1 1 := Formula.isEmpty .newest
  exact (Formula.satisfies_isEmpty_iff (image_env_l g ρ) .newest).mp
    ((el φ (Formula.isEmpty_freeClosed _ rfl) ρ).mp
      ((Formula.satisfies_isEmpty_iff ρ .newest).mpr empty))

/-- A pair of increasing blocks in the actual collapse has equal original
    internal formula truth. Apply the original tail moves in the original Jensen
    model, then use the same elementary inverse to compare the filled assignments. -/
theoremₛ sharp_projected_tail_indiscernible_l
    {ω c R D H V : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R) (trC : M.TransitiveSet C) (trB : M.TransitiveSet B)
    (dB : M.mem D B) (empty : ∀ x, ¬ M.mem x D)
    (inB : M.MemberSubset V B)
    (lift : ((rt_model_l B hb)).Domain → ((rt_model_l C hn)).Domain) (el : Pe_d lift)
    (mem : ∀ x y : ((rt_model_l B hb)).Domain, M.mem x.val y.val ↔ M.mem (lift x).val (lift y).val)
    (tail : ∀ x, M.mem x.val V → M.mem (lift x).val H)
    (inC : M.MemberSubset H C) (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (next : ∀ x, M.mem x H → ∃ y, M.mem y H ∧ M.mem x y)
    (moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H)) :
    Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c B D D V := by
  intro a l F r n m p s t ha hnω hm hp hs ht si ti
  obtain_dep ⟨d, nd⟩ := standard n hnω
  cases d with
  | zero =>
    have same := hs.ext_l Z.1 ht (fun i hi => (nd i hi).elim)
    simpa only [same]
  | succ d =>
    let bottom : ((rt_model_l B hb)).Domain := ⟨D, dB⟩
    obtain_dep ⟨xs, sx, xV⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nd (fn0_function_l (ZF.modelsKP Z) hs)
    obtain_dep ⟨ys, sy, yV⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nd (fn0_function_l (ZF.modelsKP Z) ht)
    let x (i : Fin (d + 1)) : ((rt_model_l B hb)).Domain := ⟨xs i, inB _ (xV i)⟩
    let y (i : Fin (d + 1)) : ((rt_model_l B hb)).Domain := ⟨ys i, inB _ (yV i)⟩
    let left := lift ∘ x
    let right := lift ∘ y
    have inLeft (i : Fin (d + 1)) : M.mem (left i).val H := tail _ (xV i)
    have inRight (i : Fin (d + 1)) : M.mem (right i).val H := tail _ (yV i)
    have order {g : Fin (d + 1) → M.Domain} {v : M.Domain}
        (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) g v) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) v n)
        (i j : Fin (d + 1)) (ij : i.val < j.val) : M.mem (g i) (g j) := by
      obtain_dep ⟨u, hu⟩ := num_exists_l (ZF.modelsKP Z) i.val
      obtain_dep ⟨w, hw'⟩ := num_exists_l (ZF.modelsKP Z) j.val
      exact inc.2 u (num_lt_l Z.1 hu nd i.isLt) w (num_lt_l Z.1 hw' nd j.isLt)
        (num_lt_l Z.1 hu hw' ij) _ _
        ((seq.entries u _).mpr ⟨i, hu, rfl⟩) ((seq.entries w _).mpr ⟨j, hw', rfl⟩)
    let both : Fin (d + 1 + (d + 1)) → M.Domain :=
      Fin.addCases (fun i => (left i).val) (fun i => (right i).val)
    have bothIn (i : Fin (d+1 + (d+1))) : M.mem (both i) H := by
      refine Fin.addCases (motive := fun h => M.mem (both h) H) ?_ ?_ i
      · intro h
        simpa only [both, Fin.addCases_left] using inLeft h
      · intro h
        simpa only [both, Fin.addCases_right] using inRight h
    obtain_dep ⟨start, startIn, above⟩ := sharp_finite_upper_l (ZF.modelsKP Z) ord
      ⟨(left 0).val, inLeft 0⟩ next both bothIn
    obtain_dep ⟨zs, startZ, zH, zi⟩ := em_tail_exists_l ord next d startIn
    let z (i : Fin (d + 1)) : ((rt_model_l C hn)).Domain := ⟨zs i, inC _ (zH i)⟩
    have belowZ (w : ((rt_model_l C hn)).Domain) (i : Fin (d + 1)) (h : M.mem w.val start) :
        ((rt_model_l C hn)).mem w (z i) := by
      change M.mem w.val (zs i)
      by_cases e : i = 0
      · rw [(congrArg zs e).trans startZ]
        exact h
      · have pos : (0 : Fin (d + 1)) < i :=
          Nat.pos_of_ne_zero (fun hz => e (Fin.ext hz))
        have startBelow : M.mem start (zs i) := startZ ▸ zi 0 i pos
        exact (ord _ (zH i)).transitive start startBelow w.val h
    have liftLeft (i : Fin (d + 1)) : ((rt_model_l C hn)).mem (left i) (z i) := by
      apply belowZ
      simpa only [both, Fin.addCases_left] using above (i.castAdd (d + 1))
    have liftRight (i : Fin (d + 1)) : ((rt_model_l C hn)).mem (right i) (z i) := by
      apply belowZ
      simpa only [both, Fin.addCases_right] using above (i.natAdd (d + 1))
    have trans (w : ((rt_model_l C hn)).Domain) (hw' : M.mem w.val H) : ((rt_model_l C hn)).TransitiveSet w :=
      fun v hv u hu => (ord _ hw').transitive v.val hv u.val hu
    obtain_dep ⟨e, ee, moveLeft, _⟩ := moves.move_block_l left z inLeft zH
      (fun i j ij => (mem _ _).mp (order sx si i j ij)) zi liftLeft
      (fun i => trans (left i) (inLeft i))
    obtain_dep ⟨f, ef, moveRight, _⟩ := moves.move_block_l right z inRight zH
      (fun i j ij => (mem _ _).mp (order sy ti i j ij)) zi liftRight
      (fun i => trans (right i) (inRight i))
    have emptyLift := sharp_empty_image_l el bottom (fun v => empty v.val)
    have fixedE : e (lift bottom) = lift bottom :=
      (rt_model_ext_l Z.1 trC hn).eq_of_same_members _ _ (fun w =>
        iff_of_false (sharp_empty_image_l ee (lift bottom) emptyLift w) (emptyLift w))
    have fixedF : f (lift bottom) = lift bottom :=
      (rt_model_ext_l Z.1 trC hn).eq_of_same_members _ _ (fun w =>
        iff_of_false (sharp_empty_image_l ef (lift bottom) emptyLift w) (emptyLift w))
    let V₀ (u v : M.Domain) : Prop := ∀ (hu : M.mem u B) (hv : M.mem v B),
      e (lift ⟨u, hu⟩) = f (lift ⟨v, hv⟩)
    have atDefault : V₀ D D := fun _ _ => fixedE.trans fixedF.symm
    have param i u v (iu : Rd_entry_d i u s) (iv : Rd_entry_d i v t) : V₀ u v := by
      obtain_dep ⟨j, nj, rfl⟩ := (sx.entries i u).mp iu
      obtain_dep ⟨j', nj', rfl⟩ := (sy.entries i v).mp iv
      have same : j' = j := Fin.ext (num_injective_l (ZF.modelsKP Z) nj' nj)
      subst j'
      exact fun _ _ => (moveLeft j).trans (moveRight j).symm
    have compare {b : Nat} (φ : Formula 1 b) (cl : φ.FreeClosed)
        (ρ τ : Env ((rt_model_l B hb)) b) (agree : ∀ i, V₀ (ρ.bound i).val (τ.bound i).val) :
        Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
      have env : (image_env_l e (image_env_l lift ρ)).bound =
          (image_env_l f (image_env_l lift τ)).bound :=
        funext fun i => agree i (ρ.bound i).property (τ.bound i).property
      exact (el φ cl ρ).trans ((ee φ cl (image_env_l lift ρ)).trans
        ((Formula.closed_env_l φ cl env).trans
         ((ef φ cl (image_env_l lift τ)).symm.trans ((el φ cl τ).symm))))
    let sf := fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l inB)
    let tf := fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l inB)
    obtain_dep ⟨v, sv, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf dB
    obtain_dep ⟨w, tw, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) tf dB
    obtain_dep ⟨b, rb⟩ := standard r (hw.transitive (ZF.modelsKP Z) l ha.2.1.1 r ha.2.2)
    have equivalent : Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a v ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a w :=
      ssat_fill_elementary_l Z src src trB trB (nc := hb) (nx := hb)
        (V := V₀) compare ha rb nd sf tf sv tw dB dB atDefault param
    let pf := fn0_function_l (ZF.modelsKP Z) hp
    have noIndex (i : M.Domain) (hi : M.mem i m) : False := by
      obtain_dep ⟨j, hj, _⟩ := pf.2.2 i hi
      exact empty j hj
    have tailParams : Fs_tail_d (kp_pair_l (ZF.modelsKP Z)) n m s p := ⟨pf.1.1, fun i j =>
      ⟨fun edge => (noIndex i (pf.input_mem_of_pairMember edge)).elim,
        fun edge => (noIndex i edge.1).elim⟩⟩
    have tailParams' : Fs_tail_d (kp_pair_l (ZF.modelsKP Z)) n m t p := ⟨pf.1.1, fun i j =>
      ⟨fun edge => (noIndex i (pf.input_mem_of_pairMember edge)).elim,
        fun edge => (noIndex i edge.1).elim⟩⟩
    have cutS : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sf.1.1, fun i j =>
      ⟨fun edge => ⟨sf.input_mem_of_pairMember edge, edge⟩, And.right⟩⟩
    have cutT : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) t t n := ⟨tf.1.1, fun i j =>
      ⟨fun edge => ⟨tf.input_mem_of_pairMember edge, edge⟩, And.right⟩⟩
    have add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) n n m := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) noIndex).mpr rfl
    exact (mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm pf hnω add sf cutS tailParams sv).trans
      (equivalent.trans (mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm pf hnω add tf cutT tailParams' tw).symm)

end YesMetaZFC.SetTheory.InnerModel
