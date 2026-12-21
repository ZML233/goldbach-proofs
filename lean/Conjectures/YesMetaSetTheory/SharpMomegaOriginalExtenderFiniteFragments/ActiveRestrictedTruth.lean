import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 主动层的双谓词有界真值

序列成员与顶测度测试有各自的语法和解释。项用外部有限槽表示。
在层内取一个传递的赋值界，并用一个集合限制查找的配对标签。因为每个槽值
都有标签，否定和有界全称也能直接在原主动谓词上核验。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

inductive MomegaBounded : Nat → Type where
  | pure {d} (p : Formula 1 d) (bounded : p.IsDelta0) (closed : p.FreeClosed) : MomegaBounded d
  | sequence {d} (x : Fin d) : MomegaBounded d
  | measure {d} (a T : Fin d) : MomegaBounded d
  | neg {d} (p : MomegaBounded d) : MomegaBounded d
  | conj {d} (p q : MomegaBounded d) : MomegaBounded d
  | disj {d} (p q : MomegaBounded d) : MomegaBounded d
  | all {d} (s : Fin d) (p : MomegaBounded (d + 1)) : MomegaBounded d
  | some {d} (s : Fin d) (p : MomegaBounded (d + 1)) : MomegaBounded d

def MomegaBounded.sat (seq : M.Domain → Prop) (top : M.Domain → M.Domain → Prop) :
    {d : Nat} → MomegaBounded d → Env M d → Prop
  | _, .pure p _ _, ρ => Formula.satisfies ρ p
  | _, .sequence x, ρ => seq (ρ.bound x)
  | _, .measure a T, ρ => top (ρ.bound a) (ρ.bound T)
  | _, .neg p, ρ => ¬ p.sat seq top ρ
  | _, .conj p q, ρ => p.sat seq top ρ ∧ q.sat seq top ρ
  | _, .disj p q, ρ => p.sat seq top ρ ∨ q.sat seq top ρ
  | _, .all s p, ρ => ∀ x, M.mem x (ρ.bound s) → p.sat seq top (ρ.push x)
  | _, .some s p, ρ => ∃ x, M.mem x (ρ.bound s) ∧ p.sat seq top (ρ.push x)

def Momega_sequence_tag_d (A zero x : M.Domain) : Prop :=
  ∃ p, KPair_d M p zero x ∧ M.mem p A

def Momega_measure_tag_d (A one a T : M.Domain) : Prop :=
  ∃ q p, KPair_d M q a T ∧ KPair_d M p one q ∧ M.mem p A

theoremₛ Momega_active_predicate_d.sequence_tag_l (k : M.Models KP) {X E F zero one A x}
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (closed : Rd_closed_d X) (zeroX : M.mem zero X) (xX : M.mem x X) :
    Momega_sequence_tag_d A zero x ↔ M.mem x E := by
  constructor
  · rintro ⟨p, pair, mark⟩
    exact (active.sequence_l ne ((active p).mp mark).1 xX pair).mp mark
  · intro hit
    obtain_dep ⟨p, pair⟩ := (kp_pair_l k).total zero x
    have hp := closed .opair zero x zero zeroX xX zeroX p (rd_opair_value_l k.1 pair)
    exact ⟨p, pair, (active.sequence_l ne hp xX pair).mpr hit⟩

theoremₛ Momega_active_predicate_d.measure_tag_l (k : M.Models KP) {X E F zero one A a T}
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (closed : Rd_closed_d X) (oneX : M.mem one X) (aX : M.mem a X) (TX : M.mem T X) :
    Momega_measure_tag_d A one a T ↔ ∃ U, Rd_entry_d a U F ∧ M.mem T U := by
  constructor
  · rintro ⟨q, p, pair, tag, mark⟩
    rcases ((active p).mp mark).2 with ⟨x, _, _, bad⟩ | ⟨b, S, r, U, _, _, sameTag, samePair, row, hit⟩
    · exact (ne (kpair_injective_l M bad tag).1).elim
    · obtain rfl := (kpair_injective_l M sameTag tag).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M samePair pair
      exact ⟨U, row, hit⟩
  · rintro ⟨U, row, hit⟩
    let I := kp_pair_l k
    obtain_dep ⟨q, pair⟩ := I.total a T
    have qX := closed .opair a T a aX TX aX q (rd_opair_value_l k.1 pair)
    obtain_dep ⟨p, tag⟩ := I.total one q
    have pX := closed .opair one q one oneX qX oneX p (rd_opair_value_l k.1 tag)
    exact ⟨q, p, pair, tag, (active p).mpr ⟨pX, Or.inr ⟨a, T, q, U, aX, TX, tag, pair, row, hit⟩⟩⟩

variable (ext : Extensional M) in
set_predicate Momega_read_bounds_d / momega_read_bounds_m (U P zero one) in M using ext :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧
    (∀ x ∈ U, ∃ p ∈ P, kpair0_sat_l(p, zero, x)) ∧
    (∀ a ∈ U, ∀ T ∈ U, ∃ q ∈ P, ∃ p ∈ P, kpair0_sat_l(q, a, T) ∧ kpair0_sat_l(p, one, q))⟫

theoremₛ momega_read_bounds_delta_l {d} (U P zero one : Term d) :
    (momega_read_bounds_m U P zero one).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj
    (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))
    (.forallMem _ (.forallMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))))))

private noncomputable def pr_momega_sequence_m {d} (z P x : Term d) : Formula 1 d :=
  pr_some_m P (.conj (pr_base_m (kpair0_m .newest z.weaken x.weaken)) (.mem .newest .newest))

private noncomputable def pr_momega_measure_m {d} (o P a T : Term d) : Formula 1 d :=
  let support := (Definitional.Term.newest : Term (d + 1)).weaken
  pr_some_m P (pr_some_m P.weaken
    (.conj (pr_base_m (kpair0_m support a.weaken.weaken T.weaken.weaken))
      (.conj (pr_base_m (kpair0_m .newest o.weaken.weaken support)) (.mem .newest .newest))))

noncomputable def MomegaBounded.compile :
    {n d : Nat} → MomegaBounded n → (Fin n → Term d) → Term d → Term d → Term d → Formula 1 d
  | _, _, .pure p _ _, args, _, _, _ => pr_base_m (p.bind args)
  | _, _, .sequence x, args, zero, _, P => pr_momega_sequence_m zero P (args x)
  | _, _, .measure a T, args, _, one, P => pr_momega_measure_m one P (args a) (args T)
  | _, _, .neg p, args, zero, one, P => .neg (p.compile args zero one P)
  | _, _, .conj p q, args, zero, one, P => .conj (p.compile args zero one P) (q.compile args zero one P)
  | _, _, .disj p q, args, zero, one, P => .disj (p.compile args zero one P) (q.compile args zero one P)
  | _, _, .all s p, args, zero, one, P => pr_all_m (args s)
      (p.compile (Term.liftSubstitution args) zero.weaken one.weaken P.weaken)
  | _, _, .some s p, args, zero, one, P => pr_some_m (args s)
      (p.compile (Term.liftSubstitution args) zero.weaken one.weaken P.weaken)

theoremₛ MomegaBounded.compile_delta_l {n d} (p : MomegaBounded n)
    (args : Fin n → Term d) (z o P : Term d) : Pr_delta_d (p.compile args z o P) := by
  induction p generalizing d with
  | pure p h _ => exact .pure (h.bind_l args)
  | sequence x => exact .some _ (.conj (.pure (kpair0_delta_l ..)) (.predicate _))
  | measure a T =>
    exact .some _ (.some _ (.conj (.pure (kpair0_delta_l ..)) (.conj (.pure (kpair0_delta_l ..)) (.predicate _))))
  | neg p ih => exact .neg (ih ..)
  | conj p q ih jh => exact .conj (ih ..) (jh ..)
  | disj p q ih jh => exact .disj (ih ..) (jh ..)
  | all s p ih => exact .all _ (ih ..)
  | some s p ih => exact .some _ (ih ..)

private theoremₛ pr_momega_some_closed_l {d} {s : Term d} {p : Formula 1 (d + 1)}
    (hs : s.freeSupport = []) (hp : p.FreeClosed) : (pr_some_m s p).FreeClosed :=
  ⟨pr_mem_closed_l _ _ rfl (by simpa only [Definitional.Term.freeSupport_weaken] using hs), hp⟩

private theoremₛ momega_lift_closed_l {n d} {args : Fin n → Term d}
    (closed : ∀ i, (args i).freeSupport = []) :
    ∀ i, (Term.liftSubstitution args i).freeSupport = [] :=
  Fin.cases rfl (fun i => (Definitional.Term.freeSupport_weaken (args i)).trans (closed i))

theoremₛ MomegaBounded.compile_closed_l {n d} (p : MomegaBounded n)
    (args : Fin n → Term d) (z o P : Term d)
    (ha : ∀ i, (args i).freeSupport = []) (hz : z.freeSupport = [])
    (ho : o.freeSupport = []) (hP : P.freeSupport = []) : (p.compile args z o P).FreeClosed := by
  induction p generalizing d with
  | pure p _ cp =>
    exact pr_base_closed_l _ ((Definitional.Formula.freeClosed_bind_iff_of_closed args ha p).mpr cp)
  | sequence x =>
    exact pr_momega_some_closed_l hP ⟨pr_base_closed_l _
      (kpair0_m_freeClosed _ _ _ rfl (by simpa using hz) (by simpa using ha x)), rfl, rfl⟩
  | measure a T =>
    exact pr_momega_some_closed_l hP (pr_momega_some_closed_l (by simpa using hP)
      ⟨pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl (by simpa using ha a) (by simpa using ha T)),
        pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl (by simpa using ho) rfl), rfl, rfl⟩)
  | neg p ih => exact ih args z o P ha hz ho hP
  | conj p q ih jh => exact ⟨ih args z o P ha hz ho hP, jh args z o P ha hz ho hP⟩
  | disj p q ih jh => exact ⟨ih args z o P ha hz ho hP, jh args z o P ha hz ho hP⟩
  | all s p ih =>
    exact pr_all_closed_l _ _ (ha s)
      (ih _ _ _ _ (momega_lift_closed_l ha) (by simpa using hz) (by simpa using ho) (by simpa using hP))
  | some s p ih =>
    exact pr_momega_some_closed_l (ha s)
      (ih _ _ _ _ (momega_lift_closed_l ha) (by simpa using hz) (by simpa using ho) (by simpa using hP))

section Read

variable (k : M.Models KP)
variable {c X A R : M.Domain} (hs : Spred_d (kp_pair_l k) c X A R)

private theoremₛ pr_momega_some_sat_l {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (s : Term d) (p : Formula 1 (d + 1)) :
    Formula.satisfies ρ (pr_some_m s p) ↔
      ∃ x : {v // M.mem v X}, M.mem x.val (s.eval ρ).val ∧ Formula.satisfies (ρ.push x) p := by
  rw [pr_some_m, Formula.satisfies_exists_iff]
  refine exists_congr fun (x : {v // M.mem v X}) => ?_
  rw [Formula.satisfies_conj_iff]
  refine and_congr (Iff.trans (pr_mem_sat_l (kp_pair_l k) k hs (ρ.push x) .newest s.weaken) ?_) Iff.rfl
  have hx : ((Definitional.Term.newest : Term (d + 1)).eval (ρ.push x)).val = x.val :=
    congrArg Subtype.val (Definitional.Term.eval_newest ρ x)
  have hs' : (s.weaken.eval (ρ.push x)).val = (s.eval ρ).val :=
    congrArg Subtype.val (Definitional.Term.eval_weaken ρ x s)
  rw [hx, hs']

private theoremₛ pr_momega_pair_sat_l (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (p x y : Term d) :
    Formula.satisfies ρ (pr_base_m (kpair0_m p x y)) ↔
      KPair_d M (p.eval ρ).val (x.eval ρ).val (y.eval ρ).val := by
  exact (pr_base_sat_l (kp_pair_l k) k hs tr ρ _ (kpair0_delta_l ..)).trans (by
    rw [kpair0_sat_l k.1, pr_eval_l (kp_pair_l k) (hs := hs), pr_eval_l (kp_pair_l k) (hs := hs), pr_eval_l (kp_pair_l k) (hs := hs)])

private theoremₛ pr_momega_mark_sat_l {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (x : Term d) :
    Formula.satisfies ρ (.mem x x) ↔ M.mem (x.eval ρ).val A := by
  rw [Formula.satisfies_mem_iff]
  exact (spred_read_l (kp_pair_l k) k hs (x.eval ρ).val (x.eval ρ).val).1

private theoremₛ momega_old_value_l {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (x : {v // M.mem v X}) (t : Term d) :
    (t.weaken.eval (ρ.push x)).val = (t.eval ρ).val :=
  congrArg Subtype.val (Definitional.Term.eval_weaken ρ x t)

private theoremₛ momega_new_value_l {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (x : {v // M.mem v X}) :
    ((Definitional.Term.newest : Term (d + 1)).eval (ρ.push x)).val = x.val :=
  congrArg Subtype.val (Definitional.Term.eval_newest ρ x)

private theoremₛ pr_momega_sequence_sat_l (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (z P x : Term d)
    (cover : ∃ p, M.mem p (P.eval ρ).val ∧ KPair_d M p (z.eval ρ).val (x.eval ρ).val) :
    Formula.satisfies ρ (pr_momega_sequence_m z P x) ↔
      Momega_sequence_tag_d A (z.eval ρ).val (x.eval ρ).val := by
  simp only [pr_momega_sequence_m, pr_momega_some_sat_l k hs, Formula.satisfies_conj_iff,
    pr_momega_pair_sat_l k hs tr, pr_momega_mark_sat_l k hs]
  have read (p : {v // M.mem v X}) :
      (KPair_d M ((Definitional.Term.newest : Term (d + 1)).eval (ρ.push p)).val
        (z.weaken.eval (ρ.push p)).val (x.weaken.eval (ρ.push p)).val ∧
        M.mem ((Definitional.Term.newest : Term (d + 1)).eval (ρ.push p)).val A) ↔
      KPair_d M p.val (z.eval ρ).val (x.eval ρ).val ∧ M.mem p.val A := by
    rw [momega_new_value_l k hs ρ p, momega_old_value_l k hs ρ p z, momega_old_value_l k hs ρ p x]
  refine (exists_congr (fun p => and_congr Iff.rfl (read p))).trans ?_
  constructor
  · rintro ⟨p, _, pair, mark⟩
    exact ⟨p.val, pair, mark⟩
  · rintro ⟨p, pair, mark⟩
    obtain ⟨q, qP, tag⟩ := cover
    have eq := kpair_unique_l M k.1 pair tag
    exact ⟨⟨q, tr (P.eval ρ).val (P.eval ρ).property q qP⟩, qP, tag, eq ▸ mark⟩

private theoremₛ pr_momega_measure_sat_l (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (o P a T : Term d)
    (cover : ∃ q, M.mem q (P.eval ρ).val ∧ ∃ p, M.mem p (P.eval ρ).val ∧
      KPair_d M q (a.eval ρ).val (T.eval ρ).val ∧ KPair_d M p (o.eval ρ).val q) :
    Formula.satisfies ρ (pr_momega_measure_m o P a T) ↔
      Momega_measure_tag_d A (o.eval ρ).val (a.eval ρ).val (T.eval ρ).val := by
  simp only [pr_momega_measure_m, pr_momega_some_sat_l k hs, Formula.satisfies_conj_iff,
    pr_momega_pair_sat_l k hs tr, pr_momega_mark_sat_l k hs]
  let support := (Definitional.Term.newest : Term (d + 1)).weaken
  have read (q p : {v // M.mem v X}) :
      (let σ := (ρ.push q).push p
       KPair_d M (support.eval σ).val (a.weaken.weaken.eval σ).val (T.weaken.weaken.eval σ).val ∧
         KPair_d M ((Definitional.Term.newest : Term (d + 2)).eval σ).val
           (o.weaken.weaken.eval σ).val (support.eval σ).val ∧
         M.mem ((Definitional.Term.newest : Term (d + 2)).eval σ).val A) ↔
      KPair_d M q.val (a.eval ρ).val (T.eval ρ).val ∧ KPair_d M p.val (o.eval ρ).val q.val ∧ M.mem p.val A := by
    have qValue : (support.eval ((ρ.push q).push p)).val = q.val :=
      (momega_old_value_l k hs (ρ.push q) p _).trans (momega_new_value_l k hs ρ q)
    have old (t : Term d) : (t.weaken.weaken.eval ((ρ.push q).push p)).val = (t.eval ρ).val :=
      (momega_old_value_l k hs (ρ.push q) p t.weaken).trans (momega_old_value_l k hs ρ q t)
    dsimp only
    rw [qValue, momega_new_value_l k hs (ρ.push q) p, old a, old T, old o]
  have member (q p : {v // M.mem v X}) :
      M.mem p.val (P.weaken.eval (ρ.push q)).val ↔ M.mem p.val (P.eval ρ).val :=
    Iff.of_eq (congrArg (M.mem p.val) (momega_old_value_l k hs ρ q P))
  constructor
  · rintro ⟨q, _, p, _, hit⟩
    obtain ⟨pair, tag, mark⟩ := (read q p).mp hit
    exact ⟨q.val, p.val, pair, tag, mark⟩
  · rintro ⟨q, p, pair, tag, mark⟩
    obtain ⟨q', hq, p', hp, coverPair, coverTag⟩ := cover
    have sameSupport := kpair_unique_l M k.1 pair coverPair
    have alignedTag : KPair_d M p (o.eval ρ).val q' := sameSupport ▸ tag
    have sameTag := kpair_unique_l M k.1 alignedTag coverTag
    have inside : ∀ v, M.mem v (P.eval ρ).val → M.mem v X :=
      tr (P.eval ρ).val (P.eval ρ).property
    let qX : {v // M.mem v X} := ⟨q', inside q' hq⟩
    let pX : {v // M.mem v X} := ⟨p', inside p' hp⟩
    have hit : KPair_d M qX.val (a.eval ρ).val (T.eval ρ).val ∧
        KPair_d M pX.val (o.eval ρ).val qX.val ∧ M.mem pX.val A :=
      ⟨coverPair, coverTag, Eq.mp (congrArg (fun x : M.Domain => M.mem x A) sameTag) mark⟩
    exact ⟨qX, hq, pX, (member qX pX).mpr hp, (read qX pX).mpr hit⟩

/-- 编译后的实参仍由当前赋值读取，进入量词时只扩充一个槽。 -/
noncomputable def momega_query_env_l {n d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (args : Fin n → Term d) : Env M n :=
  ⟨fun i => ((args i).eval ρ).val, fun i => (ρ.free i).val⟩

private theoremₛ momega_query_env_push_l {n d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (args : Fin n → Term d)
    (x : {v // M.mem v X}) :
    momega_query_env_l k hs (ρ.push x) (Term.liftSubstitution args) =
      (momega_query_env_l k hs ρ args).push x.val := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun i => congrArg Subtype.val (Definitional.Term.eval_weaken ρ x (args i)))), rfl⟩

private theoremₛ momega_query_members_push_l {n d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (args : Fin n → Term d)
    (x : {v // M.mem v X}) (U : M.Domain) (hx : M.mem x.val U)
    (inside : ∀ i, M.mem ((args i).eval ρ).val U) :
    ∀ i, M.mem ((Term.liftSubstitution args i).eval (ρ.push x)).val U := by
  have members : ∀ i, M.mem (((momega_query_env_l k hs ρ args).push x.val).bound i) U :=
    Fin.cases hx inside
  exact Eq.mpr (congrArg (fun η : Env M (n + 1) => ∀ i, M.mem (η.bound i) U)
    (momega_query_env_push_l k hs ρ args x)) members

theoremₛ MomegaBounded.compile_sat_l (tr : M.TransitiveSet X)
    {seq : M.Domain → Prop} {top : M.Domain → M.Domain → Prop}
    {zero one : M.Domain}
    (readSeq : ∀ x, M.mem x X → (Momega_sequence_tag_d A zero x ↔ seq x))
    (readTop : ∀ a T, M.mem a X → M.mem T X → (Momega_measure_tag_d A one a T ↔ top a T))
    {n} (p : MomegaBounded n) : ∀ {d}
      (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (args : Fin n → Term d)
      (z o P : Term d) (U : M.Domain),
      (z.eval ρ).val = zero → (o.eval ρ).val = one →
      Momega_read_bounds_d U (P.eval ρ).val zero one →
      (∀ i, M.mem ((args i).eval ρ).val U) →
      (Formula.satisfies ρ (p.compile args z o P) ↔ p.sat seq top (momega_query_env_l k hs ρ args)) := by
  induction p with
  | pure p bounded _ =>
    intro d ρ args z o P U hz ho hb inside
    change Formula.satisfies ρ (pr_base_m (p.bind args)) ↔ _
    refine (pr_base_sat_l (kp_pair_l k) k hs tr ρ _ (bounded.bind_l args)).trans ?_
    rw [Formula.satisfies_bind]
    have env : Definitional.Env.substitute (pr_env_l (kp_pair_l k) (hs := hs) ρ) args =
        momega_query_env_l k hs ρ args := by
      rw [Env.mk.injEq]
      refine ⟨funext (fun i => ?_), rfl⟩
      change (args i).eval (pr_env_l (kp_pair_l k) (hs := hs) ρ) = ((args i).eval ρ).val
      exact pr_eval_l (kp_pair_l k) (hs := hs) ρ (args i)
    rw [env] <;> rfl
  | sequence x =>
    intro d ρ args z o P U hz ho hb inside
    change Formula.satisfies ρ (pr_momega_sequence_m z P (args x)) ↔ seq ((args x).eval ρ).val
    have cover := hb.2.1 _ (inside x)
    rw [← hz] at cover
    refine (pr_momega_sequence_sat_l k hs tr ρ z P (args x) cover).trans ?_
    rw [hz]
    exact readSeq _ ((args x).eval ρ).property
  | measure a T =>
    intro d ρ args z o P U hz ho hb inside
    change Formula.satisfies ρ (pr_momega_measure_m o P (args a) (args T)) ↔
      top ((args a).eval ρ).val ((args T).eval ρ).val
    have cover := hb.2.2 _ (inside a) _ (inside T)
    rw [← ho] at cover
    refine (pr_momega_measure_sat_l k hs tr ρ o P (args a) (args T) cover).trans ?_
    rw [ho]
    exact readTop _ _ ((args a).eval ρ).property ((args T).eval ρ).property
  | neg p ih =>
    intro d ρ args z o P U hz ho hb inside
    exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ args z o P U hz ho hb inside))
  | conj p q ih jh =>
    intro d ρ args z o P U hz ho hb inside
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr (ih ρ args z o P U hz ho hb inside) (jh ρ args z o P U hz ho hb inside))
  | disj p q ih jh =>
    intro d ρ args z o P U hz ho hb inside
    exact (Formula.satisfies_disj_iff ..).trans
      (or_congr (ih ρ args z o P U hz ho hb inside) (jh ρ args z o P U hz ho hb inside))
  | all s p ih =>
    intro d ρ args z o P U hz ho hb inside
    have read (x : {v // M.mem v X}) (hx : M.mem x.val ((args s).eval ρ).val) :
        Formula.satisfies (ρ.push x)
          (p.compile (Term.liftSubstitution args) z.weaken o.weaken P.weaken) ↔
        p.sat seq top ((momega_query_env_l k hs ρ args).push x.val) := by
      rw [← momega_query_env_push_l k hs ρ args x]
      have bound := Eq.mpr (congrArg (fun v => Momega_read_bounds_d U v zero one)
        (momega_old_value_l k hs ρ x P)) hb
      exact ih (ρ.push x) (Term.liftSubstitution args) z.weaken o.weaken P.weaken U
        ((momega_old_value_l k hs ρ x z).trans hz) ((momega_old_value_l k hs ρ x o).trans ho) bound
        (momega_query_members_push_l k hs ρ args x U (hb.1 _ (inside s) _ hx) inside)
    refine (pr_all_sat_l (kp_pair_l k) k hs ρ (args s) _).trans ⟨?_, ?_⟩
    · intro h x hx
      let v : {v // M.mem v X} := ⟨x, tr _ ((args s).eval ρ).property x hx⟩
      exact (read v hx).mp (h v hx)
    · intro h x hx
      exact (read x hx).mpr (h x.val hx)
  | some s p ih =>
    intro d ρ args z o P U hz ho hb inside
    have read (x : {v // M.mem v X}) (hx : M.mem x.val ((args s).eval ρ).val) :
        Formula.satisfies (ρ.push x)
          (p.compile (Term.liftSubstitution args) z.weaken o.weaken P.weaken) ↔
        p.sat seq top ((momega_query_env_l k hs ρ args).push x.val) := by
      rw [← momega_query_env_push_l k hs ρ args x]
      have bound := Eq.mpr (congrArg (fun v => Momega_read_bounds_d U v zero one)
        (momega_old_value_l k hs ρ x P)) hb
      exact ih (ρ.push x) (Term.liftSubstitution args) z.weaken o.weaken P.weaken U
        ((momega_old_value_l k hs ρ x z).trans hz) ((momega_old_value_l k hs ρ x o).trans ho) bound
        (momega_query_members_push_l k hs ρ args x U (hb.1 _ (inside s) _ hx) inside)
    refine (pr_momega_some_sat_l k hs ρ (args s) _).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x.val, hx, (read x hx).mp h⟩
    · rintro ⟨x, hx, h⟩
      let v : {v // M.mem v X} := ⟨x, tr _ ((args s).eval ρ).property x hx⟩
      exact ⟨v, hx, (read v hx).mpr h⟩

end Read

end YesMetaZFC.SetTheory.InnerModel
