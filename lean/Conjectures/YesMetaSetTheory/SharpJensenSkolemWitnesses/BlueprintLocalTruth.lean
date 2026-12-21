import YesMetaZFC.Model.SetTheory.EM.BlueprintLongQuotient
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # Satisfaction in term quotients from finite source assignments -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v w
variable {Γ : Type u} {A : Bool → Γ → Γ → Prop} {N : Structure.{v}}

/-- The presentation records what equations and membership mean on representatives. -/
structure Bl_model_m {Γ : Type u} (A : Bool → Γ → Γ → Prop) where
  model : Structure.{u}
  term : Γ → model.Domain
  onto : Function.Surjective term
  eq_iff : ∀ s t, term s = term t ↔ A false s t
  mem_iff : ∀ s t, model.mem (term s) (term t) ↔ A true s t

theoremₛ Bl_types_d.model_l {M : Structure.{u}} (Z : M.Models ZF)
    {ω B α T : M.Domain} {P : M.Domain → Prop} (q : Bl_types_d Z ω B α T P)
    (h : Nonempty (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) :
    Nonempty (Bl_model_m (Bp_atom_on_d (kp_pair_l (ZF.modelsKP Z)) ω B α T P)) := by
  obtain_dep ⟨S, eq, R, rel⟩ := q
  exact ⟨⟨⟨Quotient S, h.elim (fun t => ⟨Quotient.mk S t⟩), R⟩, Quotient.mk S,
    fun x => Quotient.inductionOn x (fun t => ⟨t, rfl⟩),
    fun s t => ⟨fun e => (eq s t).mp (Quotient.exact e), fun e => Quotient.sound ((eq s t).mpr e)⟩,
    rel⟩⟩

/-- Finite assignments take place in one source structure. The last field only
supplies a term witness in that source on the assignment already in use. -/
structure Bl_finite_eval_m {Γ : Type u} (A : Bool → Γ → Γ → Prop) (N : Structure.{v})
    (Place : Type w) where
  base : Γ
  default : N.Domain
  valid : List Γ → Place → Prop
  value : Place → Γ → N.Domain
  place : ∀ L, ∃ p, valid L p
  restrict : ∀ {L L' p}, (∀ t, t ∈ L → t ∈ L') → valid L' p → valid L p
  eq_iff : ∀ {p} s t, valid [s, t] p → (A false s t ↔ value p s = value p t)
  mem_iff : ∀ {p} s t, valid [s, t] p → (A true s t ↔ N.mem (value p s) (value p t))
  agree : ∀ {n} (φ : Formula 0 n), φ.FreeClosed → ∀ (ts : Fin n → Γ) {p q},
    valid (List.ofFn ts) p → valid (List.ofFn ts) q →
    (Definitional.Semantics.satisfies Semantics.interpretation
      (⟨value p ∘ ts, fun _ => default⟩ : Env N n) φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation
      (⟨value q ∘ ts, fun _ => default⟩ : Env N n) φ)
  witness : ∀ {n} (φ : Formula 0 (n+1)), φ.FreeClosed → ∀ (ts : Fin n → Γ) {p},
    valid (List.ofFn ts) p →
    (∃ x, Definitional.Semantics.satisfies Semantics.interpretation
        ((⟨value p ∘ ts, fun _ => default⟩ : Env N n).push x) φ) →
    ∃ t : Γ, valid (List.ofFn (Fin.cases t ts)) p ∧
      Definitional.Semantics.satisfies Semantics.interpretation
        ((⟨value p ∘ ts, fun _ => default⟩ : Env N n).push (value p t)) φ

/-- The finite assignments give the original atomic quotient, even when the
enumeration used for those assignments has length exactly ω. -/
theoremₛ Bl_finite_eval_m.blueprint_types_l {M : Structure.{u}} (Z : M.Models ZF)
    {ω B α T : M.Domain} {P : M.Domain → Prop} {Place : Type w}
    (F : Bl_finite_eval_m (Bp_atom_on_d (kp_pair_l (ZF.modelsKP Z)) ω B α T P) N Place) :
    Bl_types_d Z ω B α T P := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let Terms := Bp_term_m I ω B α T
  let atom := Bp_atom_on_d I ω B α T P
  have pair {L : List Terms} {p : Place} (hp : F.valid L p) {s t : Terms}
      (hs : s ∈ L) (ht : t ∈ L) : F.valid [s,t] p := by
    apply F.restrict _ hp
    intro r hr
    rcases (show r = s ∨ r = t from by simpa using hr) with rfl | rfl
    · exact hs
    · exact ht
  have agree {a b c d : Terms} (ab : atom false a b) (cd : atom false c d) :
      atom true a c ↔ atom true b d := by
    obtain ⟨p, hp⟩ := F.place [a,b,c,d]
    have h₁ := (F.eq_iff a b (pair hp (by simp) (by simp))).mp ab
    have h₂ := (F.eq_iff c d (pair hp (by simp) (by simp))).mp cd
    have left := F.mem_iff a c (pair hp (by simp) (by simp))
    have right := F.mem_iff b d (pair hp (by simp) (by simp))
    rw [h₁,h₂] at left
    exact left.trans right.symm
  let S : Setoid Terms := ⟨atom false, by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      obtain ⟨p, hp⟩ := F.place [a,a]
      exact (F.eq_iff a a hp).mpr rfl
    · intro a b ab
      obtain ⟨p, hp⟩ := F.place [a,b]
      exact (F.eq_iff b a (pair hp (by simp) (by simp))).mpr ((F.eq_iff a b hp).mp ab).symm
    · intro a b c ab bc
      obtain ⟨p, hp⟩ := F.place [a,b,c]
      exact (F.eq_iff a c (pair hp (by simp) (by simp))).mpr
        (((F.eq_iff a b (pair hp (by simp) (by simp))).mp ab).trans
          ((F.eq_iff b c (pair hp (by simp) (by simp))).mp bc))⟩
  let mem : Quotient S → Quotient S → Prop :=
    Quotient.lift₂ (atom true) (fun _ _ _ _ ab cd => propext (agree ab cd))
  exact ⟨S, fun _ _ => Iff.rfl, mem, fun _ _ => Iff.rfl⟩

variable {Place : Type w} (F : Bl_finite_eval_m A N Place) (Q : Bl_model_m A)

private theoremₛ bl_subterms_l {n : Nat} (ts : Fin n → Γ) (t : Γ) :
    ∀ r, r ∈ List.ofFn ts → r ∈ List.ofFn (Fin.cases t ts) := by
  intro r hr
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
  exact List.mem_ofFn.mpr ⟨i.succ, hi⟩

private theoremₛ bl_push_env_l {S : Structure.{v}} {n : Nat} (v : Γ → S.Domain)
    (z : S.Domain) (ts : Fin n → Γ) (t : Γ) :
    (⟨v ∘ Fin.cases t ts, fun _ => z⟩ : Env S (n+1)) =
      (⟨v ∘ ts, fun _ => z⟩ : Env S n).push (v t) :=
  congrArg (fun b => (⟨b, fun _ => z⟩ : Env S (n+1)))
    (funext (Fin.cases rfl (fun _ => rfl)))

private theoremₛ bl_exists_truth_l {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (body : ∀ (ss : Fin (n+1) → Γ) {p}, F.valid (List.ofFn ss) p →
      ((Definitional.Semantics.satisfies Semantics.interpretation) (⟨Q.term ∘ ss, fun _ => Q.term F.base⟩ : Env Q.model (n+1)) φ ↔
        (Definitional.Semantics.satisfies Semantics.interpretation) (⟨F.value p ∘ ss, fun _ => F.default⟩ : Env N (n+1)) φ))
    (ts : Fin n → Γ) {p} (hp : F.valid (List.ofFn ts) p) :
    (∃ x, (Definitional.Semantics.satisfies Semantics.interpretation) ((⟨Q.term ∘ ts, fun _ => Q.term F.base⟩ : Env Q.model n).push x) φ) ↔
      ∃ x, (Definitional.Semantics.satisfies Semantics.interpretation) ((⟨F.value p ∘ ts, fun _ => F.default⟩ : Env N n).push x) φ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := Q.onto x
    obtain ⟨q, hq⟩ := F.place (List.ofFn (Fin.cases t ts))
    have target := bl_push_env_l Q.term (Q.term F.base) ts t
    have source := bl_push_env_l (F.value q) F.default ts t
    have hq' := F.restrict (bl_subterms_l ts t) hq
    exact (F.agree (.existsE φ) hφ ts hq' hp).mp
      ⟨F.value q t, source ▸ (body (Fin.cases t ts) hq).mp (target.symm ▸ hx)⟩
  · intro yes
    obtain ⟨t, ht, hx⟩ := F.witness φ hφ ts hp yes
    have target := bl_push_env_l Q.term (Q.term F.base) ts t
    have source := bl_push_env_l (F.value p) F.default ts t
    exact ⟨Q.term t, target ▸ (body (Fin.cases t ts) ht).mpr (source.symm ▸ hx)⟩

private theoremₛ bl_forall_iff_l {D : Type v} (P : D → Prop) :
    (∀ x, P x) ↔ ¬ ∃ x, ¬ P x :=
  ⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => Classical.byContradiction (fun no => h ⟨x, no⟩)⟩

/-- The truth lemma applies to all pure first-order formulas. In the
existential case, a quotient witness can enlarge the support and a source
witness comes from a term available at the original assignment. -/
theoremₛ Bl_model_m.truth_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (ts : Fin n → Γ) {p} (hp : F.valid (List.ofFn ts) p) :
    (Definitional.Semantics.satisfies Semantics.interpretation) (⟨Q.term ∘ ts, fun _ => Q.term F.base⟩ : Env Q.model n) φ ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨F.value p ∘ ts, fun _ => F.default⟩ : Env N n) φ := by
  induction φ generalizing p with
  | falsum => exact Iff.rfl
  | truth => exact Iff.rfl
  | mem x y =>
    obtain ⟨i, rfl⟩ := rt_term_l x hφ.1
    obtain ⟨j, rfl⟩ := rt_term_l y hφ.2
    have h := F.restrict (L := [ts i, ts j]) (by
      intro t ht
      rcases (show t = ts i ∨ t = ts j from by simpa using ht) with rfl | rfl
      · exact List.mem_ofFn.mpr ⟨i, rfl⟩
      · exact List.mem_ofFn.mpr ⟨j, rfl⟩) hp
    exact (Q.mem_iff (ts i) (ts j)).trans (F.mem_iff (ts i) (ts j) h)
  | atom _ hs _ => exact (Nat.not_lt_zero _ hs).elim
  | neg φ ih => exact not_congr (ih hφ ts hp)
  | conj φ ψ ih jh => exact and_congr (ih hφ.1 ts hp) (jh hφ.2 ts hp)
  | disj φ ψ ih jh => exact or_congr (ih hφ.1 ts hp) (jh hφ.2 ts hp)
  | imp φ ψ ih jh => exact imp_congr (ih hφ.1 ts hp) (jh hφ.2 ts hp)
  | iff φ ψ ih jh => exact iff_congr (ih hφ.1 ts hp) (jh hφ.2 ts hp)
  | existsE φ ih =>
    exact bl_exists_truth_l F Q φ hφ (fun ss _ hs => ih hφ ss hs) ts hp
  | forallE φ ih =>
    have ex := bl_exists_truth_l F Q (.neg φ) hφ (fun ss _ hs => not_congr (ih hφ ss hs)) ts hp
    exact (bl_forall_iff_l _).trans ((not_congr ex).trans (bl_forall_iff_l _).symm)

include F in
/-- The source witness to a symmetric difference has a representative at
the same finite assignment. Thus the long quotient is extensional. -/
theoremₛ Bl_model_m.extensional_l (ext : Extensional N) : Extensional Q.model := by
  refine ⟨fun x y same => ?_⟩
  obtain ⟨s, rfl⟩ := Q.onto x
  obtain ⟨t, rfl⟩ := Q.onto y
  let a : Fin 2 → Γ := Fin.cases s (fun _ => t)
  obtain ⟨p, hp⟩ := F.place (List.ofFn a)
  have pair : F.valid [s, t] p := by
    apply F.restrict _ hp
    intro z hz
    rcases (show z = s ∨ z = t from by simpa using hz) with rfl | rfl
    · exact List.mem_ofFn.mpr ⟨0, rfl⟩
    · exact List.mem_ofFn.mpr ⟨1, rfl⟩
  apply (Q.eq_iff s t).mpr
  apply (F.eq_iff s t pair).mpr
  apply ext.eq_of_same_members
  intro z
  apply Classical.byContradiction
  intro hz
  let φ : Formula 0 3 := .neg (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
  have closed : φ.FreeClosed := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  obtain ⟨w, hw, diff⟩ := F.witness φ closed a hp ⟨z, hz⟩
  have bad := (Q.truth_l F φ closed (Fin.cases w a) hw).mpr
    ((bl_push_env_l (F.value p) F.default a w).symm ▸ diff)
  exact bad (same (Q.term w))

/-- A map that transports terms along matched finite assignments preserves
all first-order formulas and descends injectively to the quotients. -/
theoremₛ Bl_model_m.elementary_map_l
    {Λ : Type w} {B : Bool → Λ → Λ → Prop} {Place' : Type w}
    (F' : Bl_finite_eval_m B N Place') (Q' : Bl_model_m B) (onTerm : Γ → Λ)
    (matchPlace : ∀ L, ∃ p q, F.valid L p ∧ F'.valid (L.map onTerm) q ∧
      ∀ t, t ∈ L → F.value p t = F'.value q (onTerm t)) :
    ∃ j : Q.model.Domain → Q'.model.Domain, Function.Injective j ∧ Pe_d j ∧
      ∀ t, j (Q.term t) = Q'.term (onTerm t) := by
  have eq (s t : Γ) : Q.term s = Q.term t ↔ Q'.term (onTerm s) = Q'.term (onTerm t) := by
    obtain ⟨p, q, hp, hq, same⟩ := matchPlace [s,t]
    have a := (Q.eq_iff s t).trans (F.eq_iff s t hp)
    have b := (Q'.eq_iff (onTerm s) (onTerm t)).trans (F'.eq_iff (onTerm s) (onTerm t) hq)
    rw [same s (by simp), same t (by simp)] at a
    exact a.trans b.symm
  obtain ⟨repr, read⟩ := Classical.axiomOfChoice Q.onto
  let j x := Q'.term (onTerm (repr x))
  have action t : j (Q.term t) = Q'.term (onTerm t) := (eq _ _).mp (read (Q.term t))
  have inj : Function.Injective j := by
    intro x y xy
    exact (read x).symm.trans (((eq (repr x) (repr y)).mpr xy).trans (read y))
  refine ⟨j, inj, ?_, action⟩
  intro n φ closed ρ
  let ts := repr ∘ ρ.bound
  let ψ := source_core_l φ
  have hc := source_core_closed_l φ closed
  obtain ⟨p, q, hp, hq, same⟩ := matchPlace (List.ofFn ts)
  have hq' : F'.valid (List.ofFn (onTerm ∘ ts)) q := by
    apply F'.restrict _ hq
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact List.mem_map.mpr ⟨ts i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
  have lhs : (⟨Q.term ∘ ts, fun _ => Q.term F.base⟩ : Env Q.model n).bound = ρ.bound :=
    funext fun i => read (ρ.bound i)
  have rhs : (⟨Q'.term ∘ (onTerm ∘ ts), fun _ => Q'.term F'.base⟩ : Env Q'.model n).bound =
      (image_env_l j ρ).bound := rfl
  have mid : F.value p ∘ ts = F'.value q ∘ (onTerm ∘ ts) :=
    funext fun i => same (ts i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  calc
    Formula.satisfies ρ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ ψ := (source_core_sat_l φ ρ).symm
    _ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨Q.term ∘ ts, fun _ => Q.term F.base⟩ : Env Q.model n) ψ :=
      pure_closed_env_l ψ hc lhs.symm
    _ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨F.value p ∘ ts, fun _ => F.default⟩ : Env N n) ψ :=
      Q.truth_l F ψ hc ts hp
    _ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨F'.value q ∘ (onTerm ∘ ts), fun _ => F'.default⟩ : Env N n) ψ :=
      pure_closed_env_l ψ hc mid
    _ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨Q'.term ∘ (onTerm ∘ ts), fun _ => Q'.term F'.base⟩ : Env Q'.model n) ψ :=
      (Q'.truth_l F' ψ hc (onTerm ∘ ts) hq').symm
    _ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (image_env_l j ρ) ψ := pure_closed_env_l ψ hc rhs
    _ ↔ Formula.satisfies (image_env_l j ρ) φ := source_core_sat_l φ (image_env_l j ρ)

/-- An atomic comparison in the source provides a rank for the quotient's
chosen representatives and therefore gives it external well-foundedness. -/
theoremₛ Bl_model_m.wellFounded_l {D : Type v} {lt : D → D → Prop}
    (wf : WellFounded lt) (r : Γ → D)
    (decreases : ∀ s t, A true s t → lt (r s) (r t)) : WellFounded Q.model.mem := by
  obtain ⟨rep, read⟩ := Classical.axiomOfChoice Q.onto
  apply Subrelation.wf _ (InvImage.wf (r ∘ rep) wf)
  intro x y xy
  exact decreases _ _ ((Q.mem_iff (rep x) (rep y)).mp (by simpa only [read] using xy))

end YesMetaZFC.SetTheory.Internal
