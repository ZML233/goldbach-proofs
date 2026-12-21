import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Labels

/- SPDX-License-Identifier: Apache-2.0

A compact presentation over K. It consists of one point above each u
and a collection of disjoint clopen copies above that point. The
projection and the maps on each clopen copy determine the topology.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

open K

abbrev Tail (I : Type) := Option (I × K)
abbrev Address (I : Type) := K × Tail I

structure Form (I : Type) where
  e : Address I ≃ K
  baseCont : Continuous fun u => e (u,none)
  partCont : ∀ u i, Continuous fun v => e (u,some (i,v))
  partCl : ∀ u i, IsClopen (range fun v => e (u,some (i,v)))
  downCont : Continuous fun z => (e.symm z).1

namespace Form

variable {I H : Type} (P : Form I) {x y z u v : K} {i j : I}

def tip (u : K) := P.e (u,none)
def part (u : K) (i : I) (v : K) := P.e (u,some (i,v))
def region (u : K) (i : I) := range (P.part u i)
def down (z : K) := (P.e.symm z).1
def rest (z : K) := (P.e.symm z).2

theorem base_cont : Continuous P.tip := P.baseCont
theorem part_cont (u : K) (i : I) : Continuous (P.part u i) := P.partCont _ _
theorem clopen (u : K) (i : I) : IsClopen (P.region u i) := P.partCl _ _
theorem cont : Continuous P.down := P.downCont

theorem down_e (u : K) (a : Tail I) : P.down (P.e (u,a)) = u :=
  congrArg Prod.fst (P.e.symm_apply_apply (u,a))

theorem rest_e (u : K) (a : Tail I) : P.rest (P.e (u,a)) = a :=
  congrArg Prod.snd (P.e.symm_apply_apply (u,a))

theorem join (z : K) : P.e (P.down z,P.rest z) = z := P.e.apply_symm_apply _

theorem down_tip (u : K) : P.down (P.tip u) = u := P.down_e _ _
theorem down_part (u : K) (i : I) (v : K) : P.down (P.part u i v) = u := P.down_e _ _
theorem rest_tip (u : K) : P.rest (P.tip u) = none := P.rest_e _ _
theorem rest_part (u : K) (i : I) (v : K) : P.rest (P.part u i v) = some (i,v) :=
  P.rest_e _ _

theorem tip_inj : Injective P.tip := (show LeftInverse P.down P.tip from P.down_tip).injective

theorem part_eq {i j : I} (h : P.part u i x = P.part v j y) : u = v ∧ i = j ∧ x = y := by
  have e : (u,some (i,x)) = (v,some (j,y)) := P.e.injective h
  simpa only [Prod.mk.injEq,Option.some.injEq] using e

theorem part_inj (u : K) (i : I) : Injective (P.part u i) := fun _ _ h => (P.part_eq h).2.2

def chart (u : K) (i : I) : Chart K (P.region u i) :=
  ⟨_,P.part_cont u i,P.part_inj _ _,rfl⟩

theorem part_mem (u : K) (i : I) (v : K) : P.part u i v ∈ P.region u i := ⟨_,rfl⟩

theorem tip_out (v u : K) (i : I) : P.tip v ∉ P.region u i := by
  rintro ⟨z,hz⟩
  have e := congrArg P.rest hz
  rw [rest_part,rest_tip] at e
  contradiction

theorem down_mem (h : z ∈ P.region u i) : P.down z = u := by
  obtain ⟨z,rfl⟩ := h
  exact down_part _ _ _ _

theorem disjoint (h : z ∈ P.region u i) (g : z ∈ P.region v j) : u = v ∧ i = j := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,hy⟩ := g
  have a := P.part_eq hy.symm
  exact ⟨a.1,a.2.1⟩

theorem view (z : K) : (∃ u, z = P.tip u) ∨ ∃ u i v, z = P.part u i v := by
  obtain ⟨⟨u,_|⟨i,v⟩⟩,rfl⟩ := P.e.surjective z
  · exact Or.inl ⟨u,rfl⟩
  exact Or.inr ⟨u,i,v,rfl⟩

theorem cases_over (z : K) : z = P.tip (P.down z) ∨ ∃ i v, z = P.part (P.down z) i v := by
  rcases P.view z with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [down_tip]
    exact Or.inl rfl
  rw [down_part]
  exact Or.inr ⟨i,v,rfl⟩

theorem closure_limit {A : Type*} {l : Filter A} [l.NeBot] {f : A → K}
    (h : Tendsto f l (𝓝 z)) (a : Tendsto (P.down ∘ f) l (𝓝 u))
    (b : ∀ i, ¬(∀ᶠ j in l, f j ∈ P.region u i)) : z = P.tip u := by
  have e := tendsto_nhds_unique ((P.cont.tendsto z).comp h) a
  rcases P.cases_over z with g|⟨i,v,g⟩
  · rw [← e]
    exact g
  have g' : z ∈ P.region u i := ⟨v,by rw [← e];exact g.symm⟩
  exact (b i (h.eventually_mem ((P.clopen u i).2.mem_nhds g'))).elim



theorem cont_by_parts {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → K}
    (hc : ContinuousOn (P.down ∘ f) s)
    (h : ∀ u i, ∃ t, IsClopen t ∧ (∀ z ∈ s, f z ∈ P.region u i ↔ z ∈ t) ∧
      ContinuousOn f (s ∩ t)) : ContinuousOn f s := by
  refine cont_joint fun x hx F hF hs y hy => ?_
  have hdown : P.down y = P.down (f x) :=
    limit_val (f := P.down ∘ f) hc hx hF ((P.cont.tendsto y).comp hy) hs
  have a (u : K) (i : I) : y ∈ P.region u i ∨ f x ∈ P.region u i → y = f x := by
    obtain ⟨t,ht,he,c⟩ := h u i
    have tm : Tendsto id (F : Filter X) (𝓝 x) := tendsto_id.mono_right hF
    have h' : ∀ᶠ z in (F : Filter X), z ∈ s := hs
    have mem : y ∈ P.region u i ↔ x ∈ t :=
      same_clopen_limit (P.clopen u i) ht hy tm (h'.mono he)
    intro e
    have xt : x ∈ t := e.elim mem.mp (he _ hx).mp
    exact limit_val c ⟨hx,xt⟩ hF hy (inter_mem hs (hF (ht.2.mem_nhds xt)))
  rcases P.view y with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rcases P.view (f x) with ⟨v,hv⟩|⟨v,i,w,hv⟩
    · rw [hv,down_tip,down_tip] at hdown
      rw [hv,hdown]
    exact a v i (Or.inr ⟨_,hv.symm⟩)
  exact a u i (Or.inl (P.part_mem _ _ _))

theorem cont_of_parts {X : Type*} [TopologicalSpace X] {f : X → K}
    (hc : Continuous (P.down ∘ f))
    (h : ∀ u i, IsClopen (f ⁻¹' P.region u i) ∧ ContinuousOn f (f ⁻¹' P.region u i)) :
    Continuous f := by
  apply continuousOn_univ.mp
  exact P.cont_by_parts hc.continuousOn (fun u i =>
    ⟨_,(h u i).1,fun _ _ => Iff.rfl,by rw [univ_inter];exact (h u i).2⟩)

theorem part_on {f : K → K} {u : K} {i : I} {g : K → K}
    (hc : Continuous g) (he : ∀ v, f (P.part u i v) = g v) :
    ContinuousOn f (P.region u i) := by
  let e := P.chart u i
  refine (hc.comp_continuousOn e.back_cont).congr ?_
  rintro _ ⟨v,rfl⟩
  exact (he v).trans (congrArg g (e.back_apply v).symm)

theorem packet_islands (u : K) : Islands (P.tip u) (P.region u) := by
  refine ⟨P.clopen u,fun _ _ _ a b => (P.disjoint a b).2,P.tip_out _ _,?_⟩
  refine shrinks_of_select (fun i => ⟨_,P.part_mem _ i base⟩) ?_
  intro f hf
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro F hF
  have g := tendsto_map_lim f F
  have e : Tendsto (P.down ∘ f) (F : Filter I) (𝓝 u) :=
    tendsto_nhds_of_eventually_eq (Eventually.of_forall fun i => P.down_mem (hf i))
  have b (i : I) (hm : ∀ᶠ j in (F : Filter I), f j ∈ P.region u i) : False := by
    obtain ⟨j,hj,g⟩ := (hm.and ((eventually_cofinite_ne i).filter_mono hF)).exists
    exact g (P.disjoint (hf j) hj).2
  rwa [← P.closure_limit g e b]

def up (f : K → K) (z : K) : K := P.e (f (P.down z),P.rest z)

theorem up_e (f : K → K) (u : K) (a : Tail I) :
    P.up f (P.e (u,a)) = P.e (f u,a) := by rw [up,down_e,rest_e]

theorem up_tip (f : K → K) (u : K) : P.up f (P.tip u) = P.tip (f u) := P.up_e _ _ _
theorem up_part (f : K → K) (u : K) (i : I) (v : K) :
    P.up f (P.part u i v) = P.part (f u) i v := P.up_e _ _ _
theorem up_down (f : K → K) (v : K) : P.down (P.up f v) = f (P.down v) := P.down_e _ _
theorem up_rest (f : K → K) (v : K) : P.rest (P.up f v) = P.rest v := P.rest_e _ _

theorem up_bij {f : K → K} {s t : Set K} (h : BijOn f s t) :
    BijOn (P.up f) (P.down ⁻¹' s) (P.down ⁻¹' t) := by
  refine ⟨fun z hz => ?_,fun z hz w hw he => ?_,fun z hz => ?_⟩
  · rw [mem_preimage,up_down]
    exact h.mapsTo hz
  · have e := Prod.mk.inj (P.e.injective he)
    exact (P.join z).symm.trans ((congrArg P.e
      (Prod.ext (h.injOn hz hw e.1) e.2)).trans (P.join w))
  · obtain ⟨v,hv,he⟩ := h.surjOn hz
    exact ⟨P.e (v,P.rest z),by rw [mem_preimage,down_e];exact hv,by
      rw [up_e,he,join]⟩

theorem up_cont {f : K → K} {s : Set K} (h : ContinuousOn f s) (hi : InjOn f s) :
    ContinuousOn (P.up f) (P.down ⁻¹' s) := by
  apply P.cont_by_parts
  · have e : P.down ∘ P.up f = f ∘ P.down := funext fun z => P.up_down f z
    rw [e]
    exact h.comp P.cont.continuousOn (fun _ g => g)
  intro u i
  by_cases hu : u ∈ f '' s
  · obtain ⟨v,hv,rfl⟩ := hu
    refine ⟨_,P.clopen v i,fun z hz => ?_,
      (P.part_on (P.part_cont (f v) i) (P.up_part f v i)).mono inter_subset_right⟩
    constructor
    · rintro ⟨w,e⟩
      have a := P.down_mem (show P.up f z ∈ P.region (f v) i from ⟨w,e⟩)
      rw [up_down] at a
      have he := hi hz hv a
      exact ⟨w,by
        have h' := congrArg P.rest e
        rw [rest_part,up_rest] at h'
        exact (congrArg P.e (Prod.ext he.symm h')).trans (P.join z)⟩
    rintro ⟨w,rfl⟩
    rw [P.up_part]
    exact P.part_mem _ _ _
  refine ⟨∅,isClopen_empty,fun z hz => iff_of_false ?_ (notMem_empty _),?_⟩
  · intro g
    have e := P.down_mem g
    rw [up_down] at e
    exact hu ⟨_,hz,e⟩
  rw [inter_empty]
  exact continuousOn_empty _

def liftIso {s t : Set K} (f : IsoOn s t) :
    IsoOn (P.down ⁻¹' s) (P.down ⁻¹' t) :=
  ⟨_,P.up_cont f.cont f.bij.injOn,P.up_bij f.bij⟩

theorem pre_down_region (u : K) (i : I) (s : Set K) :
    P.part u i ⁻¹' (P.down ⁻¹' s) = if u ∈ s then Set.univ else ∅ := by
  ext v
  by_cases h : u ∈ s <;> simp [P.down_part,h]

end Form


def writeStd : Address ℕ → K
  | (u,none) => core u
  | (u,some (j,v)) => Q u j v

theorem writeStd_bij : Bijective writeStd := by
  constructor
  · rintro ⟨u,_|⟨i,x⟩⟩ ⟨v,_|⟨j,y⟩⟩ h
    · exact Prod.ext (core_inj h) rfl
    · exact (Q_exclude ((Q v j).mem y) h.symm).elim
    · exact (Q_exclude ((Q u i).mem x) h).elim
    change Q u i x = Q v j y at h
    have e : Q u i x ∈ Qset v j := h.symm ▸ (Q v j).mem y
    obtain ⟨rfl,rfl⟩ := Q_sep ((Q u i).mem x) e
    rw [(Q u i).inj h]
  · intro x
    rcases cases_Q x with ⟨u,rfl⟩|⟨u,j,y,rfl⟩
    · exact ⟨(u,none),rfl⟩
    exact ⟨(u,some (j,y)),rfl⟩

def std : Form ℕ where
  e := Equiv.ofBijective _ writeStd_bij
  baseCont := core_cont
  partCont := fun u i => (Q u i).cont
  partCl := fun u i => by
    change IsClopen (range (Q u i).val)
    rw [Chart.onto]
    exact Q_clopen _ _
  downCont := by
    let e := Equiv.ofBijective _ writeStd_bij
    have h : (fun z => (e.symm z).1) = anchor := by
      funext z
      obtain ⟨⟨u,_|⟨i,v⟩⟩,rfl⟩ := e.surjective z
      · rw [Equiv.symm_apply_apply]
        exact (anchor_core u).symm
      rw [Equiv.symm_apply_apply]
      exact (anchor_q u i v).symm
    exact h.symm ▸ anchor_cont

theorem std_tip (u : K) : std.tip u = u.core := rfl
theorem std_part (u : K) (i : ℕ) (x : K) : std.part u i x = Q u i x := rfl
theorem std_down (x : K) : std.down x = anchor x := by
  rcases std.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [std.down_tip,std_tip,anchor_core]
  rw [std.down_part,std_part,anchor_q]

theorem std_core (x : K) : std.down x.core = x := std.down_tip x
theorem std_Q (u : K) (i : ℕ) (x : K) : std.down (Q u i x) = u :=
  std.down_part _ _ _

theorem up_core (f : K → K) (u : K) : std.up f u.core = (f u).core :=
  std.up_tip _ _

theorem up_q (f : K → K) (u : K) (i : ℕ) (x : K) :
    std.up f (Q u i x) = Q (f u) i x :=
  std.up_part _ _ _ _


namespace Form

variable {I H : Type} {P : Form I}

structure Natural (P : Form I) : Prop where
  tip_T : ∀ d u, T d (P.tip u) = P.tip (T d u)
  part_T : ∀ d u i x, T d (P.part u i x) = P.part (T d u) i (T d x)
  tip_first : ∀ u, first (P.tip u) = first u
  as_wing : ∀ u i, ∃ (h : (P.tip u).free) (j : ℕ), ∀ x, P.part u i x = K.wing (P.tip u) h j x

theorem std_natural : std.Natural :=
  ⟨T_core,T_Q,core_first,fun u i => ⟨core_free u,slot u i,fun _ => rfl⟩⟩

namespace Natural

theorem down_T (h : P.Natural) (d : C) (x : K) : P.down (T d x) = T d (P.down x) := by
  rcases P.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [h.tip_T,P.down_tip,P.down_tip]
  rw [h.part_T,P.down_part,P.down_part]

theorem part_first (h : P.Natural) (u : K) (i : I) (v : K) :
    first (P.part u i v) = first u := by
  obtain ⟨g,j,e⟩ := h.as_wing u i
  rw [e,wing_first_step,h.tip_first]

theorem down_first (h : P.Natural) (x : K) : first (P.down x) = first x := by
  rcases P.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [P.down_tip,h.tip_first]
  rw [P.down_part,h.part_first]

theorem part_exact (h : P.Natural) (u : K) (i : I) :
    ∃ j : ℕ, P.region u i = Wings (P.tip u) j := by
  obtain ⟨g,j,e⟩ := h.as_wing u i
  have he : P.part u i = (K.wing (P.tip u) g j).val := funext e
  refine ⟨j,?_⟩
  rw [region,he,Chart.onto]
  rfl

theorem through_down (h : P.Natural) (x : K) : Through (P.tip (P.down x)) x := by
  rcases P.cases_over x with e|⟨i,v,e⟩
  · conv_rhs => rw [e]
    exact self _
  obtain ⟨j,hj⟩ := h.part_exact (P.down x) i
  have h' : x ∈ P.region (P.down x) i := ⟨v,e.symm⟩
  rw [hj] at h'
  exact h'.1

theorem e_T (h : P.Natural) (d : C) (u : K) (a : Tail I) :
    T d (P.e (u,a)) = P.e (T d u, a.map (Prod.map id (T d))) := by
  rcases a with _|⟨i,x⟩
  · exact h.tip_T _ _
  exact h.part_T _ _ _ _

theorem up_T (h : P.Natural) (d : C) (f : K → K) (x : K) :
    P.up f (T d x) = T d (P.up (fun u => T (-d) (f (T d u))) x) := by
  rcases P.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [h.tip_T,P.up_tip,P.up_tip,h.tip_T,T_neg']
  rw [h.part_T,P.up_part,P.up_part,h.part_T,T_neg']

end Natural

def reindexE (P : Form I) (a : H ≃ I) : Address H ≃ K :=
  (Equiv.prodCongr (Equiv.refl K) (Equiv.optionCongr
    (Equiv.prodCongr a (Equiv.refl K)))).trans P.e

def reindex (P : Form I) (a : H ≃ I) : Form H where
  e := P.reindexE a
  baseCont := P.base_cont
  partCont := fun u i => P.part_cont u (a i)
  partCl := fun u i => P.clopen u (a i)
  downCont := P.cont

theorem Natural.reindex (h : P.Natural) (a : H ≃ I) : (P.reindex a).Natural :=
  ⟨h.tip_T,fun d u i => h.part_T d u (a i),h.tip_first,fun u i => h.as_wing u (a i)⟩

end Form

abbrev Slot := ℕ × ℕ

def initial : Form Slot := std.reindex Nat.pairEquiv

theorem initial_natural : initial.Natural := Form.std_natural.reindex _

theorem init_tip (u : K) : initial.tip u = u.core := rfl

theorem init_part (u : K) (a : Slot) (x : K) :
    initial.part u a x = Q u (Nat.pairEquiv a) x := rfl

theorem init_down (z : K) : initial.down z = std.down z := rfl

def defer : ℕ → ℕ
  | 0 => 0
  | m+1 => m+2

theorem defer_not (m : ℕ) : defer m ≠ 1 := by cases m <;> simp [defer]

theorem defer_inj : Injective defer := by
  rintro (_|i) (_|j) <;> simp [defer]

/-- The next level replaces a first jump by a full copy of the standard presentation. -/
def foldTail : Tail ℕ × Tail Slot → Tail Slot
  | (none,none) => none
  | (none,some ((k,j),v)) => some ((defer k,j),v)
  | (some (j,u),b) => some ((1,j),initial.e (u,b))

theorem foldTail_bij : Bijective foldTail := by
  constructor
  · rintro ⟨_|⟨j,u⟩,a⟩ ⟨_|⟨l,v⟩,b⟩ h
    · rcases a with _|⟨⟨k,i⟩,x⟩ <;> rcases b with _|⟨⟨m,r⟩,y⟩ <;>
        simp [foldTail,defer_inj.eq_iff] at h ⊢
      exact h
    · rcases a with _|⟨⟨k,i⟩,x⟩ <;> simp [foldTail,defer_not] at h
    · rcases b with _|⟨⟨k,i⟩,x⟩ <;> simp [foldTail,Ne.symm (defer_not _)] at h
    · simp only [foldTail,Option.some.injEq,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h ⊢
      tauto
  · rintro (_|⟨⟨_|_|k,j⟩,v⟩)
    · exact ⟨(none,none),rfl⟩
    · exact ⟨(none,some ((0,j),v)),rfl⟩
    · obtain ⟨⟨u,a⟩,rfl⟩ := initial.e.surjective v
      exact ⟨(some (j,u),a),rfl⟩
    exact ⟨(none,some ((k+1,j),v)),rfl⟩


namespace Form
variable (P : Form Slot)

def stepE : Address Slot ≃ K :=
  (Equiv.prodCongr std.e.symm (Equiv.refl (Tail Slot))).trans
    ((Equiv.prodAssoc K (Tail ℕ) (Tail Slot)).trans
      ((Equiv.prodCongr (Equiv.refl K) (Equiv.ofBijective _ foldTail_bij)).trans P.e))

theorem stepE_apply (u : K) (b : Tail ℕ) (a : Tail Slot) :
    P.stepE (std.e (u,b),a) = P.e (u,foldTail (b,a)) := by
  change P.e ((std.e.symm (std.e (u,b))).1,
    foldTail ((std.e.symm (std.e (u,b))).2,a)) = _
  rw [Equiv.symm_apply_apply]

theorem stepE_inv (u : K) (b : Tail ℕ) (a : Tail Slot) :
    P.stepE.symm (P.e (u,foldTail (b,a))) = (std.e (u,b),a) := by
  rw [← stepE_apply,Equiv.symm_apply_apply]

def stepBase (u : K) := P.stepE (u,none)
def stepDown (z : K) := (P.stepE.symm z).1
def stepPart (u : K) (i : Slot) (z : K) := P.stepE (u,some (i,z))

theorem first_base (u : K) : P.stepBase (std.tip u) = P.tip u := P.stepE_apply u none none
theorem first_part (u : K) (j : ℕ) (z : K) :
    P.stepBase (std.part u j z) = P.part u (1,j) (std.tip z) :=
  P.stepE_apply u (some (j,z)) none
theorem second_base (u : K) (k j : ℕ) (v : K) :
    P.stepPart (std.tip u) (k,j) v = P.part u (defer k,j) v :=
  P.stepE_apply u none (some ((k,j),v))
theorem second_part (u : K) (j : ℕ) (z : K) (i : Slot) (v : K) :
    P.stepPart (std.part u j z) i v = P.part u (1,j) (initial.part z i v) :=
  P.stepE_apply u (some (j,z)) (some (i,v))

theorem stepDown_tip (u : K) : P.stepDown (P.tip u) = std.tip u :=
  congrArg Prod.fst (P.stepE_inv u none none)

theorem stepDown_keep (u : K) (k j : ℕ) (v : K) :
    P.stepDown (P.part u (defer k,j) v) = std.tip u :=
  congrArg Prod.fst (P.stepE_inv u none (some ((k,j),v)))

theorem stepDown_open (u : K) (j : ℕ) (v : K) :
    P.stepDown (P.part u (1,j) v) = std.part u j (std.down v) := by
  obtain ⟨⟨z,a⟩,rfl⟩ := initial.e.surjective v
  rw [← init_down,initial.down_e]
  exact congrArg Prod.fst (P.stepE_inv u (some (j,z)) a)

theorem down_steps (x : K) : std.down (P.stepDown x) = P.down x := by
  obtain ⟨⟨y,a⟩,rfl⟩ := P.stepE.surjective x
  obtain ⟨⟨u,b⟩,rfl⟩ := std.e.surjective y
  rw [stepDown,Equiv.symm_apply_apply,stepE_apply,down_e]
  exact (P.down_e _ _).symm

theorem down_base (x : K) : P.down (P.stepBase x) = std.down x := by
  obtain ⟨⟨u,b⟩,rfl⟩ := std.e.surjective x
  rw [stepBase,stepE_apply,P.down_e,std.down_e]

theorem down_pre_region (u : K) (j : ℕ) :
    P.stepDown ⁻¹' std.region u j = P.region u (1,j) := by
  ext x
  constructor
  · rintro ⟨z,hz⟩
    have e : x = P.stepE (std.part u j z,(P.stepE.symm x).2) :=
      (P.stepE.apply_symm_apply x).symm.trans (congrArg P.stepE (Prod.ext hz.symm rfl))
    rw [e]
    exact ⟨initial.e (z,(P.stepE.symm x).2),(P.stepE_apply u (some (j,z)) _).symm⟩
  rintro ⟨v,rfl⟩
  rw [mem_preimage,stepDown_open]
  exact std.part_mem _ _ _

theorem base_pre_region (u : K) (k j : ℕ) :
    P.stepBase ⁻¹' P.region u (k,j) = if k = 1 then std.region u j else ∅ := by
  ext x
  constructor
  · intro h
    rcases std.view x with ⟨v,rfl⟩|⟨v,i,z,rfl⟩
    · rw [mem_preimage,P.first_base] at h
      exact (P.tip_out _ _ _ h).elim
    rw [mem_preimage,P.first_part] at h
    obtain ⟨rfl,e⟩ := P.disjoint (P.part_mem v (1,i) (std.tip z)) h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [ite_eq_left rfl]
    exact std.part_mem _ _ _
  · split
    · rintro ⟨v,rfl⟩
      subst k
      rw [mem_preimage,first_part]
      exact P.part_mem _ _ _
    exact fun h => h.elim

theorem stepDown_cont : Continuous P.stepDown := by
  apply std.cont_of_parts
  · have he : std.down ∘ P.stepDown = P.down := funext P.down_steps
    rw [he]
    exact P.cont
  intro u i
  rw [down_pre_region]
  exact ⟨P.clopen _ _, P.part_on ((std.part_cont u i).comp std.cont) (P.stepDown_open _ _)⟩

theorem stepBase_cont : Continuous P.stepBase := by
  apply P.cont_of_parts
  · have he : P.down ∘ P.stepBase = std.down := funext P.down_base
    rw [he]
    exact std.cont
  rintro u ⟨k,j⟩
  rw [base_pre_region]
  split
  · subst k
    exact ⟨std.clopen _ _,std.part_on ((P.part_cont u (1,j)).comp std.base_cont)
      (P.first_part _ _)⟩
  exact ⟨isClopen_empty,continuousOn_empty _⟩


theorem stepPart_props (x : K) (i : Slot) :
    Continuous (P.stepPart x i) ∧ IsClopen (range (P.stepPart x i)) := by
  rcases std.view x with ⟨u,rfl⟩|⟨u,j,z,rfl⟩
  · obtain ⟨k,j⟩ := i
    rw [show P.stepPart (std.tip u) (k,j) = P.part u (defer k,j) from
      funext (P.second_base u k j)]
    exact ⟨P.part_cont _ _,P.clopen _ _⟩
  rw [show P.stepPart (std.part u j z) i = P.part u (1,j) ∘ initial.part z i from
    funext (P.second_part u j z i),range_comp]
  exact ⟨(P.part_cont _ _).comp (initial.part_cont _ _),
    (P.chart _ _).clopen_image (P.clopen _ _).2 (initial.clopen _ _)⟩

def next : Form Slot where
  e := P.stepE
  baseCont := P.stepBase_cont
  partCont := fun u i => (P.stepPart_props u i).1
  partCl := fun u i => (P.stepPart_props u i).2
  downCont := P.stepDown_cont

theorem next_base (u : K) : P.next.tip (std.tip u) = P.tip u := P.first_base u
theorem next_q (u : K) (j : ℕ) (z : K) :
    P.next.tip (std.part u j z) = P.part u (1,j) (std.tip z) := P.first_part _ _ _
theorem next_part (u : K) (k j : ℕ) (v : K) :
    P.next.part (std.tip u) (k,j) v = P.part u (defer k,j) v := P.second_base _ _ _ _
theorem next_both (u : K) (j : ℕ) (z : K) (i : Slot) (v : K) :
    P.next.part (std.part u j z) i v = P.part u (1,j) (initial.part z i v) :=
  P.second_part _ _ _ _ _
theorem next_down_tip (u : K) : P.next.down (P.tip u) = std.tip u := P.stepDown_tip _
theorem next_down_late (u : K) (k j : ℕ) (v : K) :
    P.next.down (P.part u (defer k,j) v) = std.tip u := P.stepDown_keep _ _ _ _
theorem next_down_now (u : K) (j : ℕ) (v : K) :
    P.next.down (P.part u (1,j) v) = std.part u j (std.down v) := P.stepDown_open _ _ _
theorem next_down (x : K) : std.down (P.next.down x) = P.down x := P.down_steps x


def IsWing (z : K) (f : K → K) : Prop :=
  ∃ (h : z.free) (j : ℕ), ∀ x, f x = K.wing z h j x

theorem IsWing.compose {u z : K} {f g : K → K} (h : IsWing u f) (k : IsWing z g) :
    IsWing (f z) (f ∘ g) := by
  obtain ⟨ha,i,e⟩ := h
  obtain ⟨hz,j,w⟩ := k
  rw [e z]
  exact ⟨(wing_free z).mpr hz,j,fun x => by rw [comp_apply,e,w,wing_wing]⟩

theorem natural_next (h : P.Natural) : P.next.Natural := by
  constructor
  · intro d z
    rcases std.view z with ⟨u,rfl⟩|⟨u,j,z,rfl⟩
    · rw [next_base,std_natural.tip_T,next_base,h.tip_T]
    rw [next_q,std_natural.part_T,next_q,h.part_T,std_natural.tip_T]
  · rintro d z ⟨k,l⟩ v
    rcases std.view z with ⟨u,rfl⟩|⟨u,j,z,rfl⟩
    · rw [next_part,std_natural.tip_T,next_part,h.part_T]
    rw [next_both,std_natural.part_T,next_both,h.part_T,initial_natural.part_T]
  · intro z
    rcases std.view z with ⟨u,rfl⟩|⟨u,j,z,rfl⟩
    · rw [next_base,h.tip_first,std_natural.tip_first]
    rw [next_q,h.part_first,std_natural.part_first]
  · rintro z ⟨k,l⟩
    change IsWing _ _
    rcases std.view z with ⟨u,rfl⟩|⟨u,j,z,rfl⟩
    · rw [next_base,show P.next.part (std.tip u) (k,l) = P.part u (defer k,l)
        from funext (P.next_part u k l)]
      exact h.as_wing _ _
    rw [next_q,show P.next.part (std.part u j z) (k,l) =
      P.part u (1,j) ∘ initial.part z (k,l) from funext (P.next_both u j z (k,l))]
    exact IsWing.compose (h.as_wing _ _) (initial_natural.as_wing z (k,l))

theorem up_next (f : K → K) (x : K) : P.next.up (std.up f) x = P.up f x := by
  rcases P.next.view x with ⟨u,rfl⟩|⟨u,⟨k,l⟩,v,rfl⟩
  · rw [P.next.up_tip]
    rcases std.view u with ⟨z,rfl⟩|⟨z,j,y,rfl⟩
    · rw [std.up_tip,next_base,next_base,P.up_tip]
    rw [std.up_part,next_q,next_q,P.up_part]
  rw [P.next.up_part]
  rcases std.view u with ⟨z,rfl⟩|⟨z,j,y,rfl⟩
  · rw [std.up_tip,next_part,next_part,P.up_part]
  rw [std.up_part,next_both,next_both,P.up_part]

end Form

def layers : ℕ → Form Slot
  | 0 => initial
  | n+1 => (layers n).next

theorem layers_natural (n : ℕ) : (layers n).Natural := by
  induction n with
  | zero => exact initial_natural
  | succ n ih => exact (layers n).natural_next ih

def piAt (n : ℕ) := (layers n).down

theorem pi_cont (n : ℕ) : Continuous (piAt n) := (layers n).cont
theorem pi_T (n : ℕ) (p : C) (x : K) : piAt n (T p x) = T p (piAt n x) :=
  (layers_natural n).down_T _ _
theorem pi_prev (n : ℕ) (x : K) : std.down (piAt (n+1) x) = piAt n x :=
  (layers n).next_down _
theorem pi_lower {m n : ℕ} (h : m ≤ n) {x y : K} (e : piAt n x = piAt n y) :
    piAt m x = piAt m y := by
  induction n, h using Nat.le_induction with
  | base => exact e
  | succ n _ ih =>
    apply ih
    rw [← pi_prev n,← pi_prev n y,e]

theorem up_lower {m n : ℕ} (h : m ≤ n) (f : K → K) :
    ∃ g : K → K, (layers m).up f = (layers n).up g := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨_,rfl⟩
  | succ n _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨std.up g,hg.trans (funext ((layers n).up_next g)).symm⟩

end BranchSpace

