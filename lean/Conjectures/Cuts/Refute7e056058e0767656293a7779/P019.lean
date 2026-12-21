import Conjectures.Cuts.Refute7e056058e0767656293a7779.P011
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P017

/-! Auxiliary cross-pair hypotheses for a newly created role. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

def toll (p : ℕ) : ℝ := (alphaZero p / (t p:ℝ)) / beta p

structure Accepted {V : Type} [Fintype V] (p : ℕ) (ν σ : Prob V)
    (L : ℝ) (W : V → V → ℝ) : Prop where
  lo : 0 ≤ L
  hi : L ≤ cap p
  bound : ∀ x y, 0 ≤ W x y ∧ W x y ≤ Real.exp L
  ku : ∀ f g : V → ℝ, Mask f → Mask g →
    (ν.prod σ).avg (fun z => W z.1 z.2 * (f z.1 * g z.2)) ≤
      (1+delta p)*(ν.avg f * σ.avg g) + Real.exp (-(sc p 500))
  norm : ∀ f g : V → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    ν.avg f = 1 → σ.avg g = 1 →
    (ν.prod σ).avg (fun z => W z.1 z.2 / 2 * (f z.1)^(1-toll p) * (g z.2)^(1-toll p)) ≤ 1

def ArrivalAt (p : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (ν σ : Prob V),
    Accepted p ν σ 0 (fun _ _ => 1) ∧
    ∀ (S D : V → V → Prop) (L : ℝ) (P : Prob (V × V)),
    Sender p ν σ S D L P →
    ∃ W : V → V → ℝ, Accepted p ν σ (L+sc p 220) W ∧
      (4:ℝ)/5 ≤ (ν.prod σ).avg (fun z => W z.1 z.2) ∧
      ∀ x y, 0 < W x y → S x y ∧ D x y

end R3.Promotion

end

/-! Factorization of a copied product over the positions that all carry
one original type. Each of these positions interacts only with the old
positions, since the copied scopes are injective on their source types. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion

variable {I J V : Type} [DecidableEq J] [Fintype I] [DecidableEq I] [Nonempty V]

def marked (m : I → J) (O : Finset I) (j : I) (E : Finset (Finset J)) :=
  (slots m (insert j O) E).filter (j ∈ ·)

theorem marked_iff {m : I → J} {O : Finset I} {j : I}
    {E : Finset (Finset J)} {e : Finset I} :
    e ∈ marked m O j E ↔ e.image m ∈ E ∧ Set.InjOn m (e : Set I) ∧ e ⊆ insert j O ∧ j ∈ e := by
  rw [marked,mem_filter,slot_iff]
  tauto

theorem slot_insert {m : I → J} (O : Finset I) (j : I) (L : Finset I) (E : Finset (Finset J))
    (hc : ∀ i ∈ L, m i = m j) :
    slots m (insert j (O ∪ L)) E = marked m O j E ∪ slots m (O ∪ L) E := by
  ext e
  constructor
  · intro h
    obtain ⟨he,hi,hs⟩ := slot_iff.mp h
    by_cases hj : j ∈ e
    · refine mem_union_left _ (marked_iff.mpr ⟨he,hi,?_,hj⟩)
      intro i h'
      rcases mem_insert.mp (hs h') with h|h
      · exact mem_insert.mpr (Or.inl h)
      rcases mem_union.mp h with h|h
      · exact mem_insert_of_mem h
      exact mem_insert.mpr (Or.inl (hi h' hj (hc _ h)))
    · refine mem_union_right _ (slot_iff.mpr ⟨he,hi,?_⟩)
      intro i h'
      exact (mem_insert.mp (hs h')).resolve_left (fun h => hj (h ▸ h'))
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨he,hi,hs,_⟩ := marked_iff.mp h
      exact slot_iff.mpr ⟨he,hi,hs.trans (insert_subset_insert j subset_union_left)⟩
    · exact slots_mono m (subset_insert ..) E h

theorem slots_factor {m : I → J} (O : Finset I) (L : Finset I) (E : Finset (Finset J))
    (hs : ∀ i ∈ L, i ∉ O) (hc : ∀ i ∈ L, ∀ j ∈ L, m i = m j)
    (K : Fac J V) (x : I → V) :
    mulF (relabelFac m K) (slots m (O ∪ L) E) x =
      mulF (relabelFac m K) (slots m O E) x *
        ∏ j ∈ L, mulF (relabelFac m K) (marked m O j E) x := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    have h₀ (i) (hi : i ∈ L) : m i = m j :=
      hc i (mem_insert_of_mem hi) j (mem_insert_self ..)
    have h₁ (i) (hi : i ∈ L) := hs i (mem_insert_of_mem hi)
    have h₂ (i) (hi : i ∈ L) (i') (hi' : i' ∈ L) := (h₀ i hi).trans (h₀ i' hi').symm
    have hd : Disjoint (marked m O j E) (slots m (O ∪ L) E) := by
      refine disjoint_left.mpr fun e he he' => ?_
      have hm := (slot_iff.mp he').2.2 ((marked_iff.mp he).2.2.2)
      exact (mem_union.mp hm).elim (hs j (mem_insert_self ..)) hj
    rw [union_insert,slot_insert O j L E h₀, prod_insert hj]
    have hmul (s t : Finset (Finset I)) (h : Disjoint s t) :
        mulF (relabelFac m K) (s ∪ t) x =
          mulF (relabelFac m K) s x * mulF (relabelFac m K) t x := prod_union h
    rw [hmul _ _ hd,ih h₁ h₂]
    ring

theorem marked_dep (m : I → J) (O : Finset I) (j : I) (E : Finset (Finset J))
    (K : Fac J V) :
    Depends (insert j O) (mulF (relabelFac m K) (marked m O j E)) :=
  copy_mul_dep K m fun _ h => (marked_iff.mp h).2.2.1

theorem marked_swap {m : I → J} {O : Finset I} {j Y : I}
    (hj : j ∉ O) (hy : Y ∉ O) (hm : m j = m Y)
    (E : Finset (Finset J)) (K : Fac J V) (hK : ∀ e ∈ E, Depends e (K e))
    (x : I → V) :
    mulF (relabelFac m K) (marked m O j E) x =
      mulF (relabelFac m K) (marked m O Y E) (Function.update x Y (x j)) := by
  let u : I → I := Function.update id Y j
  have hit : u Y = j := Function.update_self ..
  have he (i : I) (hi : i ∈ O) : u i = i := by
    have h : i ≠ Y := fun hh => hy (hh ▸ hi)
    simp [u,h]
  have hu : Set.InjOn u (insert Y O : Finset I) := by
    intro a ha b hb h
    rcases mem_insert.mp ha with ha'|ha'
    · rw [ha',hit] at h
      rcases mem_insert.mp hb with hb'|hb'
      · exact ha'.trans hb'.symm
      · rw [he _ hb'] at h
        exact (hj (h.symm ▸ hb')).elim
    · rw [he _ ha'] at h
      rcases mem_insert.mp hb with hb'|hb'
      · rw [hb',hit] at h
        exact (hj (h ▸ ha')).elim
      · rw [he _ hb'] at h
        exact h
  have hmo : m ∘ u = m := by
    funext i
    by_cases h : i = Y
    · rw [h,Function.comp_apply,hit,hm]
    · simp [u,h]
  have hI : (insert Y O).image u = insert j O := by
    rw [image_insert,hit, image_congr (g := id) (fun i hi => he i hi),image_id]
  have hslot := slots_image m hu E
  rw [hI,hmo] at hslot
  have heq : marked m O j E = (marked m O Y E).image (Finset.image u) := by
    unfold marked
    rw [hslot,filter_image]
    apply congrArg (Finset.image (Finset.image u))
    apply filter_congr
    intro e h
    constructor
    · intro hy'
      obtain ⟨i,hi,hij⟩ := mem_image.mp hy'
      have he := hu ((slot_iff.mp h).2.2 hi) (mem_insert_self Y O) (hij.trans hit.symm)
      exact he ▸ hi
    · intro hy'
      exact mem_image.mpr ⟨Y,hy',hit⟩
  rw [heq]
  let R := marked m O Y E
  have ha : ∀ e ∈ R, e ⊆ insert Y O := fun _ he => (marked_iff.mp he).2.2.1
  rw [← copy_mul hu ha (fun e _ => relabel_depends m K (e.image u))]
  have hval : x ∘ u = Function.update x Y (x j) := by
    funext i
    by_cases h : i = Y <;> simp [h,u]
  rw [hval]
  refine prod_congr rfl fun e he => ?_
  obtain ⟨hE,hi,hs,_⟩ := marked_iff.mp he
  have hi' : Set.InjOn m (e.image u : Set I) := by
    intro a' ha' b' hb' hab
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb' 
    have h' : Set.InjOn (m ∘ u) (e : Set I) := hmo.symm ▸ hi
    exact congrArg u (h' ha hb hab)
  have h' : (e.image u).image m ∈ E := by rw [image_image,hmo]; exact hE
  rw [← hval,relabel_eq (relabel_depends m K _) (hu.mono hs) (x ∘ u) x (fun _ _ => rfl)]
  rw [relabel_eq (hK _ h') hi' x (fillFrom m e (x ∘ u)) ?_]
  · rw [image_image,hmo]
    rfl
  · intro y hy'
    obtain ⟨i,hi₀,rfl⟩ := mem_image.mp hy'
    have hei : m (u i) = m i := congrFun hmo i
    rw [hei,fillFrom_apply hi _ hi₀]
    rfl

def arm (m : I → J) (O : Finset I) (Y : I) (E T : Finset (Finset J))
    (K F : Fac J V) (x : I → V) (v : V) : ℝ :=
  mulF (relabelFac m K) (marked m O Y E) (Function.update x Y v) *
  mulF (relabelFac m F) (marked m O Y T) (Function.update x Y v)

theorem arm_dep (m : I → J) (O : Finset I) (Y : I) (E T : Finset (Finset J))
    (K F : Fac J V) (v : V) : Depends O (fun x => arm m O Y E T K F x v) := by
  intro x y h
  have eq (i) (hi : i ∈ insert Y O) :
      Function.update x Y v i = Function.update y Y v i := by
    by_cases he : i = Y
    · simp [he]
    simp only [Function.update_of_ne he]
    exact h i ((mem_insert.mp hi).resolve_left he)
  exact congrArg₂ (· * ·) (marked_dep _ _ _ _ _ _ _ eq) (marked_dep _ _ _ _ _ _ _ eq)

theorem arm_nn (m : I → J) (O : Finset I) (Y : I) {E T : Finset (Finset J)}
    {K F : Fac J V} {L D : ℝ} (hK : BoundedFac K E L) (hF : BoundedFac F T D)
    (x : I → V) (v : V) : 0 ≤ arm m O Y E T K F x v := by
  have he := hK.relabel m (marked m O Y E) (fun _ h => (marked_iff.mp h).1)
  have ht := hF.relabel m (marked m O Y T) (fun _ h => (marked_iff.mp h).1)
  exact mul_nonneg (prod_nonneg fun i hi => ((he i hi).2 _).1)
    (prod_nonneg fun i hi => ((ht i hi).2 _).1)

theorem split_view {m : I → J} (O : Finset I) (Y : I) (L : Finset I)
    {E T : Finset (Finset J)} {K F : Fac J V}
    (hy : Y ∉ O) (hs : ∀ i ∈ L, i ∉ O) (hc : ∀ i ∈ L, m i = m Y)
    (hK : ∀ e ∈ E, Depends e (K e)) (hF : ∀ e ∈ T, Depends e (F e)) (x : I → V) :
    view m (O ∪ L) E T K F x =
      view m O E T K F x * ∏ j ∈ L, arm m O Y E T K F x (x j) := by
  have ht (i) (hi : i ∈ L) (j) (hj : j ∈ L) := (hc i hi).trans (hc j hj).symm
  unfold view
  rw [slots_factor O L E hs ht K, slots_factor O L T hs ht F,
    mul_mul_mul_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [marked_swap (hs j hj) hy (hc _ hj) E K hK,marked_swap (hs j hj) hy (hc _ hj) T F hF]
  rfl

theorem insert_view {m : I → J} (O : Finset I) (Y j : I)
    {E T : Finset (Finset J)} {K F : Fac J V}
    (hy : Y ∉ O) (hj : j ∉ O) (hc : m j = m Y)
    (hK : ∀ e ∈ E, Depends e (K e)) (hF : ∀ e ∈ T, Depends e (F e)) (x : I → V) :
    view m (insert j O) E T K F x = view m O E T K F x * arm m O Y E T K F x (x j) := by
  simpa only [union_singleton, prod_singleton] using split_view (m := m) O Y {j} hy
    (fun i hi => (mem_singleton.mp hi).symm ▸ hj) (fun i hi => (mem_singleton.mp hi).symm ▸ hc)
    hK hF x

end R3.Promotion

end

/-! The arms meeting a batch share only the two future vertices. Their
weighted failure probability is a power of a one-coordinate average. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open R3.Count

variable {I J V : Type} [DecidableEq I] [Fintype J] [DecidableEq J]

def duo (i Y : I) : J ⊕ Bool → I := Sum.elim (fun _ => i) (fun _ => Y)
def armEdge (w : J × Bool) : Finset (J ⊕ Bool) := {Sum.inr w.2,Sum.inl w.1}

omit [Fintype J] in
theorem edge_inj : Function.Injective (armEdge (J:=J)) := by
  intro u v he
  have hl : Sum.inl u.1 ∈ armEdge v := he ▸ (show Sum.inl u.1 ∈ armEdge u by simp [armEdge])
  have hr : Sum.inr u.2 ∈ armEdge v := he ▸ (show Sum.inr u.2 ∈ armEdge u by simp [armEdge])
  exact Prod.ext (by simpa [armEdge] using hl) (by simpa [armEdge] using hr)

omit [Fintype J] [DecidableEq J] in
theorem duo_image (i Y : I) (e : Finset (J ⊕ Bool)) :
    e.image (duo i Y) ⊆ {Y,i} := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  cases a <;> simp [duo]

theorem duo_no_face (i Y : I) {T : Finset (Finset I)} (ht : ∀ t ∈ T, t.card = 3) :
    slots (duo (J:=J) i Y) univ T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have h := ht _ (slot_iff.mp he).1
  have h' := card_le_card (duo_image i Y e)
  have h'' := card_insert_le Y ({i} : Finset I)
  rw [card_singleton] at h''
  omega

theorem duo_edges {i Y : I} (hi : Y ≠ i) {E : Finset (Finset I)}
    (hc : ∀ e ∈ E, e.card = 2) (he : {Y,i} ∈ E) :
    slots (duo (J:=J) i Y) univ E = univ.image armEdge := by
  ext e
  constructor
  · intro h
    obtain ⟨h,hn,hs⟩ := slot_iff.mp h
    have ht := (card_image_iff.mpr hn).symm.trans (hc _ h)
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ht
    have hd : duo i Y x ≠ duo i Y y :=
      fun g => hxy (hn (by simp) (by simp) g)
    cases x with
    | inl j =>
      cases y with
      | inl l => exact (hd rfl).elim
      | inr b => exact mem_image.mpr ⟨(j,b),mem_univ _,pair_comm _ _⟩
    | inr b =>
      cases y with
      | inl j => exact mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩
      | inr c => exact (hd rfl).elim
  · intro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    refine slot_iff.mpr ⟨?_,?_,subset_univ _⟩
    · simpa [armEdge,duo] using he
    · rw [← card_image_iff]
      simp [armEdge,duo,hi]

theorem duo_score [Nonempty V] {i Y : I} (hi : Y ≠ i) {E T : Finset (Finset I)}
    (hs : SimpleScopes E T) (he : {Y,i} ∈ E)
    (K F : Fac I V) (hk : Depends {Y,i} (K {Y,i})) (z : J ⊕ Bool → V) :
    view (duo i Y) univ E T K F z =
      ∏ j : J, (pairAt K Y i (z (.inr false)) (z (.inl j)) *
                  pairAt K Y i (z (.inr true)) (z (.inl j))) := by
  unfold view mulF
  rw [duo_no_face _ _ (fun f hf => (hs.2 f hf).1),prod_empty,mul_one,
      duo_edges hi hs.1 he,prod_image edge_inj.injOn,Fintype.prod_prod_type]
  have h (j : J) (b : Bool) : relabelFac (duo i Y) K (armEdge (j,b)) z =
      pairAt K Y i (z (.inr b)) (z (.inl j)) := by
    let w := fun l => if l = Y then z (.inr b) else z (.inl j)
    have ha : (armEdge (j,b)).image (duo i Y) = {Y,i} := by simp [armEdge,duo]
    have hd : Set.InjOn (duo i Y) (armEdge (j,b) : Set (J ⊕ Bool)) := by
      rw [← card_image_iff,ha]
      simp [armEdge,hi]
    have h' : Depends ((armEdge (j,b)).image (duo i Y))
        (K ((armEdge (j,b)).image (duo i Y))) := by rw [ha]; exact hk
    rw [relabel_eq h' hd z w,ha]
    · rfl
    intro l hl
    simp only [armEdge,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl <;> simp [duo,w,hi.symm]
  exact prod_congr rfl fun j _ => by rw [Fintype.prod_bool,h,h,mul_comm]

theorem duo_empty (i Y : I) {E : Finset (Finset I)} (hc : ∀ e ∈ E, 2 ≤ e.card) :
    slots (duo (J:=J) i Y) (univ.image Sum.inr) E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨h,_,hs⟩ := slot_iff.mp he
  have ht : e.image (duo i Y) ⊆ {Y} := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp (hs ha)
    simp [duo]
  have h' := (hc _ h).trans (card_le_card ht)
  simp at h'

variable [Fintype V] [Nonempty V]

def duoSample (w : V × V) (x : J → V) : J ⊕ Bool → V :=
  Sum.elim x (fun b => if b then w.2 else w.1)

omit [DecidableEq I] in
theorem pair_avg (ν : I → Prob V) (i Y : I) (f : (J ⊕ Bool → V) → ℝ) :
    (Prob.pi (ν ∘ duo i Y)).avg f =
    ((ν Y).prod (ν Y)).avg (fun w => (iid (ν i) J).avg (fun x => f (duoSample w x))) := by
  have hp : Probe (((ν Y).prod (ν Y)).prod (iid (ν i) J))
      (fun z => duoSample z.1 z.2) (ν ∘ duo i Y) univ := by
    intro g
    rw [Prob.avg_prod, Fintype.prod_sum_type]
    simp only [Fintype.prod_sum_type, Fintype.prod_bool,duoSample,duo,Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Bool.false_eq_true,↓reduceIte]
    simp only [Prob.avg_mul,iid,Prob.avg_pi_prod,Prob.avg_prod,Prob.avg_const_mul]
  have h := hp.avg (h := f) (fun x y h => congrArg f (funext fun j => h j (mem_univ _)))
  rw [Prob.avg_prod] at h
  exact h.symm

def responseMass (ν : I → Prob V) (K : Fac I V) (i Y : I)
    (F : V → V → V → Prop) (x y : V) : ℝ :=
  (ν i).avg fun z => if F z x y then pairAt K Y i x z * pairAt K Y i y z else 0

def allMask (D : V → V → Prop) (H : V → V → V → Prop) (x : J ⊕ Bool → V) : ℝ :=
  if D (x (.inr false)) (x (.inr true)) ∧
      ∀ j, H (x (.inl j)) (x (.inr false)) (x (.inr true)) then 1 else 0

omit [DecidableEq J] [Fintype V] [Nonempty V] in
theorem all_mask (D : V → V → Prop) (H : V → V → V → Prop) :
    Mask (allMask (J:=J) D H) := by
  intro x
  unfold allMask
  split <;> norm_num

theorem batch_score (ν : I → Prob V) {i Y : I} (hi : Y ≠ i) {E T : Finset (Finset I)}
    (hs : SimpleScopes E T) (he : {Y,i} ∈ E)
    (K F : Fac I V) (hk : Depends {Y,i} (K {Y,i})) (D : V → V → Prop) (H : V → V → V → Prop) :
    (Prob.pi (ν ∘ duo (J:=J) i Y)).avg (fun z =>
      view (duo i Y) univ E T K F z * allMask D H z) =
      ((ν Y).prod (ν Y)).avg (fun w =>
        if D w.1 w.2 then (responseMass ν K i Y H w.1 w.2)^(Fintype.card J) else 0) := by
  rw [pair_avg]
  congr 1
  funext w
  by_cases hd : D w.1 w.2
  · simp only [hd,↓reduceIte]
    rw [responseMass,← card_univ (α := J),← iid_prod]
    congr 1
    funext x
    rw [duo_score hi hs he K F hk]
    by_cases hx : ∀ j, H (x j) w.1 w.2
    · simp [allMask,duoSample,hd,hx]
    · push Not at hx
      obtain ⟨j,hj⟩ := hx
      have hm : allMask D H (duoSample w x) = 0 := by
        simp [allMask,duoSample,hd]
        exact ⟨j,hj⟩
      rw [hm,mul_zero]
      symm
      exact prod_eq_zero (mem_univ j) (by simp [hj])
  · simp [allMask,duoSample,hd,Prob.avg_zero]

section Bound
variable [Fintype I] {p : ℕ} {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}

def overlaps (ν : I → Prob V) (K : Fac I V) (i Y : I) :=
  responseMass ν K i Y (fun _ _ _ => True)

omit [DecidableEq I] [Fintype I] in
theorem duo_marginal (ν : I → Prob V) (i Y : I) (D : V → V → Prop) :
    (Prob.pi (ν ∘ duo (J:=J) i Y)).avg (allMask D (fun _ _ _ => True)) =
      ((ν Y).prod (ν Y)).mass (fun z => D z.1 z.2) := by
  rw [pair_avg,Prob.mass]
  simp [allMask,duoSample,Prob.avg_const]

theorem overlap_event (H : PromoInput p ν K F E T)
    (hp : 1000 ≤ p) {i Y : I} (hi : Y ≠ i) (he : {Y,i} ∈ E)
    (D : V → V → Prop) :
    ((ν Y).prod (ν Y)).avg (fun w => if D w.1 w.2 then overlaps ν K i Y w.1 w.2 else 0) ≤
      (1+tiny p)*((ν Y).prod (ν Y)).mass (fun z => D z.1 z.2) + err p := by
  let W : Finset (Unit ⊕ Bool) := univ.image Sum.inr
  have hx : ((univ : Finset (Unit ⊕ Bool)).card : ℝ) ≤ sc p 4 := by
    simp only [card_univ,Fintype.card_sum,Fintype.card_unit,Fintype.card_bool]
    exact le_trans (by norm_num : (((1+2 : ℕ)):ℝ) ≤ 1000) (base_large hp (by decide))
  let U := allMask (J:=Unit) D (fun _ _ _ => True)
  have hdep : Depends W U := by
    intro x y h
    have hl := h (.inr false) (mem_image_of_mem _ (mem_univ _))
    have hr := h (.inr true) (mem_image_of_mem _ (mem_univ _))
    simp [U,allMask,hl,hr]
  have hd := H.drop (drop_ready hp) (duo i Y) univ W hx (subset_univ _) U
    (all_mask D (fun _ _ _ => True)) hdep
  have hz : view (duo i Y) W E T K F = fun _ => 1 := by
    funext x
    have h₁ : ∀ e ∈ E, 2 ≤ e.card := fun _ he => (H.simple.1 _ he).ge
    have h₂ : ∀ e ∈ T, 2 ≤ e.card := fun _ he =>
      le_trans (by decide : 2 ≤ 3) (H.simple.2 _ he).1.ge
    simp only [view,W,duo_empty i Y h₁,duo_empty i Y h₂,mulF,prod_empty,mul_one]
  rw [hz] at hd
  simp only [one_mul,U] at hd
  rw [batch_score ν hi H.simple he K F (H.capK _ he).1,duo_marginal] at hd
  simpa only [Fintype.card_unit,pow_one,overlaps] using hd

theorem overlap_tail (H : PromoInput p ν K F E T)
    (hp : 10000 ≤ p) {i Y : I} (hi : Y ≠ i) (he : {Y,i} ∈ E) :
    ((ν Y).prod (ν Y)).mass (fun z => 1+pzero p/2 < overlaps ν K i Y z.1 z.2) ≤
      4*tiny p / pzero p := by
  let D x y := 1+pzero p/2 < overlaps ν K i Y x y
  let P := (ν Y).prod (ν Y)
  let A := fun z : V × V => D z.1 z.2
  have h₀ : P.mass A * (1+pzero p/2) ≤
      P.avg (fun z => if D z.1 z.2 then overlaps ν K i Y z.1 z.2 else 0) := by
    unfold Prob.mass
    rw [← Prob.avg_mul]
    apply P.avg_mono
    intro z
    unfold A
    split
    · next h => rw [one_mul]; exact le_of_lt h
    · simp
  have h₁ : P.mass A * (1+pzero p/2) ≤ (1+tiny p)*P.mass A + err p :=
    h₀.trans (overlap_event H (by omega) hi he D)
  have h₂ := mul_le_mul_of_nonneg_right (response_tol hp) (P.mass_nonneg A)
  apply (le_div_iff₀ (pzero_pos p)).mpr
  change P.mass A * pzero p ≤ 4*tiny p
  linarith only [h₁,h₂,err_tiny (by omega : 1000 ≤ p)]


def misses (c : Finset V → Bool) (z x y : V) : Prop := ¬c {z,x,y} = false

def eligible (p : ℕ) (ν : I → Prob V) (K : Fac I V) (i Y : I)
    (c : Finset V → Bool) (x y : V) : Prop :=
  overlaps ν K i Y x y ≤ 1+pzero p/2 ∧
    pzero p ≤ response (ν i) (pairAt K Y i) (blueMark c) x y

omit [Fintype I] [Nonempty V] in
theorem mass_add_hit (ν : I → Prob V) (K : Fac I V) (i Y : I)
    (c : Finset V → Bool) (x y : V) :
    responseMass ν K i Y (misses c) x y +
      response (ν i) (pairAt K Y i) (blueMark c) x y = overlaps ν K i Y x y := by
  unfold overlaps responseMass response
  rw [← Prob.avg_add]
  congr 1
  funext z
  by_cases hh : c {z,x,y} = false <;> simp [misses,blueMark,hh]

theorem batch_upper (H : PromoInput p ν K F E T) (hp : 10000 ≤ p)
    {i Y : I} (hi : Y ≠ i) (he : {Y,i} ∈ E) (c : Finset V → Bool) :
    (Prob.pi (ν ∘ duo (J:=Fin (batch p)) i Y)).avg (fun z =>
      view (duo i Y) univ E T K F z * allMask (eligible p ν K i Y c) (misses c) z) ≤
      ((Params.t p:ℝ)^4)⁻¹ := by
  rw [batch_score ν hi H.simple he K F (H.capK _ he).1]
  apply Prob.avg_le
  rintro ⟨x,y⟩
  rw [Fintype.card_fin]
  split
  · next h =>
    have hn (u v) : 0 ≤ pairAt K Y i u v := ((H.capK _ he).2 _).1
    have h₀ : 0 ≤ responseMass ν K i Y (misses c) x y := by
      apply Prob.avg_nonneg
      intro z
      split
      · exact mul_nonneg (hn _ _) (hn _ _)
      · exact le_rfl
    have h₁ : responseMass ν K i Y (misses c) x y ≤ 1-pzero p/2 := by
      change eligible p ν K i Y c x y at h
      linarith only [mass_add_hit ν K i Y c x y,h.1,h.2]
    exact (pow_le_pow_left₀ h₀ h₁ (batch p)).trans (batch_bound hp)
  · positivity

end Bound
end R3.Promotion

end

/-! A common population of old anchors, batches of extra copies, and
a pair of distinguished futures. Each test is a projection onto a
small list of these positions. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params Pressure

abbrev ExtraIdx (I : Type) (a l : ℕ) := I × Fin a × Fin l
abbrev Cloud (I : Type) (a l : ℕ) := (I × Option (Fin a × Fin l)) ⊕ Bool

variable {I V : Type} [Fintype I] [DecidableEq I] {a l : ℕ}

def kind (Y : I) : Cloud I a l → I := Sum.elim Prod.fst (fun _ => Y)
def field (a l : ℕ) (O : Finset I) : Finset (Cloud I a l) :=
  univ.filter (Sum.elim (fun x => x.1 ∈ O) (fun _ => True))

omit [DecidableEq I] in
theorem cell_mem (O : Finset I) (i : I) (u : Option (Fin a × Fin l)) :
    Sum.inl (i,u) ∈ field a l O ↔ i ∈ O := by simp [field]

omit [DecidableEq I] in
theorem end_mem (O : Finset I) (b : Bool) : Sum.inr b ∈ field a l O := by simp [field]

def index (T : Finset (ExtraIdx I a l)) (i : I) : Option (Fin a × Fin l) :=
  if h : ∃ r, (i,r) ∈ T then some h.choose else none

def tested (Y : I) (T : Finset (ExtraIdx I a l)) (b : Bool) (i : I) : Cloud I a l :=
  if i = Y then Sum.inr b else Sum.inl (i,index T i)

def anchor (Y : I) (b : Bool) (x : Cloud I a l → V) (i : I) : V :=
  x (tested Y ∅ b i)

omit [Fintype I] in
theorem tested_left (Y : I) (T : Finset (ExtraIdx I a l)) (b : Bool) :
    kind Y ∘ tested Y T b = id := by
  funext i
  by_cases hi : i = Y <;> simp [tested,hi,kind]

omit [Fintype I] in
theorem tested_inj (Y : I) (T : Finset (ExtraIdx I a l)) (b : Bool) :
    Function.Injective (tested Y T b) := by
  apply Function.Injective.of_comp (f := kind Y)
  rw [tested_left]
  exact Function.injective_id

theorem tested_part (Y : I) (T : Finset (ExtraIdx I a l)) (b : Bool) (O : Finset I) :
    (insert Y O).image (tested Y T b) ⊆ field a l O := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  by_cases h : j = Y
  · simp [tested,h,end_mem]
  · simp only [tested,h,↓reduceIte,cell_mem]
    exact (mem_insert.mp hj).resolve_left h

omit [Fintype I] in
theorem index_on (S : Finset I) (f : I → Fin a × Fin l) (i : I) :
    index (S.image fun j => (j,f j)) i = if i ∈ S then some (f i) else none := by
  unfold index
  split
  · next h =>
    obtain ⟨j,hj,he⟩ := mem_image.mp h.choose_spec
    have eq := Prod.mk.inj he
    have hj0 := eq.1
    subst j
    simp only [hj,↓reduceIte]
    exact congrArg some eq.2.symm
  · next h =>
    have hi : i ∉ S := fun hi => h ⟨f i,mem_image.mpr ⟨i,hi,rfl⟩⟩
    simp [hi]

def injectBatch (i : I) (b : Fin a) : Fin l ⊕ Bool → Cloud I a l :=
  Sum.elim (fun u => Sum.inl (i,some (b,u))) Sum.inr

omit [Fintype I] [DecidableEq I] in
theorem injectBatch_inj (i : I) (b : Fin a) :
    Function.Injective (injectBatch (l:=l) i b) := by
  intro x y h
  cases x <;> cases y <;> simp_all [injectBatch]

omit [Fintype I] [DecidableEq I] in
theorem injectBatch_kind (i Y : I) (b : Fin a) :
    kind Y ∘ injectBatch (l:=l) i b = duo i Y := by
  funext j
  cases j <;> rfl

theorem injectBatch_part {i : I} {O : Finset I} (hi : i ∈ O) (b : Fin a) :
    univ.image (injectBatch i b) ⊆ field a l O := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  cases j <;> simp [injectBatch,cell_mem,end_mem,hi]

def liftPair : Empty ⊕ Bool → Cloud I a l := Sum.elim Empty.elim Sum.inr

omit [Fintype I] [DecidableEq I] in
theorem liftPair_inj : Function.Injective (liftPair (I:=I) (a:=a) (l:=l)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [liftPair] <;> contradiction

omit [Fintype I] [DecidableEq I] in
theorem liftPair_kind (Y : I) :
    kind Y ∘ liftPair (a:=a) (l:=l) = duo Y Y := by
  funext j
  cases j with
  | inl h => exact Empty.elim h
  | inr j => rfl

theorem liftPair_part (O : Finset I) :
    univ.image liftPair ⊆ field a l O := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  cases j with
  | inl h => exact Empty.elim h
  | inr j => exact end_mem ..

variable [Fintype V] [Nonempty V] {p : ℕ} {ν : I → Prob V}
  {K F : Fac I V} {E T : Finset (Finset I)}

def weighted (P : Prob V) (W : V → ℝ) (B : V → Prop) :=
  P.avg (fun x => W x * (if B x then 1 else 0))

def sample (ν : I → Prob V) (Y : I) (a l : ℕ) : Prob (Cloud I a l → V) :=
  Prob.pi (ν ∘ kind Y)
def density (K F : Fac I V) (E T : Finset (Finset I)) (O : Finset I) (Y : I)
    (a l : ℕ) : (Cloud I a l → V) → ℝ :=
  view (kind Y) (field a l O) E T K F

theorem pair_up (H : PromoInput p ν K F E T) {O : Finset I} (Y : I) (hp : 1000 ≤ p)
    (hw : ((field a l O).card:ℝ) ≤ sc p 4) (D : V → V → Prop) :
    weighted (sample ν Y a l) (density K F E T O Y a l)
      (fun z => D (z (.inr false)) (z (.inr true))) ≤
    (1+tiny p)*((ν Y).prod (ν Y)).mass (fun z => D z.1 z.2) + err p := by
  let M := allMask (J:=Empty) D (fun _ _ _ => True)
  have h := H.project (drop_ready hp) (kind Y) (field a l O) hw liftPair univ
    liftPair_inj.injOn (liftPair_part O) M (all_mask D (fun _ _ _ => True))
    (fun x y e => congrArg M (funext fun j => e j (mem_univ _)))
  rw [liftPair_kind] at h
  have hz : view (duo (J:=Empty) Y Y) univ E T K F = fun _ => 1 := by
    funext x
    have he : (univ : Finset (Empty ⊕ Bool)) = univ.image Sum.inr := by
      ext e
      cases e with
      | inl h => exact Empty.elim h
      | inr b => simp
    have h₁ : ∀ e ∈ E, 2 ≤ e.card := fun _ he => (H.simple.1 _ he).ge
    have h₂ : ∀ e ∈ T, 2 ≤ e.card := fun _ he =>
      le_trans (by decide : 2 ≤ 3) (H.simple.2 _ he).1.ge
    rw [he]
    simp only [view,duo_empty Y Y h₁,duo_empty Y Y h₂,mulF,prod_empty,mul_one]
  rw [hz] at h
  simp only [one_mul,M] at h
  rw [duo_marginal] at h
  simpa [weighted,sample,density,allMask,liftPair,Function.comp_def] using h

theorem mult_nonnegative {x : ℝ} (hx : 0 < x) : 0 ≤ 1+x := by linarith

theorem batch_up (H : PromoInput p ν K F E T) {O : Finset I} (Y : I) (hp : 10000 ≤ p)
    (hw : ((field a (batch p) O).card:ℝ) ≤ sc p 4)
    {i : I} (hi : i ∈ O) (hy : Y ≠ i) (he : {Y,i} ∈ E) (c : Finset V → Bool) (b : Fin a) :
    weighted (sample ν Y a (batch p)) (density K F E T O Y a (batch p))
      (fun z => eligible p ν K i Y c (z (.inr false)) (z (.inr true)) ∧
        ∀ j, misses c (z (.inl (i,some (b,j)))) (z (.inr false)) (z (.inr true))) ≤
    (1+tiny p)*((t p:ℝ)^4)⁻¹ + err p := by
  let D := eligible p ν K i Y c
  let M := allMask (J:=Fin (batch p)) D (misses c)
  have h := H.project (drop_ready (by omega : 1000 ≤ p)) (kind Y) _ hw
    (injectBatch i b) univ (injectBatch_inj i b).injOn (injectBatch_part hi b) M
    (all_mask D (misses c)) (fun x y e => congrArg M (funext fun j => e j (mem_univ _)))
  rw [injectBatch_kind] at h
  have h₁ := add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (drop_ready (by omega : 1000 ≤ p)).pos
  have h₂ := mul_le_mul_of_nonneg_left (batch_upper H hp hy he c) h₁
  have h₃ := add_le_add h₂ (le_refl (err p))
  refine le_trans ?_ (h.trans h₃)
  apply le_of_eq
  unfold weighted
  congr 1
  funext z
  simp only [M,allMask,injectBatch,D,density, Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
  congr 2


theorem check_up (H : PromoInput p ν K F E T) {O : Finset I} (Y : I) (hp : 1000 ≤ p)
    (hw : ((field a l O).card:ℝ) ≤ sc p 4) (U : Finset (ExtraIdx I a l)) (b : Bool)
    (f : (I → V) → ℝ) (hM : Mask f) (hdep : Depends (insert Y O) f)
    (hf : (Prob.pi ν).avg (fun x => view id (insert Y O) E T K F x * f x) ≤ tiny p) :
    (sample ν Y a l).avg (fun z => density K F E T O Y a l z * f (z ∘ tested Y U b)) ≤
    (1+tiny p)*tiny p + err p := by
  have h := H.project (drop_ready hp) (kind Y) _ hw (tested Y U b) _
    (tested_inj Y U b).injOn (tested_part Y U b O) f hM hdep
  rw [tested_left] at h
  have h0 := add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (drop_ready hp).pos
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hf h0) le_rfl)

end R3.Promotion

end

/-! Counting estimates in the large system. In particular the last
selection can be much smaller than the multiplier tolerances. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

section Weighted
variable {V : Type} [Fintype V] (μ : Prob V) (W : V → ℝ) (hn : ∀ x, 0 ≤ W x)
include hn

theorem w_le (A B : V → Prop) (h : ∀ x, A x → B x) :
    weighted μ W A ≤ weighted μ W B := by
  refine μ.avg_mono fun x => mul_le_mul_of_nonneg_left ?_ (hn x)
  by_cases hh : A x
  · simp [hh,h x hh]
  · simp only [hh,↓reduceIte]
    split <;> norm_num

theorem w_cover {J : Type} (A : V → Prop) (S : Finset J) (B : J → V → Prop)
    (h : ∀ x, A x → ∃ j ∈ S, B j x) :
    weighted μ W A ≤ ∑ j ∈ S, weighted μ W (B j) := by
  unfold weighted
  rw [← Prob.avg_sum μ S (fun j x => W x * (if B j x then 1 else 0))]
  apply μ.avg_mono
  intro x
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hn x)
  have hu : ∀ j ∈ S, 0 ≤ (if B j x then (1:ℝ) else 0) := fun _ _ => by split <;> norm_num
  split
  · next hx =>
    obtain ⟨j,hj,he⟩ := h x hx
    exact le_trans (by simp [he]) (single_le_sum hu hj)
  · exact sum_nonneg hu

theorem w_bound {J : Type} (A : V → Prop) (S : Finset J) (B : J → V → Prop)
    (h : ∀ x, A x → ∃ j ∈ S, B j x) (c : ℝ)
    (hc : ∀ j ∈ S, weighted μ W (B j) ≤ c) :
    weighted μ W A ≤ (S.card:ℝ)*c := by
  refine (w_cover μ W hn A S B h).trans ?_
  exact (sum_le_sum hc).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem w_max {J : Type} [Fintype J] [Nonempty J] (A : V → Prop) (B : J → V → Prop)
    (h : ∀ x, A x → ∃ j, B j x) :
    ∃ j, weighted μ W A ≤ (Fintype.card J:ℝ)*weighted μ W (B j) := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun j => weighted μ W (B j)) univ_nonempty
  refine ⟨j,?_⟩
  rw [← card_univ]
  apply w_bound μ W hn A univ B _ _ hj
  simpa only [mem_univ,true_and] using h

theorem w_total (A B C : V → Prop) :
    μ.avg W ≤ weighted μ W A + weighted μ W B + weighted μ W C +
      weighted μ W (fun x => ¬ A x ∧ ¬ B x ∧ ¬ C x) := by
  unfold weighted
  simp only [← Prob.avg_add]
  apply μ.avg_mono
  intro x
  have hx := hn x
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;>
    simp [ha,hb,hc] <;> linarith

end Weighted

theorem count_budget {T u v e M N : ℝ} (ht : 1000 ≤ T) (hu : u = (T^60)⁻¹)
    (hv : (T^4)⁻¹ ≤ v) (he : e ≤ u) (hm : M ≤ 1) (hn : N ≤ 16*T^33) (hn' : 0 ≤ N)
    (he' : 0 ≤ e) {a b c d : ℝ}
    (ha : a ≤ (1+u)*M + e)
    (hm' : M ≤ 1-1/T + T*(4*u/v))
    (hb : b ≤ T^2*((1+u)*(T^4)⁻¹+e))
    (hc : c ≤ N*((1+u)*u+e))
    (hw : 1-u ≤ a+b+c+d) : 1/(2*T) ≤ d := by
  have h₀ : 0 < T := by linarith
  have h₁ : 1 ≤ T := by linarith
  have h₂ : 0 ≤ u := he'.trans he
  have h₃ : u ≤ 1 := by rw [hu]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  have hv' : 4*u/v ≤ 4*u*T^4 := by
    apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (T^4)⁻¹) hv)
    rw [div_inv_eq_mul]
  have ha' : a ≤ 1-1/T + 4*T^5*u + 2*u := by
    linarith only [ha,he,hm',mul_le_mul_of_nonneg_left hm h₂,
      mul_le_mul_of_nonneg_left hv' h₀.le]
  have hb' : b ≤ 2/T^2 + T^2*u := by
    have heq : T^2*(2*(T^4)⁻¹+u) = 2/T^2+T^2*u := by field_simp
    rw [← heq]
    apply hb.trans
    gcongr
    linarith
  have hc' : c ≤ 48*T^33*u := by
    have hx : (1+u)*u+e ≤ 3*u := by nlinarith
    linarith only [hc,mul_le_mul_of_nonneg_left hx hn',mul_le_mul_of_nonneg_right hn h₂]
  have hd : (3+4*T^5+T^2+48*T^33)*u ≤ 56/T^2 := by
    have h : 3+4*T^5+T^2+48*T^33 ≤ 56*T^58 := by
      linarith only [one_le_pow₀ h₁ (n := 58),
        pow_le_pow_right₀ h₁ (by decide : 5 ≤ 58),pow_le_pow_right₀ h₁ (by decide : 2 ≤ 58),
        pow_le_pow_right₀ h₁ (by decide : 33 ≤ 58)]
    exact (mul_le_mul_of_nonneg_right h h₂).trans_eq (by rw [hu]; field_simp)
  have hlast : 58/T^2 + 1/(2*T) ≤ 1/T := by field_simp; linarith
  simp only [div_eq_mul_inv] at ha' hb' hd hlast ⊢
  linarith only [ha',hb',hc',hw,hd,hlast]

theorem min_size {p : ℕ} (hp : 1000 ≤ p) : 1 ≤ t p := by
  exact_mod_cast (show (1:ℝ) ≤ t p by linarith [t_high hp])

theorem dims {p a : ℕ} (hp : 1000 ≤ p) (ha : a ≤ t p)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ t p) :
    Fintype.card (ExtraIdx I a (batch p)) ≤ (t p)^11 ∧
    (Fintype.card (Cloud I a (batch p)) : ℝ) ≤ sc p 4 := by
  have ht : 1000 ≤ t p := by exact_mod_cast t_high hp
  have hm := min_size hp
  have h₁ : Fintype.card I * (a*(t p)^9) ≤ t p ^ 11 := by
    calc
      _ ≤ t p * (t p * (t p)^9) := by gcongr
      _ = _ := by ring
  have ce (l : ℕ) : Fintype.card (ExtraIdx I a l) = Fintype.card I * (a*l) := by
    change Fintype.card (I × Fin a × Fin l) = _
    simp
  have cf (l : ℕ) : Fintype.card (Cloud I a l) = Fintype.card I * (a*l+1) + 2 := by
    change Fintype.card ((I × Option (Fin a × Fin l)) ⊕ Bool) = _
    simp
  rw [ce,cf,batch]
  refine ⟨h₁,?_⟩
  have h₂ : Fintype.card I * (a * (t p)^9 + 1) + 2 ≤ (t p)^12 := by
    have h₃ : t p ≤ (t p)^11 := Nat.le_self_pow (by decide) _
    have h₄ := Nat.mul_le_mul_right ((t p)^11) ht
    rw [mul_add, mul_one]
    nlinarith
  have h₃ : ((t p:ℝ)^12) ≤ sc p 4 := sc_pow_le (by omega) (by decide) (by omega)
  exact le_trans (by exact_mod_cast h₂) h₃

theorem test_count {p a : ℕ} (hp : 1000 ≤ p) (ha : a ≤ t p)
    {I : Type} [Fintype I] [DecidableEq I] (hi : Fintype.card I ≤ t p) :
    (((univ : Finset Bool) ×ˢ
      ((univ : Finset (ExtraIdx I a (batch p))).powerset.filter (fun S => S.card ≤ 3))).card:ℝ)
        ≤ 16 * (t p:ℝ)^33 := by
  have hm : 1 ≤ t p := min_size hp
  rw [card_product,card_univ,Fintype.card_bool]
  have h₁ := Scores.small_card (univ : Finset (ExtraIdx I a (batch p)))
  rw [card_univ] at h₁
  have h₂ := (dims hp ha hi).1
  have h₃ : 1 ≤ t p ^ 11 := Nat.one_le_pow _ _ hm
  have h₄ : 1 + Fintype.card (ExtraIdx I a (batch p)) ≤ 2*t p ^ 11 := by omega
  have h₅ := Nat.mul_le_mul_left 2 (h₁.trans (Nat.pow_le_pow_left h₄ 3))
  have he : 2*(2*t p^11)^3 = 16*t p^33 := by ring
  rw [he] at h₅
  exact_mod_cast h₅

end R3.Promotion

end

/-! Project a large array down to a representative family with its two
distinguished future positions. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params Site Pressure

variable {p k q l : ℕ} {V : Type} [Fintype V]

def second (p k q : ℕ) : Idx p k q := .inr 1

def region (k : ℕ) (L : Finset (Label p q)) :=
  insert (second p k q) (insert (first p k q) (old (2^k) L))

abbrev Plan (p k q l : ℕ) :=
  (Label p q → Fin (2^k)) × (Idx p k q → Fin l)

abbrev Sheet (p k q l : ℕ) := Cloud (Idx p k q) (2^k) l

def colour (i : Idx p k q) : Fin (2^k) :=
  Sum.elim Prod.snd (fun _ => 0) i

def selectCell (L : Finset (Label p q)) (w : Plan p k q l)
    (i : Idx p k q) : Sheet p k q l :=
  match i with
  | .inl t => .inl (useRep L w.1 (.inl t),some (t.2,w.2 (.inl t)))
  | .inr j => .inr (decide (j = 1))

def restore (u : Sheet p k q l) : Idx p k q :=
  match u with
  | .inl (.inl t,some (i,_)) => .inl (t.1,i)
  | .inr true => second p k q
  | _ => first p k q

theorem select_first (L : Finset (Label p q)) (w : Plan p k q l) :
    selectCell L w (first p k q) = .inr false := rfl

theorem select_second (L : Finset (Label p q)) (w : Plan p k q l) :
    selectCell L w (second p k q) = .inr true := rfl

theorem select_kind (L : Finset (Label p q)) (w : Plan p k q l) :
    kind (first p k q) ∘ selectCell L w = useRep L w.1 := by
  funext i
  cases i with
  | inl t => rfl
  | inr j => exact (fresh_image _ (mem_future_inr _ _ j)).symm

theorem select_old (L : Finset (Label p q)) (w : Plan p k q l) (i : Idx p k q)
    (hi : i ∈ old (2^k) L) :
    selectCell L w i = .inl (useRep L w.1 i,some (colour i,w.2 i)) := by
  cases i with
  | inl t => rfl
  | inr j => simp [old] at hi

theorem select_tag (L : Finset (Label p q)) (w : Plan p k q l) {s : Label p q}
    (hs : s ∈ L) (j : Fin (2^k)) :
    selectCell L w (.inl (s,j)) =
      .inl (.inl (s,w.1 s),some (j,w.2 (.inl (s,j)))) := by
  simp [selectCell,useRep,relabel,copy,hs]

theorem restore_sel (L : Finset (Label p q)) (w : Plan p k q l)
    (i : Idx p k q) (hi : i ∈ region k L) : restore (selectCell L w i) = i := by
  simp only [region,mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · rfl
  · rfl
  cases i with
  | inl t =>
    obtain ⟨s,j⟩ := t
    rw [select_tag _ _ ((mem_old_inl _ _).mp hi)]
    rfl
  | inr j => simp [old] at hi

theorem select_inj (L : Finset (Label p q)) (w : Plan p k q l) :
    Set.InjOn (selectCell L w) (region k L : Set (Idx p k q)) := by
  intro i hi j hj h
  exact (restore_sel _ _ i hi).symm.trans ((congrArg restore h).trans (restore_sel _ _ j hj))

theorem select_part (L : Finset (Label p q)) (w : Plan p k q l) :
    (region k L).image (selectCell L w) ⊆ field (2^k) l (old (2^k) L) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simp only [region,mem_insert] at hj
  rcases hj with rfl|rfl|hj
  · exact end_mem _ true
  · exact end_mem _ false
  rw [select_old _ _ _ hj,cell_mem]
  exact old_image _ hj

theorem select_profile {A : OptProblem (Idx p k q) V} (Z : OptResult A)
    (L : Finset (Label p q)) (w : Plan p k q l) (z : Sheet p k q l → V) (b : Bool)
    (h : ∀ U : Finset (ExtraIdx (Idx p k q) (2^k) l), U.card ≤ 3 →
      ProfileGood p k Z L L (clearCost p k) (z ∘ tested (first p k q) U b)) :
    OldProfile Z L w.1 (z ∘ selectCell L w) (z (.inr b)) := by
  apply expand_profiles Z L w.1 (anchor (first p k q) b z)
  intro r hr S hs
  let f := fun i => (colour (r i),w.2 (r i))
  let U := S.image fun i => (i,f i)
  refine ⟨_,h U (card_image_le.trans hs),?_⟩
  intro i hi
  by_cases hy : i = first p k q
  · simp [tested,hy]
  have ho := pulls_old hr hi hy
  have hm := hr i hi
  have h₀ : index (∅ : Finset (ExtraIdx (Idx p k q) (2^k) l)) i = none := by
    simp [index]
  simp only [Function.comp_apply,tested,hy,↓reduceIte,U,index_on,anchor,h₀,select_old _ _ _ ho,hm]
  by_cases hx : i ∈ S <;> simp only [hx,↓reduceIte,f]

theorem select_size (hp : 1000 ≤ p) (hi : Fintype.card (Idx p k q) ≤ t p)
    (ha : 2^k ≤ t p) : Fintype.card (Plan p k q (batch p)) ≤ (t p^10)^(t p) := by
  have he : Fintype.card (Label p q) ≤ t p := by
    refine le_trans (Fintype.card_le_of_injective
      (fun r : Label p q => (Sum.inl (r,0) : Idx p k q)) ?_) hi
    intro s r hr
    exact (Prod.mk.inj (Sum.inl.inj hr)).1
  have ht := min_size hp
  unfold Plan
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have eq : t p ^ 10 = t p * batch p := by simp only [batch]; ring
  rw [eq,mul_pow]
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right ht he)
  · exact Nat.pow_le_pow_right (Nat.one_le_pow 9 _ ht) hi

end R3.Promotion

end

/-! Union estimates for the simultaneous success of all local projections. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {p a : ℕ} {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}
  {O : Finset I} {Y : I}

def outside (p : ℕ) (ν : I → Prob V) (K : Fac I V) (O : Finset I) (Y : I)
    (D : V → V → Prop) (x y : V) : Prop :=
  ¬D x y ∨ ∃ i ∈ O, 1+pzero p/2 < overlaps ν K i Y x y

def allMiss (p : ℕ) (ν : I → Prob V) (K : Fac I V) (Y : I)
    (c : Finset V → Bool) (j : I × Fin a) (z : Cloud I a (batch p) → V) : Prop :=
  eligible p ν K j.1 Y c (z (.inr false)) (z (.inr true)) ∧
    ∀ r, misses c (z (.inl (j.1,some (j.2,r)))) (z (.inr false)) (z (.inr true))

def casesSet (I : Type) [Fintype I] [DecidableEq I] (a l : ℕ) :=
  (univ : Finset Bool) ×ˢ ((univ : Finset (ExtraIdx I a l)).powerset.filter fun S => S.card ≤ 3)

def success (p : ℕ) (ν : I → Prob V) (K : Fac I V) (O : Finset I) (Y : I)
    (D : V → V → Prop) (c : Finset V → Bool) (B : (I → V) → Prop)
    (z : Cloud I a (batch p) → V) : Prop :=
  (¬outside p ν K O Y D (z (.inr false)) (z (.inr true))) ∧
  (¬∃ j ∈ O ×ˢ (univ : Finset (Fin a)), allMiss p ν K Y c j z) ∧
  (¬∃ j ∈ casesSet I a (batch p), ¬B (z ∘ tested Y j.2 j.1))

omit [DecidableEq I] [Fintype I] [Nonempty V] in
theorem mask_cut (P : Prob V) (D Bad : V → Prop) :
    P.mass (fun z => ¬ D z ∨ Bad z) ≤ 1 - P.mass D + P.mass Bad := by
  unfold Prob.mass
  rw [← P.avg_one, ← P.avg_sub, ← P.avg_add]
  apply P.avg_mono
  intro z
  by_cases hz : D z <;> by_cases ha : Bad z <;> norm_num [hz,ha,Prob.avg_one]

omit [DecidableEq I] [Fintype I] [Nonempty V] in
theorem w_one (P : Prob V) (D : V → Prop) :
    weighted P (fun _ => 1) D = P.mass D := by
  simp only [weighted,one_mul,Prob.mass]

theorem outside_bound (H : PromoInput p ν K F E T) (hp : 10000 ≤ p)
    (hi : Fintype.card I ≤ t p) (he : ∀ i ∈ O, Y ≠ i ∧ {Y,i} ∈ E)
    {D : V → V → Prop}
    (hd : 1/(t p:ℝ) < ((ν Y).prod (ν Y)).mass (fun z => D z.1 z.2)) :
    ((ν Y).prod (ν Y)).mass (fun z => outside p ν K O Y D z.1 z.2) ≤
      1-1/(t p:ℝ)+(t p:ℝ)*(4*tiny p/pzero p) := by
  apply (mask_cut ((ν Y).prod (ν Y)) (fun z => D z.1 z.2)
    (fun z => ∃ i ∈ O, 1+pzero p/2 < overlaps ν K i Y z.1 z.2)).trans
  apply add_le_add (sub_le_sub_left hd.le _)
  rw [← w_one]
  refine (w_bound ((ν Y).prod (ν Y)) (fun _ => 1) (fun _ => zero_le_one)
    (fun z => ∃ i ∈ O, 1+pzero p/2 < overlaps ν K i Y z.1 z.2) O
    (fun i z => 1+pzero p/2 < overlaps ν K i Y z.1 z.2)
    (fun _ hz => hz) (4*tiny p/pzero p) ?_).trans ?_
  · intro i h
    rw [w_one]
    exact overlap_tail H hp (he i h).1 (he i h).2
  · apply mul_le_mul_of_nonneg_right
    · exact Nat.cast_le.mpr ((card_le_univ O).trans hi)
    · have hu : 0 ≤ tiny p := (drop_ready (p:=p) (by omega)).pos
      have hv : 0 ≤ pzero p := le_of_lt (pzero_pos p)
      exact div_nonneg (mul_nonneg (by norm_num) hu) hv

omit [DecidableEq I] in
theorem size_field (hp : 1000 ≤ p) (hi : Fintype.card I ≤ t p) (ha : a ≤ t p)
    (O : Finset I) :
    ((field a (batch p) O).card:ℝ) ≤ sc p 4 :=
  le_trans (Nat.cast_le.mpr (card_le_univ _)) (dims hp ha hi).2

theorem allMiss_bound (H : PromoInput p ν K F E T) (hp : 10000 ≤ p)
    (hi : Fintype.card I ≤ t p) (ha : a ≤ t p) (he : ∀ i ∈ O, Y ≠ i ∧ {Y,i} ∈ E)
    (c : Finset V → Bool) :
    weighted (sample ν Y a (batch p)) (density K F E T O Y a (batch p))
        (fun z => ∃ j ∈ O ×ˢ (univ : Finset (Fin a)), allMiss p ν K Y c j z) ≤
      (t p:ℝ)^2*((1+tiny p)*((t p:ℝ)^4)⁻¹ + err p) := by
  have hp' : 1000 ≤ p := by omega
  refine (w_bound _ _ (view_nn _ _ H.capK H.capF) _
    (O ×ˢ (univ : Finset (Fin a))) (allMiss p ν K Y c) (fun _ hz => hz)
    ((1+tiny p)*((t p:ℝ)^4)⁻¹ + err p) ?_).trans ?_
  · intro j hj
    have h := (mem_product.mp hj).1
    exact batch_up H Y hp (size_field hp' hi ha O) h (he j.1 h).1 (he j.1 h).2 c j.2
  · apply mul_le_mul_of_nonneg_right
    · rw [card_product,card_univ,Fintype.card_fin,sq,← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.mul_le_mul ((card_le_univ O).trans hi) ha)
    · have h₁ := (drop_ready hp').pos
      have h₂ := (drop_ready hp').add
      positivity

def failBit (B : (I → V) → Prop) (x : I → V) : ℝ := if B x then 0 else 1

theorem local_bound (H : PromoInput p ν K F E T) (hp : 1000 ≤ p)
    (hi : Fintype.card I ≤ t p) (ha : a ≤ t p)
    (B : (I → V) → Prop) (hb : Depends (insert Y O) (failBit B))
    (hf : (Prob.pi ν).avg (fun x => view id (insert Y O) E T K F x * failBit B x) ≤ tiny p) :
    weighted (sample ν Y a (batch p)) (density K F E T O Y a (batch p))
      (fun z => ∃ j ∈ casesSet I a (batch p), ¬B (z ∘ tested Y j.2 j.1)) ≤
    ((casesSet I a (batch p)).card:ℝ)*((1+tiny p)*tiny p + err p) := by
  refine w_bound (sample ν Y a (batch p)) (density K F E T O Y a (batch p))
    (view_nn _ _ H.capK H.capF)
    (fun z => ∃ j ∈ casesSet I a (batch p), ¬B (z ∘ tested Y j.2 j.1))
    (casesSet I a (batch p)) (fun j z => ¬B (z ∘ tested Y j.2 j.1))
    (fun _ hz => hz) _ ?_
  intro j _
  have hm : Mask (failBit B) := by
    intro x
    unfold failBit
    split <;> norm_num
  refine le_trans ?_ (check_up H Y hp (size_field hp hi ha O) j.2 j.1 (failBit B) hm hb hf)
  apply le_of_eq
  unfold weighted
  congr 1
  funext z
  dsimp only [failBit]
  by_cases h : B (z ∘ tested Y j.2 j.1) <;> simp only [h,not_true,not_false_eq_true,↓reduceIte]

theorem many_success (H : PromoInput p ν K F E T) (hp : 10000 ≤ p)
    (hprod : ProductEstimate p) (hi : Fintype.card I ≤ t p) (ha : a ≤ t p)
    (he : ∀ i ∈ O, Y ≠ i ∧ {Y,i} ∈ E) (D : V → V → Prop)
    (hd : 1/(t p:ℝ) < ((ν Y).prod (ν Y)).mass (fun z => D z.1 z.2))
    (c : Finset V → Bool) (B : (I → V) → Prop)
    (hb : Depends (insert Y O) (failBit B))
    (hf : (Prob.pi ν).avg (fun x => view id (insert Y O) E T K F x * failBit B x) ≤ tiny p) :
    1/(2*(t p:ℝ)) ≤ weighted (sample ν Y a (batch p)) (density K F E T O Y a (batch p))
      (success p ν K O Y D c B) := by
  have hp' : 1000 ≤ p := by omega
  have hsize := size_field hp' hi ha O
  have hm := H.mass hprod (kind Y) _ hsize
  have hb' := pair_up H Y hp' hsize (outside p ν K O Y D)
  refine count_budget (t_high hp') rfl (pzero_large hp) (err_tiny hp')
    (Prob.mass_le_one _ _) (test_count hp' ha hi) (by positivity) (drop_ready hp').add
    hb' (outside_bound H hp hi he hd) (allMiss_bound H hp hi ha he c)
    (local_bound H hp' hi ha B hb hf) ?_
  refine le_trans ?_ (w_total _ _ (view_nn _ _ H.capK H.capF) _ _ _)
  unfold sample
  change 1-tiny p ≤ _
  linarith only [(abs_le.mp hm).1,tiny_s20 hp']

end R3.Promotion

end

/-! For each successful configuration we choose the common representative
of every class and a different batch for each of its copied labels. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Site Params Pressure

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Idx p k q) V} {L C : Finset (Label p q)}
  {ν : Idx p k q → Prob V} {r : Label p q}

def live (G : Input V p k q) (Z : OptResult A) (L C : Finset (Label p q)) (r : Label p q) :=
  SplitActive G L C 0 (roleSignal Z.ν Z.K G.c) (pzero p) r.1

def wins (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q)) (r : Label p q)
    (rep : Label p q → Fin (2^k)) (x : Idx p k q → V) : Prop :=
  Both G Z L r rep x (x (first p k q)) (x (second p k q))

theorem wins_dep (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (r : Label p q) (rep : Label p q → Fin (2^k)) :
    Depends (region k L) (fun x => if wins G Z L r rep x then (1:ℝ) else 0) := by
  intro x y h
  have h₁ := h (first p k q) (by simp [region])
  have h₂ := h (second p k q) (by simp [region])
  have h₃ := both_dep G Z L r rep (y (first p k q)) (y (second p k q)) x y
    (fun i hi => h i (mem_insert_of_mem (mem_insert_of_mem hi)))
  simp only [wins,h₁,h₂,h₃]
  congr 1

theorem pick_role (G : Input V p k q) (Z : OptResult A)
    (hν : ∀ i ∈ old (2^k) L, ν i = Z.ν i)
    (u v : V)
    (h : ¬outside p ν Z.K (old (2^k) L) (first p k q) (live G Z L C r) u v) :
    ∃ rep : Label p q → Fin (2^k), ∀ s ∈ L, s.1 = r.1 →
      eligible p ν Z.K (.inl (s,rep s)) (first p k q) G.c u v := by
  have hd : live G Z L C r u v := by_contra fun hd => h (Or.inl hd)
  refine Classical.axiomOfChoice (β:=fun _ : Label p q => Fin (2^k))
    (r:=fun s i => s ∈ L → s.1 = r.1 → eligible p ν Z.K (.inl (s,i)) (first p k q) G.c u v) ?_
  intro s
  by_cases hs : s ∈ L ∧ s.1 = r.1
  · have hm : s.2 ∈ roleClass L r.1 := by rw [roleClass_mem,← hs.2]; exact hs.1
    obtain ⟨i,_,hi⟩ := hd.2 s.2 hm
    have ho : (Sum.inl (s,i) : Idx p k q) ∈ old (2^k) L := (mem_old_inl _ _).mpr hs.1
    refine ⟨i,fun _ _ => ⟨le_of_not_gt fun he => h (Or.inr ⟨_,ho,he⟩),?_⟩⟩
    rw [hν _ ho]
    rw [← hs.2] at hi
    exact hi
  · exact ⟨0,fun hm he => (hs ⟨hm,he⟩).elim⟩

theorem pick_success (G : Input V p k q) (Z : OptResult A)
    (hp : 1000 ≤ p) (hν : ∀ i ∈ old (2^k) L, ν i = Z.ν i)
    (z : Sheet p k q (batch p) → V)
    (h : success p ν Z.K (old (2^k) L) (first p k q) (live G Z L C r) G.c
      (ProfileGood p k Z L L (clearCost p k)) z) :
    ∃ w : Plan p k q (batch p), wins G Z L r w.1 (z ∘ selectCell L w) := by
  have hd : live G Z L C r (z (.inr false)) (z (.inr true)) :=
    by_contra fun hn => h.1 (Or.inl hn)
  obtain ⟨rep,hr⟩ := pick_role G Z hν _ _ h.1
  have h₀ : 1 ≤ batch p := Nat.one_le_pow _ _ (min_size hp)
  let good := fun (s : Label p q) (j : Fin (2^k)) (b : Fin (batch p)) =>
    G.c {z (.inl (.inl (s,rep s),some (j,b))),z (.inr false),z (.inr true)} = false
  have hh (s : Label p q) (j : Fin (2^k)) :
      ∃ b : Fin (batch p), s ∈ L → s.1 = r.1 → good s j b := by
    by_cases hs : s ∈ L ∧ s.1 = r.1
    · by_contra he
      have ho : (Sum.inl (s,rep s) : Idx p k q) ∈ old (2^k) L := (mem_old_inl _ _).mpr hs.1
      exact h.2.1 ⟨(.inl (s,rep s),j),mem_product.mpr ⟨ho,mem_univ _⟩,
        hr s hs.1 hs.2,fun b hb => he ⟨b,fun _ _ => hb⟩⟩
    · exact ⟨⟨0,h₀⟩,fun hm he => (hs ⟨hm,he⟩).elim⟩
  choose f hf using hh
  let w : Plan p k q (batch p) := (rep,Sum.elim (fun t => f t.1 t.2) (fun _ => ⟨0,h₀⟩))
  have hb (b : Bool) : OldProfile Z L w.1 (z ∘ selectCell L w) (z (.inr b)) := by
    apply select_profile
    intro U hu
    by_contra hn
    exact h.2.2 ⟨(b,U),mem_product.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩⟩,hn⟩
  refine ⟨w,hb false,hb true,hd.1,?_⟩
  intro s hs he j
  rw [Function.comp_apply,select_tag L w hs j]
  exact hf s j hs he

theorem projection_threshold {t u e d C a b : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hu' : u ≤ 1/2) (he : e ≤ d/5) (hd : 0 < d)
    (hc : 0 ≤ C) (hc' : 5*t*C ≤ d⁻¹) (ha : 1/(2*t) ≤ C*a)
    (hb : a ≤ (1+u)*b + e) : d ≤ b := by
  by_contra! hh
  have h₁ : a ≤ 2*d := by
    have h₂ := mul_le_mul_of_nonneg_left hh.le (show 0 ≤ 1+u by linarith)
    nlinarith
  have h₃ := (div_le_iff₀ (by positivity : 0 < 2*t)).mp
    (ha.trans (mul_le_mul_of_nonneg_left h₁ hc))
  rw [← one_div] at hc'
  have h₄ := (le_div_iff₀ hd).mp hc'
  nlinarith

end R3.Promotion

end

/-! Express the two selected futures, and all further copied futures, by
independent one-step averages against a single old-coordinate background. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

theorem first_two {ν π : I → Prob V} {ξ : Prob V} {O : Finset I} {X Y : I}
    (hx : X ∉ O) (hy : Y ∉ O) (hne : Y ≠ X)
    (hπ : ∀ i ∈ O, π i = ν i) (hX : π X = ξ) (hY : π Y = ξ)
    (f : (I → V) → V → V → ℝ) (hf : ∀ u v, Depends O (fun z => f z u v)) :
    (Prob.pi π).avg (fun z => f z (z X) (z Y)) =
      (ξ.prod ξ).avg (fun w => (Prob.pi ν).avg (fun z => f z w.1 w.2)) := by
  rw [centered_avg π X,hX,Prob.avg_prod]
  congr 1
  funext u
  rw [centered_avg π Y,hY]
  congr 1
  funext v
  simp only [Function.update_self, Function.update_of_ne hne]
  refine Eq.trans ?_ (pi_depends hπ (hf u v))
  congr 1
  funext z
  exact hf u v _ _ (fun i hi => by
    rw [Function.update_of_ne (show i ≠ X from fun he => hx (he ▸ hi)),
      Function.update_of_ne (show i ≠ Y from fun he => hy (he ▸ hi))])

theorem copies_avg {ν π : I → Prob V} {ξ : Prob V} {O S : Finset I}
    (hs : ∀ i ∈ S, i ∉ O) (hπ : ∀ i ∈ O, π i = ν i) (hS : ∀ i ∈ S, π i = ξ)
    (G : (I → V) → ℝ) (U : (I → V) → V → ℝ)
    (hg : Depends O G) (hu : ∀ x, Depends O (fun z => U z x)) :
    (Prob.pi π).avg (fun z => G z * ∏ i ∈ S, U z (z i)) =
      (Prob.pi ν).avg (fun z => G z * (ξ.avg (U z))^S.card) := by
  let F := fun z => G z * ∏ i ∈ S, U z (z i)
  have hd : Depends (O ∪ S) F := by
    intro x y h
    have h' (i : I) (hi : i ∈ O) := h i (mem_union_left _ hi)
    unfold F
    refine congrArg₂ (· * ·) (hg _ _ h') (prod_congr rfl ?_)
    intro i hi
    rw [h _ (mem_union_right _ hi)]
    exact hu _ _ _ h'
  have hp : ∀ i ∈ O ∪ S, π i = combine ν (fun _ => ξ) O i := by
    intro i hi
    rcases mem_union.mp hi with ho|ho
    · simp [combine,ho,hπ _ ho]
    · simp [combine,hs _ ho,hS _ ho]
  refine (pi_depends hp hd).trans ?_
  rw [splice_avg]
  congr 1
  funext z
  rw [← iid_prod ξ S (U z)]
  unfold iid
  rw [← Prob.avg_const_mul]
  congr 1
  funext y
  have h (i : I) (hi : i ∈ O) : splice O z y i = z i := by simp [splice,hi]
  unfold F
  refine congrArg₂ (· * ·) (hg _ _ h) (prod_congr rfl ?_)
  intro i hi
  have he : splice O z y i = y i := by simp [splice,hs i hi]
  rw [he]
  exact hu _ _ _ h

omit [Fintype V] in
theorem pair_factor {O : Finset I} {X Y : I} {m : I → I} {E T : Finset (Finset I)}
    {K F : Fac I V} (hx : X ∉ O) (hy : Y ∉ O) (hne : Y ≠ X) (hm : m Y = m X)
    (hK : ∀ e ∈ E, Depends e (K e)) (hF : ∀ e ∈ T, Depends e (F e)) (z : I → V) :
    view m (insert Y (insert X O)) E T K F z =
    view m O E T K F z * arm m O X E T K F z (z X) * arm m O X E T K F z (z Y) := by
  have he : insert Y (insert X O) = O ∪ {Y,X} := by ext; simp
  have h₁ : ∀ i ∈ ({Y,X} : Finset I), i ∉ O := by simp [hx,hy]
  have h₂ : ∀ i ∈ ({Y,X} : Finset I), m i = m X := by simp [hm]
  rw [he,split_view O X _ hx h₁ h₂ hK hF,prod_insert (by simp [hne]),prod_singleton]
  ring

theorem pair_fibers {ν π : I → Prob V} {ξ : Prob V} {O : Finset I} {X Y : I}
    {m : I → I} {E T : Finset (Finset I)} {K F : Fac I V}
    (hx : X ∉ O) (hy : Y ∉ O) (hne : Y ≠ X) (hm : m Y = m X)
    (hπ : ∀ i ∈ O, π i = ν i) (hX : π X = ξ) (hY : π Y = ξ)
    (hK : ∀ e ∈ E, Depends e (K e)) (hF : ∀ e ∈ T, Depends e (F e))
    (B : (I → V) → V → V → Prop) (hB : ∀ x y, Depends O (fun z => B z x y)) :
    weighted (Prob.pi π) (view m (insert Y (insert X O)) E T K F)
      (fun z => B z (z X) (z Y)) =
    (ξ.prod ξ).avg (fun w =>
      fiberMass (Prob.pi ν) (view m O E T K F) (arm m O X E T K F) B w.1 w.2) := by
  let f := fun z u v => if B z u v then
    view m O E T K F z * arm m O X E T K F z u * arm m O X E T K F z v else 0
  have hf (u v : V) : Depends O (fun z => f z u v) := by
    intro x y h
    have h₁ := view_dep m O E T K F x y h
    have h₂ := arm_dep m O X E T K F u x y h
    have h₃ := arm_dep m O X E T K F v x y h
    have h₄ := hB u v x y h
    simp only [f,h₁,h₂,h₃,h₄]
  refine Eq.trans ?_ (first_two hx hy hne hπ hX hY f hf)
  unfold weighted
  congr 1
  funext z
  rw [pair_factor hx hy hne hm hK hF]
  unfold f
  split <;> simp

end R3.Promotion

end
