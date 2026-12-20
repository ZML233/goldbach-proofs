import Conjectures.BenGreen.GowersFixed.Normalization

-- SPDX-License-Identifier: Apache-2.0

/-! The multilinear part of a product of ideals. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

def Doubled (E F : SystemEq ι K V) (s : Finset ι) (f : Form ι K V) : Prop :=
  ∃ P, Good E s P ∧ (∀ e ∈ E, Belongs F (s \ e.1) (P e)) ∧ f = comb E P

lemma double_zero : Doubled E F s 0 := ⟨0,good_zero,fun _ _ => .zero,comb_zero.symm⟩

lemma Doubled.add (h : Doubled E F s f) (h' : Doubled E F s g) : Doubled E F s (f+g) := by
  obtain ⟨P,hP,hp,rfl⟩ := h
  obtain ⟨Q,hQ,hq,rfl⟩ := h'
  exact ⟨P+Q,hP.add hQ,fun e he => (hp e he).add (hq e he),(comb_add ..).symm⟩

lemma Doubled.sum {α : Type} {Z : α → Form ι K V} {S : Finset α}
    (h : ∀ a ∈ S, Doubled E F s (Z a)) : Doubled E F s (∑ a ∈ S, Z a) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact double_zero
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hx => h _ (mem_insert_of_mem hx))

lemma double_one (he : e ∈ E) (hg : Belongs F (s \ e.1) g) (hv : Valid t F) :
    Doubled E F s (e.2*g) := by
  refine ⟨Pi.single e g,good_single (hg.slots hv),?_,(comb_single he _).symm⟩
  intro a _
  by_cases ha : a = e
  · subst a; simpa
  rw [Pi.single_eq_of_ne ha]
  exact .zero

lemma double_prod (hf : Belongs E I f) (hg : Belongs F (s \ I) g)
    (hv : Valid t F) (hi : I ⊆ s) : Doubled E F s (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact double_zero
  | add _ _ h h' => rw [add_mul]; exact h.add h'
  | @prod J a u ha hj hu =>
    rw [mul_assoc,mul_comm u g]
    apply double_one (e := (J,a)) ha _ hv
    rw [← sdiff_union_sdiff_cancel hi hj]
    exact belong_mul hg hu (sdiff_disjoint.mono_right sdiff_subset)

lemma Doubled.flip (h : Doubled E F s f) (hv : Valid s E) : Doubled F E s f := by
  obtain ⟨P,_,hp,rfl⟩ := h
  refine Doubled.sum fun e he => ?_
  rw [mul_comm]
  exact double_prod (hp e he) (by rw [Finset.sdiff_sdiff_eq_self (hv e he).2.1]; exact belong_mem he)
    hv sdiff_subset

lemma Doubled.extend (h : Doubled E F s f) (hv : Valid t F) (he : E ⊆ G) :
    Doubled G F s f := by
  obtain ⟨P,_,hp,rfl⟩ := h
  exact .sum fun e h => double_one (he h) (hp e h) hv

lemma Doubled.belong (h : Doubled E F s f) (hv : Valid s E) : Belongs E s f := by
  obtain ⟨P,hP,_,rfl⟩ := h
  exact comb_belong hv hP (.refl E)

lemma omit_self (h : Belongs E (s \ e.1) g) (he : e.1.Nonempty) :
    Belongs (E.erase e) (s \ e.1) g := by
  apply (belong_core h).extend
  intro a ha
  refine mem_erase.mpr ⟨?_,core_sub ha⟩
  rintro rfl
  obtain ⟨i,hi⟩ := he
  exact (mem_sdiff.mp ((mem_core.mp ha).2 hi)).2 hi

def Free (s : Finset ι) (E : SystemEq ι K V) : Prop :=
  ∀ e ∈ E, ∀ g, Slots K (s \ e.1) g → Belongs (E.erase e) s (e.2*g) →
    Belongs E (s \ e.1) g

def FreeAll (s : Finset ι) (E : SystemEq ι K V) : Prop := ∀ F ⊆ E, Free s F

lemma FreeAll.sub (h : FreeAll s E) (hf : F ⊆ E) : FreeAll s F :=
  fun _ hg => h _ (hg.trans hf)

lemma FreeAll.free (h : FreeAll s E) : Free s E := h _ Subset.rfl

lemma FreeAll.intersect (h : FreeAll s (E ∪ F)) (hd : Disjoint E F)
    (he : Valid s E) (hf : Valid s F) (hx : Belongs E s f) (hy : Belongs F s f) :
    Doubled E F s f := by
  induction E using Finset.strongInductionOn generalizing f with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨e,hem⟩
    · rw [belong_empty hx]
      exact double_zero
    obtain ⟨u,hu,hx'⟩ := peel hx hem he
    have hi : E.erase e ⊆ E := erase_subset _ _
    have hsub : E.erase e ∪ F ⊆ (E ∪ F).erase e := by
      refine union_subset (erase_subset_erase _ subset_union_left) ?_
      exact fun _ hz => mem_erase.mpr ⟨fun h => disjoint_right.mp hd hz (h.symm ▸ hem),
        mem_union_right _ hz⟩
    have hz := h.free e (mem_union_left _ hem) u hu (by
      have hh := belong_sub (hy.extend subset_union_right) (hx'.extend subset_union_left)
      rw [sub_sub_cancel] at hh
      exact hh.extend hsub)
    obtain ⟨a,b,ha,hb,rfl⟩ := belong_split hz
    have hpart := double_one hem hb hf
    have hcut := (hpart.flip he).belong hf
    have hrest : Belongs (E.erase e) s (f-e.2*b) := by
      have hh := belong_times (omit_self ha (he _ hem).1) sdiff_subset
        (show Slots K (s \ (s \ e.1)) e.2 by
          rw [Finset.sdiff_sdiff_eq_self (he _ hem).2.1]; exact (he _ hem).2.2)
      rw [show f-e.2*b = (f-e.2*(a+b)) + a*e.2 by ring]
      exact hx'.add hh
    have hres := ih _ (erase_ssubset hem) (h.sub (union_subset_union hi Subset.rfl))
      (hd.mono_left hi) (he.mono Subset.rfl hi) hrest (belong_sub hy hcut)
    simpa only [sub_add_cancel] using (hres.extend hf hi).add hpart

end BGFixed.Tensor

end

/-! Separating a single level of a relation. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V}

def Block (D : SystemEq ι K V) (I : Finset ι) := ∀ a ∈ D, a.1 = I

def Tested (s : Finset ι) (E D : SystemEq ι K V) : Prop :=
  ∀ P, Good D s P → Belongs E s (comb D P) → ∀ e ∈ D, Belongs E (s \ e.1) (P e)

section
omit [Field K] [AddCommGroup V] [Module K V]
omit [DecidableEq ι] in
lemma Block.sub (h : Block D I) (he : E ⊆ D) : Block E I := fun _ ha => h _ (he ha)
lemma block_level (E : SystemEq ι K V) (I : Finset ι) : Block (level E I) I :=
  fun _ h => (mem_level.mp h).2
end

lemma Block.off (h : Block D I) (hi : I.Nonempty) (hf : Belongs (E ∪ D) (s \ I) f) :
    Belongs E (s \ I) f := by
  refine (belong_core hf).extend fun e he => ?_
  obtain ⟨he,hs⟩ := mem_core.mp he
  rcases mem_union.mp he with he|he
  · exact he
  rw [h e he] at hs
  obtain ⟨i,hi⟩ := hi
  exact False.elim ((mem_sdiff.mp (hs hi)).2 hi)

omit [Field K] [AddCommGroup V] [Module K V] in
lemma erase_left (h : e ∉ D) : (E ∪ D).erase e = E.erase e ∪ D := by
  ext a
  by_cases ha : a = e <;> simp [ha,h]

lemma Free.coeff (h : Free s (E ∪ D)) (hd : Disjoint E D) (hv : Valid s D)
    (hP : Good D s P) (hc : Belongs E s (comb D P)) (he : e ∈ D) :
    Belongs (E ∪ D) (s \ e.1) (P e) := by
  apply h _ (mem_union_right _ he) _ (hP e he)
  rw [union_comm,erase_left (disjoint_right.mp hd he)]
  have hr := comb_belong (hv.mono Subset.rfl (erase_subset e D))
    (hP.mono (erase_subset e D)) (.refl _)
  rw [← comb_erase P he] at hc
  simpa only [add_sub_cancel_right] using belong_sub (hc.extend
    (subset_union_right (s₁ := D.erase e))) (hr.extend subset_union_left)

lemma Free.test (h : Free s (E ∪ D)) (hd : Disjoint E D) (hv : Valid s D)
    (hi : Block D I) : Tested s E D := by
  intro P hP hc e he
  have hx := h.coeff hd hv hP hc he
  rw [hi _ he] at hx ⊢
  exact hi.off (by rw [← hi _ he]; exact (hv e he).1) hx

lemma Tested.transpose (h : Tested s E D) (hv : Valid s D)
    (hf : Belongs D s f) (hg : Belongs E s f) : Doubled E D s f := by
  obtain ⟨P,hP,rfl⟩ := expand hf
  exact Doubled.flip ⟨_,hP,h P hP hg,rfl⟩ hv

lemma Tested.glue (h : Tested s E D) (he : Valid s E) (hv : Valid s D)
    (hd : Disjoint E D) (hf : Free s E) : Free s (E ∪ D) := by
  intro e hem g hg hx
  rcases mem_union.mp hem with ha|ha
  · rw [erase_left (disjoint_left.mp hd ha)] at hx
    obtain ⟨u,v,hu,hv',heq⟩ := belong_split hx
    have hb : Belongs E s v := by
      rw [show v = e.2*g-u by rw [heq,add_sub_cancel_left]]
      exact belong_sub (.prod ha (he e ha).2.1 hg) (hu.extend (erase_subset _ _))
    obtain ⟨P,hP,hp,rfl⟩ := h.transpose hv hv' hb
    have hc := comb_belong (he.mono Subset.rfl (erase_subset e _))
      (hP.mono (erase_subset e _)) (.refl _)
    have hr : Belongs (E.erase e) s (e.2*(g-P e)) := by
      rw [mul_sub,heq,← comb_erase P ha,← add_assoc,add_right_comm,add_sub_cancel_right]
      exact hu.add hc
    have hz := hf e ha _ (hg.minus (hP e ha)) hr
    have hz' : Belongs E (s \ e.1) (g-P e) := hz
    simpa only [sub_add_cancel] using (hz'.extend (subset_union_left (s₂ := D))).add
      ((hp e ha).extend subset_union_right)
  rw [union_comm,erase_left (disjoint_right.mp hd ha)] at hx
  obtain ⟨u,v,hu,hv',heq⟩ := belong_split hx
  obtain ⟨P,hP,rfl⟩ := expand hu
  let Q : Coeff ι K V := fun a => if a = e then g else -P a
  have hQ : Good D s Q := by
    intro a hm
    by_cases hh : a = e
    · subst a; simpa [Q]
    have hn := (hP a (mem_erase.mpr ⟨hh,hm⟩)).post (-LinearMap.id)
    rw [show Q a = -P a by simp [Q,hh]]
    exact hn
  have hcomb : comb D Q = v := by
    rw [← comb_erase _ ha]
    have hpart : comb (D.erase e) Q = -comb (D.erase e) P := by
      unfold comb
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a hx => by simp [Q,(mem_erase.mp hx).1]
    rw [hpart,show Q e = g by simp [Q],heq]
    abel
  rw [← hcomb] at hv'
  simpa only [Q,ite_true] using (h Q hQ hv' e ha).extend (subset_union_left (s₂ := D))

end BGFixed.Tensor

end

/-! Linear choices of all multipliers and reassembling a sliced variable. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V}

lemma Good.smul (h : Good E s P) (c : K) : Good E s (c • P) :=
  fun _ ha => (h _ ha).post (c • LinearMap.id)

def goodSpace (E : SystemEq ι K V) (s : Finset ι) : Submodule K (Coeff ι K V) :=
  { carrier := {P | Good E s P},
    zero_mem' := good_zero, add_mem' := fun a b => Good.add a b,
    smul_mem' := fun c _ h => Good.smul h c }

def combMap (E : SystemEq ι K V) : Coeff ι K V →ₗ[K] Form ι K V where
  toFun P := comb E P
  map_add' P Q := comb_add E P Q
  map_smul' c P := by simp only [comb,Pi.smul_apply,mul_smul_comm,smul_sum,RingHom.id_apply]

lemma resolver (E : SystemEq ι K V) (s : Finset ι) :
    ∃ R : Form ι K V →ₗ[K] Coeff ι K V, (∀ f, Good E s (R f)) ∧
      ∀ f, Belongs E s f → comb E (R f) = f := by
  let T := (combMap E).comp (goodSpace E s).subtype
  obtain ⟨S,hS⟩ := Line.section_exists T
  refine ⟨(goodSpace E s).subtype.comp S,fun f => (S f).property,fun f hf => hS f ?_⟩
  obtain ⟨P,hP,rfl⟩ := expand hf
  exact ⟨⟨P,hP⟩,rfl⟩

lemma apply_slot {W : Type} [AddCommGroup W] [Module K W]
    (T : W →ₗ[K] Form ι K V) {a : (ι → V) → W}
    (ht : ∀ w, Slots K s (T w)) (ha : Slots K t a) (hd : Disjoint s t) :
    Slots K (s ∪ t) (fun x => T (a x) x) :=
  Slots.act (F := fun x => (LinearMap.proj x).comp T) ht ha hd

lemma assemble (hv : Valid s E) (hj : j ∉ s)
    (Z : V →ₗ[K] Form ι K V) (hz : ∀ v, Belongs E s (Z v)) :
    Belongs E (insert j s) (fun x => Z (x j) x) := by
  obtain ⟨R,hR,hr⟩ := resolver E s
  let P : Coeff ι K V := fun e x => R (Z (x j)) e x
  have hP : Good E (insert j s) P := by
    intro e he
    have hje : j ∉ e.1 := fun h => hj ((hv e he).2.1 h)
    rw [insert_sdiff_of_notMem _ hje,← singleton_union,union_comm]
    exact apply_slot ((LinearMap.proj e).comp (R.comp Z))
      (fun v => hR _ _ he) (Slots.index K j) (disjoint_singleton_right.mpr
        fun h => hj (mem_sdiff.mp h).1)
  have hh : (fun x => Z (x j) x) = comb E P := by
    funext x
    have he := congrFun (hr _ (hz (x j))) x
    rw [comb,Finset.sum_apply] at he
    rw [comb,Finset.sum_apply]
    exact he.symm
  rw [hh]
  exact comb_belong (hv.mono (subset_insert ..) Subset.rfl) hP (.refl _)

def slice (hf : Slots K s f) (hj : j ∈ s) : V →ₗ[K] Form ι K V where
  toFun v x := f (update x j v)
  map_add' a b := funext fun x => hf.add x j hj a b
  map_smul' c a := funext fun x => hf.smul x j hj c a

lemma all_cuts (hv : Valid t E) (hf : Slots K s f) (hj : j ∈ s)
    (h : ∀ v : V, Belongs E (s.erase j) (fun x => f (update x j v))) :
    Belongs E s f := by
  have hx := assemble (core_valid hv (s.erase j)) (notMem_erase j s) (slice hf hj)
    (fun v => belong_core (h v))
  rw [insert_erase hj] at hx
  exact (show Belongs (core E (s.erase j)) s f by
    simpa only [slice,LinearMap.coe_mk,AddHom.coe_mk,update_eq_self] using hx).extend core_sub

lemma no_cut (hv : Valid t E) (h : ∀ e ∈ E, j ∉ e.1) (hf : Belongs E s f) (v : V) :
    Belongs E (s.erase j) (fun x => f (update x j v)) := by
  induction hf with
  | zero => exact .zero
  | @prod I f u he hi hu =>
    have hn : j ∉ I := h _ he
    have hs : I ⊆ s.erase j := fun k hk => mem_erase.mpr
      ⟨by rintro rfl; exact hn hk,hi hk⟩
    change Belongs _ _ (fun x => f (update x j v) * u (update x j v))
    have hx : ∀ x, f (update x j v) = f x := fun x => (hv _ he).2.2.off hn x v
    simp only [hx]
    apply Belongs.prod (u := fun x => u (update x j v)) he hs
    have ht : s.erase j \ I = (s \ I).erase j := by ext; simp; tauto
    rw [ht]
    exact hu.cut _ _
  | add _ _ h h' => exact h.add h'

end BGFixed.Tensor

end

/-! Unary independence and the base case of marked induction. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V}

lemma detect {W : Type} [AddCommGroup W] [Module K W] (B : Submodule K W)
    {w : W} (hw : w ∉ B) :
    ∃ T : W →ₗ[K] K, T w = 1 ∧ ∀ v ∈ B, T v = 0 := by
  have h : B.mkQ w ≠ 0 := mt (Submodule.Quotient.mk_eq_zero B).mp hw
  obtain ⟨T,hT⟩ := Module.Projective.exists_dual_eq_one K h
  exact ⟨T.comp B.mkQ,hT,fun v hv => by
    change T (Submodule.Quotient.mk v) = 0
    rw [(Submodule.Quotient.mk_eq_zero B).mpr hv,map_zero]⟩

lemma Strong.lin (hs : Strong D m) (hd : Block D I) (c : Eqn ι K V → K)
    (h : ∑ a ∈ D, c a • a.2 = 0) (he : e ∈ D) : c e = 0 := by
  by_contra hc
  have hb : Belongs (D.erase e) I (∑ a ∈ D.erase e, c a • a.2) := by
    refine Belongs.sum fun a ha => ?_
    rw [← hd a (mem_of_mem_erase ha)]
    exact (belong_mem ha).scale _
  rw [← add_sum_erase D _ he] at h
  have hh := (belong_sub Belongs.zero hb).scale (c e)⁻¹
  rw [← h,add_sub_cancel_right,inv_smul_smul₀ hc] at hh
  exact (hs I).independent he (hd _ he) hh

lemma unary_slice (hv : Valid s D) (hd : Block D {j}) (hP : Good D s P) (y : ι → V) :
    (fun x => comb D P (update x j (y j))) = ∑ a ∈ D, a.2 y • P a := by
  funext x
  rw [comb,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun a ha => ?_
  have hx : a.2 (update x j (y j)) = a.2 y := by
    apply (hv a ha).2.2.same
    rw [hd _ ha]
    intro i hi
    simp [mem_singleton.mp hi]
  have hj : j ∉ s \ a.1 := by simp [hd a ha]
  rw [Pi.mul_apply,hx,(hP a ha).off hj]
  rfl

lemma unary_test (he : Valid s E) (hv : Valid s D) (hd : Block D {j})
    (hj : ∀ a ∈ E, j ∉ a.1) (hs : Strong D m) :
    Tested s E D := by
  intro P hP hc e hem
  rw [hd _ hem,sdiff_singleton_eq_erase]
  by_contra hn
  obtain ⟨T,hT,ht⟩ := detect (ideal E (s.erase j)) (w := P e) hn
  apply one_ne_zero (α := K)
  rw [← hT]
  refine hs.lin hd (fun a => T (P a)) ?_ hem
  funext y
  have hh := no_cut he hj hc (y j)
  rw [unary_slice hv hd hP y] at hh
  have hz := ht _ hh
  rw [map_sum] at hz
  rw [Finset.sum_apply]
  simpa only [map_smul,smul_eq_mul,Pi.smul_apply,Pi.zero_apply,mul_comm] using hz

lemma drop_slot (he : Valid s E) (hj : j ∈ s) (hj' : ∀ a ∈ E, j ∉ a.1)
    (h : Free (s.erase j) E) : Free s E := by
  intro e hem g hg hx
  have hi := hj' e hem
  have ht : (s \ e.1).erase j = s.erase j \ e.1 := by ext; simp; tauto
  refine all_cuts he hg (mem_sdiff.mpr ⟨hj,hi⟩) fun v => ?_
  rw [ht]
  apply h e hem
  · rw [← ht]
    exact hg.cut _ _
  have hz := no_cut (he.mono Subset.rfl (erase_subset e _))
    (fun a ha => hj' a (mem_of_mem_erase ha)) hx v
  change Belongs _ _ (fun x => e.2 (update x j v)*g (update x j v)) at hz
  simp only [(he e hem).2.2.off hi] at hz
  exact hz

lemma full_test (hv : Valid s D) (hd : Block D s) (hx : Disjoint E D)
    (hs : Strong (E ∪ D) m) : Tested s E D := by
  intro P hP hc e he
  have hz := comb_belong (hv.mono Subset.rfl (erase_subset e _))
    (hP.mono (erase_subset e _)) (.refl _)
  rw [← comb_erase P he,leading_term hP he (hd e he)] at hc
  have ha := belong_sub (hc.extend (subset_union_right (s₁ := D.erase e)))
    (hz.extend subset_union_left)
  rw [add_sub_cancel_right,← erase_left (disjoint_right.mp hx he),union_comm D E] at ha
  have hz : P e 0 = 0 := by
    by_contra hn
    have hh := ha.scale (P e 0)⁻¹
    rw [inv_smul_smul₀ hn] at hh
    exact (hs s).independent (mem_union_right _ he) (hd _ he) hh
  have hp := hP e he
  rw [hd e he,sdiff_self] at hp
  rw [slot_const hp,hz,zero_smul]
  exact .zero

lemma include_full (hv : Valid s E) (hs : Strong E m) (hf : Free s (low E s)) :
    Free s E := by
  have hsplit : low E s ∪ level E s = E := by
    refine Subset.antisymm (union_subset low_sub level_sub) fun a ha => ?_
    by_cases h : a.1 = s
    · exact mem_union_right _ (mem_level.mpr ⟨ha,h⟩)
    exact mem_union_left _ (mem_low.mpr ⟨ha,Finset.ssubset_iff_subset_ne.mpr
      ⟨(hv a ha).2.1,h⟩⟩)
  have hd : Disjoint (low E s) (level E s) := disjoint_left.mpr
    fun _ hl he => ne_of_ssubset (mem_low.mp hl).2 (mem_level.mp he).2
  have hv' := hv.mono Subset.rfl (level_sub (s := s))
  rw [← hsplit]
  exact (full_test hv' (block_level E s) hd (m := m) (by rw [hsplit]; exact hs)).glue
    (low_proper hv s).1 hv' hd hf

end BGFixed.Tensor

end

/-! Independence on a downward closed collection of supports. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L M : Finset ι → Prop} {P : Coeff ι K V}

def Within (L : Finset ι → Prop) (E : SystemEq ι K V) : Prop := ∀ e ∈ E, L e.1

def FreeFor (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (L : Finset ι → Prop) (m : ℕ) : Prop :=
  ∀ E : SystemEq ι K V, Proper s E → Within L E → Strong E m → Free s E

abbrev FreeAt (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :=
  FreeFor s K V (fun _ => True) m

def FreeUp (ι K V : Type) [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
    (d m : ℕ) : Prop := ∀ s : Finset ι, s.card ≤ d → FreeAt s K V m

def Captured (E D : SystemEq ι K V) (t : Finset ι) (P : Coeff ι K V) (r : ℕ) : Prop :=
  ∃ F, Valid t F ∧ F.card ≤ r ∧ ∀ e ∈ D, Belongs (E ∪ F) t (P e)

def Marked (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V] (m C : ℕ) : Prop :=
  ∀ (E D : SystemEq ι K V) (I : Finset ι), Proper s (E ∪ D) → Disjoint E D →
    Block D I → I.Nonempty → I ⊂ s → (∀ e ∈ E, ¬ I ⊆ e.1) → Strong (E ∪ D) m →
    ∀ P, Good D s P → ∀ r, Short E s (comb D P) r → Captured E D (s \ I) P (C*r)

def MarkedUp (ι K V : Type) [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
    (d m C : ℕ) : Prop := ∀ s : Finset ι, s.card ≤ d → Marked s K V m C

section
omit [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
lemma Within.sub (h : Within L E) (hf : F ⊆ E) : Within L F := fun _ he => h _ (hf he)

lemma within_all : Within (fun _ => True) E := fun _ _ => trivial
end

omit [Field K] [AddCommGroup V] [Module K V] in
lemma Within.union (h : Within L E) (hf : Within L F) : Within L (E ∪ F) :=
  fun e he => (mem_union.mp he).elim (h e) (hf e)

lemma FreeFor.mono (h : FreeFor s K V L m) (hk : m ≤ k) : FreeFor s K V L k :=
  fun _ hp hL hs => h _ hp hL (hs.mono Subset.rfl hk)

lemma FreeFor.all (h : FreeFor s K V L m) (hp : Proper s E) (hL : Within L E)
    (hs : Strong E m) : FreeAll s E :=
  fun _ hf => h _ (proper_sub hp hf) (hL.sub hf) (hs.sub hf)

lemma Marked.mono (h : Marked s K V m n) (hk : m ≤ k) (hr : n ≤ r) :
    Marked s K V k r := by
  intro E D I hp hd hD hi hj he hs P hP a ha
  obtain ⟨F,hF,hc,hf⟩ := h E D I hp hd hD hi hj he (hs.mono Subset.rfl hk) P hP a ha
  exact ⟨F,hF,hc.trans (Nat.mul_le_mul_right _ hr),hf⟩

lemma free_small (hs : s.card ≤ 1) : FreeAt s K V m := by
  intro E hp _ _ e he
  have := card_lt_card (proper_lt hp he)
  have := card_pos.mpr (hp.1 _ he).1
  omega

lemma avoid (h : Down L) (hE : Within L E) (hf : Covers F E) :
    Covers (F.filter (fun e => L e.1)) E := by
  intro e he
  refine (belong_core (hf e he)).extend fun a ha =>
    mem_filter.mpr ⟨core_sub ha,h (hE e he) (mem_core.mp ha).2⟩

omit [Field K] [AddCommGroup V] [Module K V] in
lemma erase_block (h : Block D I) (hI : I.Nonempty)
    (ha : a ∈ D) : ¬ a.1 ⊆ s \ I := by
  rw [h _ ha]
  obtain ⟨i,hi⟩ := hI
  exact fun hx => (mem_sdiff.mp (hx hi)).2 hi

lemma free_single_mark (hj : j ∈ s) (he : Proper s E) (hs : Strong E m)
    (h : FreeAt (s.erase j) K V m) (hL : ∀ a ∈ E, j ∈ a.1 → a.1 = {j}) : Free s E := by
  let D := level E {j}
  let B := E \ D
  have hD : D ⊆ E := level_sub
  have hB : B ⊆ E := sdiff_subset
  have hall : B ∪ D = E := sdiff_union_of_subset hD
  have hno : ∀ a ∈ B, j ∉ a.1 := by
    intro a ha h
    exact (mem_sdiff.mp ha).2 (mem_level.mpr ⟨hB ha,hL a (hB ha) h⟩)
  have hv := he.1.mono Subset.rfl hB
  have hv' : Valid (s.erase j) B := by
    intro a ha
    obtain ⟨hn,hx,hf⟩ := hv a ha
    exact ⟨hn,fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hno a ha hi,hx hi⟩,hf⟩
  have hl := h _ (low_proper hv' (s.erase j)) within_all (hs.sub (low_sub.trans hB))
  have hx := drop_slot hv hj hno (include_full hv' (hs.sub hB) hl)
  have hvD := he.1.mono Subset.rfl hD
  rw [← hall]
  exact (unary_test hv hvD (block_level E {j}) hno (hs.sub hD)).glue hv hvD sdiff_disjoint hx

end BGFixed.Tensor

end

/-! Adding maximal marked supports one at a time. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {d : ℕ}

def OpenAt (L : Finset ι → Prop) (j : ι) := ∀ I, j ∉ I → L I

def aboveTwo (s : Finset ι) (j : ι) (L : Finset ι → Prop) : Finset (Finset ι) :=
  s.powerset.filter fun I => I ⊂ s ∧ j ∈ I ∧ 2 ≤ I.card ∧ L I

def Escalate (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (n m : ℕ) : Prop :=
  ∀ (j : ι) (I : Finset ι) (L : Finset ι → Prop), j ∈ I → 2 ≤ I.card → I ⊂ s →
    Down L → OpenAt L j → FreeFor s K V L n →
    ∀ E D : SystemEq ι K V, Proper s (E ∪ D) → Within L E → (∀ a ∈ E, ¬ I ⊆ a.1) →
      Disjoint E D → Block D I → Strong (E ∪ D) m → Tested s E D

lemma mem_above : I ∈ aboveTwo s j L ↔ I ⊂ s ∧ j ∈ I ∧ 2 ≤ I.card ∧ L I := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h⟩⟩

lemma no_large (h : (aboveTwo s j L).card ≤ 0) (hp : Proper s E) (hl : Within L E)
    (ha : a ∈ E) (hj : j ∈ a.1) : a.1 = {j} := by
  apply Eq.symm
  have hi := singleton_subset_iff.mpr hj
  apply eq_of_subset_of_card_le hi
  by_contra! hh
  have he : a.1 ∈ aboveTwo s j L := mem_above.mpr
    ⟨proper_lt hp ha,hj,by rw [card_singleton] at hh; omega,hl _ ha⟩
  exact (card_pos.mpr ⟨_,he⟩).not_ge h

lemma ascend (hj : j ∈ s) (h : FreeAt (s.erase j) K V k)
    (hs : ∀ n, ∃ m, n ≤ m ∧ Escalate s K V n m) (r : ℕ) :
    ∃ m, ∀ L, Down L → OpenAt L j → (aboveTwo s j L).card ≤ r → FreeFor s K V L m := by
  induction r with
  | zero =>
    refine ⟨k,fun _ _ _ hc _ hp hl hst => free_single_mark hj hp hst h ?_⟩
    exact fun _ ha => no_large hc hp hl ha
  | succ r ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hnm,hm⟩ := hs n
    refine ⟨m,fun L hd ho hc => ?_⟩
    by_cases hle : (aboveTwo s j L).card ≤ r
    · exact (hn _ hd ho hle).mono hnm
    obtain ⟨I,hi,hmax⟩ := (aboveTwo s j L).exists_max_image card
      (card_pos.mp (by omega))
    obtain ⟨hit,hji,h2,_⟩ := mem_above.mp hi
    let L' (J : Finset ι) := L J ∧ ¬ I ⊆ J
    have hd' : Down L' :=
      fun _ _ h h' => ⟨hd h.1 h',fun hx => h.2 (hx.trans h')⟩
    have ho' : OpenAt L' j := fun J h => ⟨ho J h,fun hh => h (hh hji)⟩
    have hlt : aboveTwo s j L' ⊂ aboveTwo s j L := by
      refine ⟨?_,fun he => (mem_above.mp (he hi)).2.2.2.2 Subset.rfl⟩
      intro a ha
      obtain ⟨h1,h2,h3,h4,_⟩ := mem_above.mp ha
      exact mem_above.mpr ⟨h1,h2,h3,h4⟩
    have hf := hn L' hd' ho' (by have := card_lt_card hlt; omega)
    intro A hp hL hst
    let D := level A I
    let E := A \ D
    have hD : D ⊆ A := level_sub
    have hE : E ⊆ A := sdiff_subset
    have hsum : E ∪ D = A := sdiff_union_of_subset hD
    have hex : Within L' E := by
      intro a ha
      have hx := hL a (hE ha)
      refine ⟨hx,fun hI => ?_⟩
      have hx' := hmax _ (mem_above.mpr ⟨proper_lt hp (hE ha),hI hji,
        h2.trans (card_le_card hI),hx⟩)
      exact (mem_sdiff.mp ha).2 (mem_level.mpr ⟨hE ha,(eq_of_subset_of_card_le hI hx').symm⟩)
    have hh := hm j I L' hji h2 hit hd' ho' hf E D (by rwa [hsum]) hex
      (fun _ ha => (hex _ ha).2) sdiff_disjoint (block_level A I) (by rwa [hsum])
    rw [← hsum]
    exact hh.glue (hp.1.mono Subset.rfl hE) (hp.1.mono Subset.rfl hD)
      sdiff_disjoint (hf _ (proper_sub hp hE) hex (hst.mono hE hnm))

lemma above_bound (s : Finset ι) (j : ι) (L : Finset ι → Prop) :
    (aboveTwo s j L).card ≤ s.powerset.card := card_filter_le ..

lemma ascend_all (hj : j ∈ s) (h : FreeAt (s.erase j) K V k)
    (hs : ∀ n, ∃ m, n ≤ m ∧ Escalate s K V n m) :
    ∃ m, FreeAt s K V m := by
  obtain ⟨m,hm⟩ := ascend hj h hs s.powerset.card
  exact ⟨m,hm _ down_all (fun _ _ => trivial) (above_bound _ _ _)⟩

end BGFixed.Tensor

end

/-! Partition rank presentations avoiding a distinguished slot. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {q M b : ℕ}

lemma belong_other (hi : I ⊆ s) (hf : Slots K I f)
    (hg : Belongs E (s \ I) g) : Belongs E s (f*g) := by
  rw [mul_comm]
  exact belong_times hg sdiff_subset (by rw [Finset.sdiff_sdiff_eq_self hi]; exact hf)

lemma omit_block (h : Block D I) (hi : ¬ I ⊆ t) (hf : Belongs E t f) :
    Belongs (E \ D) t f := by
  refine (belong_core hf).extend fun a ha => mem_sdiff.mpr ⟨core_sub ha,fun hx => hi ?_⟩
  rw [← h _ hx]
  exact (mem_core.mp ha).2

lemma omit_others (h : Block D I) (hi : I.Nonempty) (hf : Belongs E (s \ I) f) :
    Belongs (E \ D) (s \ I) f := by
  obtain ⟨j,hj⟩ := hi
  exact omit_block h (fun hh => (mem_sdiff.mp (hh hj)).2 hj) hf

lemma orient (j : ι) (h : SmallPR s f r) :
    ∃ F, Proper s F ∧ F.card ≤ r ∧ (∀ a ∈ F, j ∉ a.1) ∧ Belongs F s f := by
  obtain ⟨E,hp,hc,hf⟩ := h.out
  obtain ⟨P,hP,rfl⟩ := expand hf
  let D := E.filter fun a => j ∈ a.1
  have hd : D ⊆ E := filter_subset _ _
  refine ⟨(E \ D) ∪ mates D s P,proper_union (proper_sub hp sdiff_subset)
    (mates_proper (proper_sub hp hd) (hP.mono hd)),?_,?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add_left mates_size _).trans
      ((card_sdiff_add_card_eq_card hd).trans_le hc))
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
      exact fun hj => hn (mem_filter.mpr ⟨ha,hj⟩)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact fun hj => (mem_sdiff.mp hj).2 (mem_filter.mp hz).2
  refine Belongs.sum fun a ha => ?_
  by_cases h : a ∈ D
  · exact belong_other (hp.1 _ ha).2.1 (hp.1 _ ha).2.2
      (belong_mem (mem_union_right _ (mate_mem h)))
  exact .prod (mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)) (hp.1 _ ha).2.1 (hP _ ha)

lemma Short.orient (h : Short E s f r) (j : ι) :
    ∃ F, Proper s F ∧ F.card ≤ r ∧ (∀ a ∈ F, j ∉ a.1) ∧ Belongs (E ∪ F) s f := by
  obtain ⟨g,hg,hg'⟩ := h.split
  obtain ⟨F,hp,hc,hj,hb⟩ := Tensor.orient j hg'
  refine ⟨F,hp,hc,hj,?_⟩
  simpa only [sub_add_cancel] using (hg.extend (subset_union_left (s₂ := F))).add
    (hb.extend subset_union_right)

lemma tracked_extend [Fintype K] (hR : Ready s K V M b) (hp : Proper s E)
    (hs : Strong E (need s b q)) (hq : 1 ≤ q) (hf : Proper s F) (hP : Good E s P) :
    ∃ G A, Proper s G ∧ Strong G M ∧ Covers G (E ∪ F) ∧ Retain E A G ∧
      (∀ e ∈ E \ A, Belongs G (s \ e.1) (P e)) ∧
      q*(E \ A).card ≤ F.card ∧ (G \ A).card ≤ (3*b^s.card)*F.card := by
  obtain ⟨A,G,ht,hg⟩ := tracked_end hR down_all (proper_union hp hf) subset_union_left hP
  have hx : price b G ≤ price b E + b^s.card*(F.card+(E \ A).card) := by
    rw [mul_add,← add_assoc]
    exact ht.all.trans (Nat.add_le_add_right ((price_union ..).trans
      (Nat.add_le_add_left (price_valid hR.1 hf.1) _)) _)
  exact ⟨G,_,ht.proper,hg,ht.covers,ht.retain,ht.both,
    ht.retain.waste hR.1 hp.1 ht.proper.1 hs hq hx⟩

lemma capture_from (hv : Valid s F) (h : Retain (E ∪ D) A F)
    (hD : Block D I) (hi : I.Nonempty) (hP : ∀ e ∈ D, Belongs F (s \ I) (P e)) :
    Captured E D (s \ I) P (F \ A).card := by
  refine ⟨core (F \ A) (s \ I),core_valid (hv.mono Subset.rfl sdiff_subset) _,
    card_le_card core_sub,fun e he => ?_⟩
  refine (belong_core (omit_others hD hi (hP _ he))).extend fun a ha => ?_
  obtain ⟨ha,hs⟩ := mem_core.mp ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  by_cases hx : a ∈ A
  · exact mem_union_left _ ((mem_union.mp (h.old hx)).resolve_right hn)
  exact mem_union_right _ (mem_core.mpr ⟨mem_sdiff.mpr ⟨ha,hx⟩,hs⟩)

lemma Captured.le (h : Captured E D t P r) (hr : r ≤ m) : Captured E D t P m := by
  obtain ⟨F,hv,hc,hf⟩ := h
  exact ⟨F,hv,hc.trans hr,hf⟩

end BGFixed.Tensor

end

/-! From exact independence to a quantitative bound on a block of coefficients. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {b M : ℕ}

lemma tested_discard (h : Free s G)
    (hv : Valid s D) (hd : Block D I) (hi : I.Nonempty) (hA : A ⊆ G)
    (hP : Good D s P) (hc : Belongs (G \ (D ∩ A)) s (comb D P))
    (hl : ∀ e ∈ D, e ∉ A → Belongs G (s \ I) (P e)) :
    ∀ e ∈ D, Belongs G (s \ I) (P e) := by
  let T := D ∩ A
  have hT : T ⊆ G := inter_subset_right.trans hA
  have hD : T ⊆ D := inter_subset_left
  have hr : Belongs (G \ T) s (comb (D \ T) P) := by
    refine Belongs.sum fun e he => ?_
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    refine belong_other (hv e he).2.1 (hv e he).2.2 ?_
    rw [hd _ he]
    exact omit_others (hd.sub hD) hi (hl _ he fun ha => hn (mem_inter.mpr ⟨he,ha⟩))
  have hx : Belongs (G \ T) s (comb T P) := by
    rw [← comb_sdiff P hD] at hc
    simpa only [add_sub_cancel_left] using belong_sub hc hr
  have hf : Free s ((G \ T) ∪ T) := by rwa [sdiff_union_of_subset hT]
  have ht := hf.test sdiff_disjoint (hv.mono Subset.rfl hD) (hd.sub hD)
    P (hP.mono hD) hx
  intro e he
  by_cases ha : e ∈ A
  · rw [← hd _ he]
    exact (ht _ (mem_inter.mpr ⟨he,ha⟩)).extend sdiff_subset
  exact hl _ he ha

lemma marked_of_free [Fintype K] (hr : Ready s K V M b) (h : FreeAt s K V M) :
    Marked s K V (need s b 1) (3*b^s.card) := by
  intro E D I hp _ hd hi _ he hs P hP r hx
  obtain ⟨j,hj⟩ := hi
  obtain ⟨F,hF,hc,hj',hb⟩ := hx.orient j
  let Q : Coeff ι K V := fun e => if e ∈ D then P e else 0
  have hQ : Good (E ∪ D) s Q := by
    intro e _
    unfold Q
    split
    · exact hP _ ‹_›
    exact Slots.const_zero _
  obtain ⟨G,A,hg,hsg,hcov,hrt,hboth,_,hw⟩ := tracked_extend hr hp hs le_rfl hF hQ
  have hl : ∀ e ∈ D, e ∉ A → Belongs G (s \ I) (P e) := by
    intro e hem ha
    have hh := hboth _ (mem_sdiff.mpr ⟨mem_union_right _ hem,ha⟩)
    simpa only [Q,ite_eq_left hem,hd e hem] using hh
  have ha : Covers (G \ (D ∩ A)) (E ∪ F) := by
    intro e hem
    refine omit_block (hd.sub inter_subset_left) ?_
      (hcov e ((union_subset_union subset_union_left Subset.rfl) hem))
    rcases mem_union.mp hem with hem|hem
    · exact he _ hem
    exact fun hi => hj' _ hem (hi hj)
  have hh := tested_discard (h G hg within_all hsg)
    (hp.1.mono Subset.rfl subset_union_right) hd ⟨j,hj⟩ hrt.now hP (ha.apply hb) hl
  exact (capture_from hg.1 hrt hd ⟨j,hj⟩ hh).le (hw.trans (Nat.mul_le_mul_left _ hc))

end BGFixed.Tensor

end

/-! Short rank presentations with one side in a specified ideal. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

def Inside (E : SystemEq ι K V) (s : Finset ι) (f : Form ι K V) (r : ℕ) : Prop :=
  ∃ D, Proper s D ∧ D.card ≤ r ∧ Covers E D ∧ Belongs D s f

lemma Inside.le (h : Inside E s f m) (hm : m ≤ n) : Inside E s f n := by
  obtain ⟨D,hp,hc,hd,hf⟩ := h
  exact ⟨D,hp,hc.trans hm,hd,hf⟩

lemma Inside.add (h : Inside E s f m) (h' : Inside E s g n) : Inside E s (f+g) (m+n) := by
  obtain ⟨D,hp,hc,hd,hf⟩ := h
  obtain ⟨B,hq,hb,hB,hg⟩ := h'
  exact ⟨D ∪ B,proper_union hp hq,(card_union_le ..).trans (Nat.add_le_add hc hb),
    hd.join hB,(hf.extend subset_union_left).add (hg.extend subset_union_right)⟩

lemma inside_mixed (hp : Proper s D) (hf : Doubled D E s f) : Inside E s f D.card := by
  obtain ⟨P,hP,hb,rfl⟩ := hf
  refine ⟨mates D s P,mates_proper hp hP,mates_size,?_,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact hb e he
  exact Belongs.sum fun e he => belong_other (hp.1 e he).2.1 (hp.1 e he).2.2
    (belong_mem (mate_mem he))

lemma select_half (hp : Proper s D) (hv : Valid s E)
    (h : ∀ e ∈ D, ∃ g, Belongs E e.1 g ∧ Belongs A e.1 g ∧ Belongs B e.1 (e.2-g))
    (hf : Belongs D s f) :
    ∃ g, Inside E s g D.card ∧ Belongs A s g ∧ Belongs B s (f-g) := by
  choose! Z hz ha hb using h
  obtain ⟨P,hP,rfl⟩ := expand hf
  let T := D.image fun e => (e.1,Z e)
  have ht : Proper s T := by
    constructor
    · intro a hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact ⟨(hp.1 _ he).1,(hp.1 _ he).2.1,(hz _ he).slots hv⟩
    intro a hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hp.2 e he
  have hc : Covers E T := by
    intro a hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hz _ he
  refine ⟨∑ e ∈ D, Z e * P e,⟨T,ht,card_image_le,hc,?_⟩,?_,?_⟩
  · exact .sum fun e he => .prod (mem_image.mpr ⟨e,he,rfl⟩) (hp.1 e he).2.1 (hP e he)
  · exact .sum fun e he => belong_times (ha _ he) (hp.1 e he).2.1 (hP e he)
  rw [comb,← sum_sub_distrib]
  refine .sum fun e he => ?_
  rw [← sub_mul]
  exact belong_times (hb _ he) (hp.1 e he).2.1 (hP e he)

lemma inside_inter (he : Proper s E) (hd : Proper s D)
    (hA : A ⊆ E) (hB : Proper s B) (dis : Disjoint A B) (hfre : FreeAll s (A ∪ B))
    (hc : Covers (A ∪ B) (E ∪ D)) (hx : Belongs E s f) (hy : Belongs D s f) :
    Inside E s f ((E \ A).card + D.card + B.card) := by
  have hs : E ⊆ A ∪ (E \ A) := by rw [union_comm,sdiff_union_of_subset hA]
  obtain ⟨g,h,hg,hh,heq⟩ := belong_split (hx.extend hs)
  have h₁ (e) (hem : e ∈ E \ A) : ∃ u, Belongs E e.1 u ∧ Belongs B e.1 u ∧
      Belongs A e.1 (e.2-u) := by
    have he' := sdiff_subset hem
    obtain ⟨a,b,ha,hb,hz⟩ := belong_split (hc _ (mem_union_left _ he'))
    refine ⟨b,?_,hb,by rwa [hz,add_sub_cancel_right]⟩
    rw [show b = e.2-a by rw [hz,add_sub_cancel_left]]
    exact belong_sub (belong_mem he') (ha.extend hA)
  obtain ⟨u,hu,hbu,hau⟩ := select_half (proper_sub he sdiff_subset) he.1 h₁ hh
  have h₂ (e) (hem : e ∈ D) : ∃ v, Belongs E e.1 v ∧ Belongs A e.1 v ∧
      Belongs B e.1 (e.2-v) := by
    obtain ⟨a,b,ha,hb,hz⟩ := belong_split (hc _ (mem_union_right _ hem))
    exact ⟨a,ha.extend hA,ha,by rwa [hz,add_sub_cancel_left]⟩
  obtain ⟨v,hv,hav,hbv⟩ := select_half hd he.1 h₂ hy
  have ha : Belongs A s (f-(u+v)) := by
    rw [heq,show g+h-(u+v) = g+(h-u)-v by abel]
    exact belong_sub (hg.add hau) hav
  have hb : Belongs B s (f-(u+v)) := by
    rw [show f-(u+v) = (f-v)-u by abel]
    exact belong_sub hbv hbu
  have hI := (hfre.intersect dis (he.1.mono Subset.rfl hA) hB.1 ha hb).flip
    (he.1.mono Subset.rfl hA)
  have hlast : Doubled B E s (f-(u+v)) := by
    obtain ⟨P,hP,hp,heq⟩ := hI
    exact ⟨P,hP,fun _ h => (hp _ h).extend hA,heq⟩
  simpa only [add_sub_cancel] using (hu.add hv).add (inside_mixed hB hlast)

end BGFixed.Tensor

end

/-! Uniform control of rank inside a free ideal. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {b M : ℕ}

def InCost (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (L : Finset ι → Prop) (m C : ℕ) : Prop :=
  ∀ E : SystemEq ι K V, Proper s E → Within L E → Strong E m →
    ∀ f, Belongs E s f → ∀ r, SmallPR s f r → Inside E s f (C*r)

lemma InCost.mono (h : InCost s K V L m n) (hk : m ≤ k) :
    InCost s K V L k n :=
  fun _ hp hl hs => h _ hp hl (hs.mono Subset.rfl hk)

lemma inside_of_free [Fintype K] (hr : Ready s K V M b) (hd : Down L)
    (ho : OpenAt L j) (h : FreeFor s K V L M) :
    InCost s K V L (need s b 1) (2+3*b^s.card) := by
  intro E he hL hs f hf r hpr
  obtain ⟨D,hD,hc,hno,hf'⟩ := orient j hpr
  have hd' : Within L D := fun _ hh => ho _ (hno _ hh)
  obtain ⟨F,A,hp,hS,hcov,hret,hz,hw⟩ := strong_extend hr he hs le_rfl hD
  let T := F.filter (fun e => L e.1)
  have ht : T ⊆ F := filter_subset _ _
  have hA : A ⊆ T := fun _ ha => mem_filter.mpr ⟨hret.now ha,hL _ (hret.old ha)⟩
  have hh : A ∪ (T \ A) = T := by rw [union_comm,sdiff_union_of_subset hA]
  have hfT : FreeAll s (A ∪ (T \ A)) := by
    rw [hh]
    exact h.all (proper_sub hp ht) (fun _ he => (mem_filter.mp he).2) (hS.sub ht)
  have hgen : Covers (A ∪ (T \ A)) (E ∪ D) := by
    rw [hh]
    exact avoid hd (hL.union hd') hcov
  apply (inside_inter he hD hret.old (proper_sub hp (sdiff_subset.trans ht))
    sdiff_disjoint.symm hfT hgen hf hf').le
  have hle := (card_le_card (sdiff_subset_sdiff ht (Subset.rfl (s := A)))).trans hw
  rw [one_mul] at hz
  rw [add_mul]
  have := Nat.mul_le_mul_left (3*b^s.card) hc
  omega

end BGFixed.Tensor

end
