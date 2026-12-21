import Conjectures.Cuts.Refute7e056058e0767656293a7779.P006

/-! Local consistency of the role slots and the colour constraints,
as used for the comparisons of Sections 8–12 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {q n a : ℕ} {V : Type}
variable {c : Finset V → Bool} {E : Fin q → V → V → Prop}
variable {A C S : Finset (Role q n)} {gate : Gate q n a V}
variable {x : Pos q n a → V} {r : Role q n}

@[simp] theorem mem_old_inl (A : Finset (Role q n)) (t : Tag q n a) :
    Sum.inl t ∈ old a A ↔ t.1 ∈ A := by
  simp [old]

@[simp] theorem mem_future_inl (A : Finset (Role q n)) (t : Tag q n a) :
    Sum.inl t ∈ future a A ↔ t.1 ∉ A := by
  simp [future]

@[simp] theorem mem_future_inr (a : ℕ) (A : Finset (Role q n)) (i : Fin 4) :
    Sum.inr i ∈ future a A := by
  simp [future, old]

@[simp] theorem fstY_mem (a : ℕ) (A : Finset (Role q n)) : fstY q n a ∈ future a A := by
  exact mem_future_inr a A 0

theorem card_old (a : ℕ) (A : Finset (Role q n)) : (old a A).card = A.card * a := by
  unfold old
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_product]
  simp

theorem card_future (a : ℕ) (A : Finset (Role q n)) :
    (future a A).card + A.card * a = q*n*a+4 := by
  rw [← card_old, future, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
  simp [Pos, Tag, Role]

theorem four_le_future (a : ℕ) (A : Finset (Role q n)) :
    4 ≤ (future a A).card := by
  have h := Finset.card_le_univ A
  simp [Role] at h
  have hh := Nat.mul_le_mul_right a h
  have he := card_future a A
  omega

theorem hard_cross_splice (hC : C ⊆ A)
    (h : ∀ u ∈ future a A, ∃ (y : Pos q n a → V) (v : Pos q n a), v ∈ future a A ∧
      hard c E A C gate y ∧ (∀ i ∈ old a A, y i = x i) ∧ y v = x u) :
    hard c E A C gate x := by
  intro u hu
  obtain ⟨y,v,hv,hy,hmatch,huv⟩ := h u hu
  have he := hy v hv
  rw [huv] at he
  have ht (r : Role q n) (hr : r ∈ A) (i : Fin a) :
      y (Sum.inl (r,i)) = x (Sum.inl (r,i)) :=
    hmatch _ ((mem_old_inl A (r,i)).mpr hr)
  rcases he with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r hr i
    simpa only [Function.comp_apply, ht r hr] using h₁ r hr i
  · intro r hr i
    simpa only [Function.comp_apply, ht r hr] using h₂ r hr i
  · intro r hr s hs hrs he i j
    simpa only [Function.comp_apply, ht r hr, ht s hs] using h₃ r hr s hs hrs he i j
  · intro r hr s hs w hw hrs hrw hsw he he' i j k
    simpa only [Function.comp_apply, ht r hr, ht s hs, ht w hw] using
      h₄ r hr s hs w hw hrs hrw hsw he he' i j k
  · intro r hr i j hij
    simpa only [Function.comp_apply, ht r (hC hr)] using h₅ r hr i j hij
  · intro r hr i j k hij hik hjk
    simpa only [Function.comp_apply, ht r (hC hr)] using h₆ r hr i j k hij hik hjk

theorem hard_splice (hC : C ⊆ A)
    (h : ∀ u ∈ future a A, ∃ y, hard c E A C gate y ∧
      ∀ i ∈ insert u (old a A), y i = x i) :
    hard c E A C gate x := by
  apply hard_cross_splice hC
  intro u hu
  obtain ⟨y,hy,hmatch⟩ := h u hu
  exact ⟨y,u,hu,hy,fun i hi => hmatch i (Finset.mem_insert_of_mem hi),
    hmatch u (Finset.mem_insert_self _ _)⟩

theorem hard_fresh (hc : Avoid c false n) (hE : ∀ j, PairOK (E j))
    (hx : hard c E A C gate x) (t₀ : Fin a) (j : Fin q) :
    ∃ s, (j,s) ∉ A := by
  by_contra! hall
  let z (s : Fin n) := x (Sum.inl ((j,s),t₀))
  have h := hx _ (fstY_mem a A)
  have sep {s t : Fin n} (hst : s ≠ t) : ((j,s) : Role q n) ≠ (j,t) :=
    fun he => hst (congrArg Prod.snd he)
  have hpair (s t : Fin n) (hst : s ≠ t) : E j (z s) (z t) :=
    (h.2.2.1 _ (hall s) _ (hall t) (sep hst) rfl t₀ t₀).1
  have hdist (s t : Fin n) (hst : s ≠ t) : z s ≠ z t := by
    intro he
    have hp := hpair s t hst
    rw [he] at hp
    exact (hE j).1 _ hp
  apply hc z
  refine ⟨fun s t he => by_contra fun hst => hdist s t hst he,hdist,?_⟩
  intro i j' k hij hik hjk
  exact h.2.2.2.1 _ (hall i) _ (hall j') _ (hall k)
    (sep hij) (sep hik) (sep hjk) rfl rfl t₀ t₀ t₀

private theorem triple_scope {I : Type} [DecidableEq I] (F : Finset I)
    {i j : I} (k : I) (hi : i ∉ F) (hj : j ∉ F) :
    (({i,j,k} : Finset I) ∩ F).card ≤ 1 := by
  have h : (({i,j,k} : Finset I) ∩ F) ⊆ {k} := by
    intro w hw
    obtain ⟨h,h'⟩ := Finset.mem_inter.mp hw
    rcases Finset.mem_insert.mp h with rfl | h
    · exact (hi h').elim
    rcases Finset.mem_insert.mp h with rfl | h
    · exact (hj h').elim
    exact h
  exact (Finset.card_le_card h).trans_eq (Finset.card_singleton _)

private theorem carry_three {I : Type} [DecidableEq I]
    {H : (I → V) → Prop} {F : Finset I} {m : I → I} {x : I → V}
    (hh : ∀ T : Finset I, T.card ≤ 3 → (T ∩ F).card ≤ 1 →
      Set.InjOn m T → (T.image m ∩ F).card ≤ 1 →
        ∃ y, H y ∧ ∀ i ∈ T, y (m i) = x i)
    {i j k : I} (hi : i ∉ F) (hj : j ∉ F) (hi' : m i ∉ F) (hj' : m j ∉ F)
    (hij : m i = m j → i = j) (hik : m i = m k → i = k) (hjk : m j = m k → j = k) :
    ∃ y, H y ∧ y (m i) = x i ∧ y (m j) = x j ∧ y (m k) = x k := by
  have hcard : ({i,j,k} : Finset I).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_singleton _).le)))
  have hinj : Set.InjOn m (↑({i,j,k} : Finset I)) := by
    intro u hu v hv he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · exact hij he
    · exact hik he
    · exact (hij he.symm).symm
    · rfl
    · exact hjk he
    · exact (hik he.symm).symm
    · exact (hjk he.symm).symm
    · rfl
  have ht : (({i,j,k} : Finset I).image m ∩ F).card ≤ 1 := by
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    exact triple_scope _ _ hi' hj'
  obtain ⟨y,hy,h⟩ := hh _ hcard (triple_scope F k hi hj) hinj ht
  exact ⟨y,hy,h i (by simp),h j (by simp),h k (by simp)⟩

theorem hard_copy (hC : C ⊆ A) (rep : Role q n → Fin a) (sel : Option (Pos q n a))
    (hsel : ∀ y ∈ sel, y ∈ future a A)
    (hloc : let m := relabel A S rep sel
            ∀ T : Finset (Pos q n a), T.card ≤ 3 → (T ∩ future a A).card ≤ 1 →
              Set.InjOn m T → (T.image m ∩ future a A).card ≤ 1 →
                ∃ y, hard c E A C gate y ∧ ∀ i ∈ T, y (m i) = x i) :
    hard c E A (C \ S) (gate ∘ copy S rep) x := by
  let m := relabel A S rep sel
  let tag (r : Role q n) (i : Fin a) : Pos q n a := Sum.inl (r,i)
  let idx (r : Role q n) (i : Fin a) := if r ∈ S then rep r else i
  have htag (r : Role q n) (hr : r ∈ A) (i : Fin a) : tag r i ∉ future a A := by
    simp [tag,hr]
  have hc (r : Role q n) (i : Fin a) : copy S rep (r,i) = (r,idx r i) := by
    simp only [copy,idx]
    split <;> rfl
  have hm (r : Role q n) (hr : r ∈ A) (i : Fin a) :
      m (tag r i) = Sum.inl (r,idx r i) := by
    simp [m,relabel,htag r hr i,tag,hc]
  have hn (r : Role q n) (hr : r ∈ A) (i : Fin a) :
      m (tag r i) ∉ future a A := by rw [hm r hr]; exact htag r hr _
  have hdiff (r s : Role q n) (hr : r ∈ A) (hs : s ∈ A) (hrs : r ≠ s) (i j : Fin a) :
      m (tag r i) = m (tag s j) → tag r i = tag s j := by
    rw [hm r hr,hm s hs]
    intro e
    exact (hrs (congrArg Prod.fst (Sum.inl.inj e))).elim
  have hid (r : Role q n) (hr : r ∈ A) (hs : r ∉ S) (i : Fin a) :
      m (tag r i) = tag r i := by rw [hm r hr]; simp [idx,hs,tag]
  intro u hu
  have hv : m u ∈ future a A := by
    simp only [m,relabel,hu,ite_true]
    cases sel with
    | none => exact hu
    | some z => exact hsel z (by simp)
  have hf (r : Role q n) (hr : r ∈ A) (i : Fin a) :
      m (tag r i) = m u → tag r i = u :=
    fun eq => (hn r hr i (eq.symm ▸ hv)).elim
  have pair (r s : Role q n) (hr : r ∈ A) (hs : s ∈ A) (i j : Fin a)
      (he : m (tag r i) = m (tag s j) → tag r i = tag s j) :
      ∃ y, hard c E A C gate y ∧ y (m (tag r i)) = x (tag r i) ∧
        y (m (tag s j)) = x (tag s j) ∧ y (m u) = x u :=
    carry_three (m := m) hloc (htag r hr i) (htag s hs j) (hn r hr i) (hn s hs j)
      he (hf r hr i) (hf s hs j)
  have both (r : Role q n) (hr : r ∈ A) (i : Fin a) :
      E r.1 (x (tag r i)) (x u) ∧ gate (copy S rep (r,i)) (x (tag r i)) (x u) := by
    obtain ⟨y,hy,e,_,ev⟩ := pair r r hr hr i i (fun _ => rfl)
    rw [hm r hr] at e
    rw [← e,← ev,hc]
    exact ⟨(hy _ hv).1 r hr _,(hy _ hv).2.1 r hr _⟩
  refine ⟨fun r hr i => (both r hr i).1, fun r hr i => (both r hr i).2,?_,?_,?_,?_⟩
  · intro r hr s hs hrs hclass i j
    obtain ⟨y,hy,ei,ej,ev⟩ := pair r s hr hs i j (hdiff r s hr hs hrs i j)
    rw [hm r hr] at ei
    rw [hm s hs] at ej
    simpa only [Function.comp_apply,ei,ej,ev] using
      (hy _ hv).2.2.1 r hr s hs hrs hclass (idx r i) (idx s j)
  · intro r hr s hs t ht hrs hrt hst hj hk i j k
    obtain ⟨y,hy,ei,ej,ek⟩ := carry_three (m := m) hloc
      (htag r hr i) (htag s hs j) (hn r hr i) (hn s hs j)
      (hdiff r s hr hs hrs i j) (hdiff r t hr ht hrt i k) (hdiff s t hs ht hst j k)
    rw [hm r hr] at ei
    rw [hm s hs] at ej
    rw [hm t ht] at ek
    simpa only [Function.comp_apply,ei,ej,ek] using
      (hy _ hv).2.2.2.1 r hr s hs t ht hrs hrt hst hj hk (idx r i) (idx s j) (idx t k)
  · intro r h i j hij
    obtain ⟨hc',hs⟩ := Finset.mem_sdiff.mp h
    have hr := hC hc'
    obtain ⟨y,hy,ei,ej,ev⟩ := pair r r hr hr i j (by rw [hid r hr hs,hid r hr hs]; exact id)
    rw [hid r hr hs] at ei ej
    simpa only [Function.comp_apply,tag,ev,← ei,← ej] using
      (hy _ hv).2.2.2.2.1 r hc' i j hij
  · intro r h i j k hij hik hjk
    obtain ⟨hc',hs⟩ := Finset.mem_sdiff.mp h
    have hr := hC hc'
    obtain ⟨y,hy,ei,ej,ek⟩ := carry_three (m := m) hloc (k := tag r k)
      (htag r hr i) (htag r hr j) (hn r hr i) (hn r hr j)
      (by rw [hid r hr hs,hid r hr hs]; exact id) (by rw [hid r hr hs,hid r hr hs]; exact id)
      (by rw [hid r hr hs,hid r hr hs]; exact id)
    rw [hid r hr hs] at ei ej ek
    simpa only [Function.comp_apply,tag,← ei,← ej,← ek] using
      (hy _ hv).2.2.2.2.2 r hc' i j k hij hik hjk

theorem hard_cert (hx : hard c E A C gate x)
    (hcl : Clique c true (E r.1) (fun i => x (Sum.inl (r,i))))
    (hcol : ∀ y ∈ future a A, ∀ i j : Fin a, i ≠ j →
      c {x (Sum.inl (r,i)),x (Sum.inl (r,j)),x y} = true) :
    hard c E A (insert r C) gate x := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx y hy
  refine ⟨h₁,h₂,h₃,h₄,?_,?_⟩
  · intro u hu i j hij
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨hcl.2.1 i j hij,hcol y hy i j hij⟩
    exact h₅ _ hu i j hij
  · intro u hu i j k hij hik hjk
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hcl.2.2 i j k hij hik hjk
    exact h₆ _ hu i j k hij hik hjk

private theorem triple_rot (x y z : V) :
    ({x,y,z} : Finset V) = {y,z,x} := by
  ext w
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem hard_promote (ha : 0 < a) (hr : r ∉ A) (hE : ∀ j, PairOK (E j))
    {G : V → V → Prop}
    (h : ∀ i : Fin a, ∀ y ∈ future a (insert r A),
      let z := x ∘ Sum.inl
      let t := x (Sum.inl (r,i))
      let u := x y
      hardOne c E A ∅ gate z t ∧ hardOne c E A ∅ gate z u ∧
      E r.1 t u ∧ G t u ∧
      ∀ s ∈ A, s.1 = r.1 → ∀ j, c {z (s,j),t,u} = false) :
    hard c E (insert r A) ∅ (putGate gate r G) x := by
  intro y hy
  let z : Tag q n a → V := x ∘ Sum.inl
  let i₀ : Fin a := ⟨0,ha⟩
  have ho : hardOne c E A ∅ gate z (x y) := (h i₀ y hy).2.1
  have hn (i : Fin a) : hardOne c E A ∅ gate z (z (r,i)) := (h i y hy).1
  have hf (s : Role q n) (hs : s ∈ A) : s ≠ r := fun he => hr (he ▸ hs)
  change hardOne c E (insert r A) ∅ (putGate gate r G) z (x y)
  refine ⟨?_,?_,?_,?_,by simp,by simp⟩
  · intro s hs i
    rcases Finset.mem_insert.mp hs with hs | hs
    · subst s
      exact (h i y hy).2.2.1
    exact ho.1 _ hs i
  · intro s hs i
    rcases Finset.mem_insert.mp hs with hs | hs
    · subst s
      simpa only [putGate, z, Function.comp_apply, ite_true] using (h i y hy).2.2.2.1
    · simpa [putGate, hf _ hs] using ho.2.1 s hs i
  · intro s hs t ht hst hj i j
    rcases Finset.mem_insert.mp hs with hs | hs
    · subst s
      have hta := (Finset.mem_insert.mp ht).resolve_left hst.symm
      refine ⟨?_,?_⟩
      · rw [hj]
        exact (hE _).2 _ _ ((hn i).1 t hta j)
      · rw [Finset.insert_comm]
        exact (h i y hy).2.2.2.2 t hta hj.symm j
    rcases Finset.mem_insert.mp ht with ht | ht
    · subst t
      exact ⟨(hn j).1 s hs i,(h j y hy).2.2.2.2 s hs hj i⟩
    exact ho.2.2.1 s hs t ht hst hj i j
  · intro s hs t ht w hw hst hsw htw hj hk i j k
    rcases Finset.mem_insert.mp hs with hs | hs
    · subst s
      have hta := (Finset.mem_insert.mp ht).resolve_left hst.symm
      have hwa := (Finset.mem_insert.mp hw).resolve_left hsw.symm
      rw [triple_rot]
      exact ((hn i).2.2.1 t hta w hwa htw (hj.symm.trans hk) j k).2
    rcases Finset.mem_insert.mp ht with ht | ht
    · subst t
      have hwa := (Finset.mem_insert.mp hw).resolve_left htw.symm
      rw [Finset.pair_comm (z (r,j)) (z (w,k))]
      exact ((hn j).2.2.1 s hs w hwa hsw hk i k).2
    rcases Finset.mem_insert.mp hw with hw | hw
    · subst w
      exact ((hn k).2.2.1 s hs t ht hst hj i j).2
    exact ho.2.2.2.1 s hs t ht w hw hst hsw htw hj hk i j k

end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

/- Low order finite differences for the estimates on replicated scores,
   Sections 8 and 9 of the manuscript submitted by R. Alweiss. -/
namespace Scores

variable {R : Type} [DecidableEq R]

private def diff (f : Finset R → ℝ) (S : Finset R) : ℝ :=
  ∑ T ∈ S.powerset, (-1:ℝ)^(S.card-T.card)*f T

private theorem diff_add (f : Finset R → ℝ) (S : Finset R) (i : R) (hi : i ∉ S) :
    diff f (insert i S) = diff (fun T => f (insert i T)) S - diff f S := by
  unfold diff
  rw [sum_powerset_insert hi,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro T hT
  have hts := mem_powerset.mp hT
  rw [card_insert_of_notMem hi, card_insert_of_notMem (show i ∉ T from fun h => hi (hts h)),
    Nat.add_sub_add_right]
  rw [show S.card + 1 - T.card = S.card - T.card + 1 by have := card_le_card hts;omega]
  rw [pow_succ]
  ring

private theorem recover (f : Finset R → ℝ) (S : Finset R) :
    ∑ T ∈ S.powerset, diff f T = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    refine (sum_congr rfl ?_).trans (ih (fun A => f (insert i A)))
    intro T hT
    rw [diff_add _ _ _ (show i ∉ T from fun h => hi (mem_powerset.mp hT h))]
    ring

private theorem vanish (f : Finset R → ℝ) (S A : Finset R)
    (hf : ∀ U, f U = f (U ∩ S)) (ha : S.card < A.card) : diff f A = 0 := by
  obtain ⟨i,hi,hns⟩ := exists_mem_notMem_of_card_lt_card ha
  conv_lhs => rw [← insert_erase hi]
  rw [diff_add _ _ _ (notMem_erase i A)]
  have h : (fun U => f (insert i U)) = f := by
    funext U
    rw [hf (insert i U),hf U]
    congr 1
    ext j
    simp only [mem_inter,mem_insert]
    grind
  rw [h,sub_self]

private theorem vanish_sum {S : Type} (T : Finset S) (dom : S → Finset R)
    (term : S → Finset R → ℝ) (hsize : ∀ s ∈ T, (dom s).card ≤ 3)
    (hloc : ∀ s ∈ T, ∀ A : Finset R, term s A = term s (A ∩ dom s))
    (e : ℝ) (A : Finset R) (ha : 3 < A.card) :
    diff (fun U => (∑ s ∈ T,term s U)-e) A = 0 := by
  have he : diff (fun _ => e) A = 0 :=
    vanish _ ∅ A (fun _ => rfl) (by rw [card_empty];omega)
  have hsum : ∑ s ∈ T, diff (term s) A = 0 :=
    sum_eq_zero fun s hs => vanish _ _ A (hloc s hs) ((hsize s hs).trans_lt ha)
  unfold diff at he hsum ⊢
  simp only [mul_sub, Finset.mul_sum, sum_sub_distrib, he,sub_zero]
  rw [sum_comm]
  exact hsum

theorem small_card (S : Finset R) :
    (S.powerset.filter (fun U => U.card ≤ 3)).card ≤ (1+S.card)^3 := by
  have h : S.powerset.filter (fun U => U.card ≤ 3) ⊆
      (range 4).biUnion (fun i => S.powersetCard i) := by
    intro U hu
    obtain ⟨hm,hc⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨U.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hm,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card h
    _ ≤ ∑ i ∈ range 4, (S.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range 4, S.card^i := by
      refine sum_le_sum (fun i _ => ?_)
      rw [card_powersetCard]
      exact Nat.choose_le_pow _ _
    _ ≤ _ := by
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one]
      nlinarith

end Scores

open Scores in
theorem score_extrapolate {R S : Type} [Fintype R] [DecidableEq R]
    (T : Finset S) (dom : S → Finset R) (term : S → Finset R → ℝ)
    (hsize : ∀ s ∈ T, (dom s).card ≤ 3)
    (hloc : ∀ s ∈ T, ∀ A : Finset R, term s A = term s (A ∩ dom s))
    (e H : ℝ) (hH : 0 ≤ H)
    (hsmall : ∀ A : Finset R, A.card ≤ 3 → |(∑ s ∈ T, term s A) - e| ≤ H) :
    |(∑ s ∈ T, term s univ) - e| ≤ 8 * (1 + (Fintype.card R : ℝ))^3 * H := by
  let F := fun A : Finset R => (∑ s ∈ T, term s A) - e
  let D := (univ : Finset R).powerset.filter fun U => U.card ≤ 3
  have hr : (∑ A ∈ D, diff F A) = F univ := by
    refine (sum_subset (filter_subset _ _) ?_).trans (recover F univ)
    intro A hA hn
    exact vanish_sum T dom term hsize hloc e A
      (lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hA,he⟩)))
  change |F univ| ≤ _
  rw [← hr]
  have hcount : (D.card : ℝ) ≤ (1+(Fintype.card R:ℝ))^3 := by
    exact_mod_cast (show D.card ≤ (1+Fintype.card R)^3 by
      simpa only [D,card_univ] using small_card (univ : Finset R))
  calc
    _ ≤ ∑ A ∈ D, |diff F A| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ D, 8*H := by
      apply sum_le_sum
      intro A hA
      have ha : A.card ≤ 3 := (mem_filter.mp hA).2
      unfold diff
      calc
        _ ≤ _ := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _U ∈ A.powerset, H := by
          refine sum_le_sum fun U hU => ?_
          simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,F] using
            hsmall U ((card_le_card (mem_powerset.mp hU)).trans ha)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hH
          exact_mod_cast (show A.powerset.card ≤ 8 by
            rw [card_powerset]
            exact Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      calc
        _ ≤ (1+(Fintype.card R:ℝ))^3*(8*H) := mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = _ := by ring

end R3

end

/-!
Transfer of a response across the common pair of two sites.
The argument follows Section 11 of Hexagon 2612.02598v2, submitted
by Ryan Alweiss. We control the two row errors with a single screen.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

def response {V : Type} [Fintype V] (μ : Prob V) (K : V → V → ℝ)
    (H : V → V → V → ℝ) (x x' : V) : ℝ :=
  μ.avg (fun y => K x y * K x' y * H y x x')

namespace Marker
variable {V : Type} [Fintype V]

private def edge (ν μ : Prob V) (K : V → V → ℝ) (x y : V) :=
  ν.w x * μ.w y * K x y

private theorem row (ν μ : Prob V) (K : V → V → ℝ)
    (h : ∀ x, 0 < ν.w x → μ.avg (K x) = 1) (x : V) :
    ∑ y, edge ν μ K x y = ν.w x := by
  simp only [edge, mul_assoc, ← mul_sum]
  rcases (ν.nn x).eq_or_lt with e | e
  · rw [← e, zero_mul]
  change ν.w x * μ.avg (K x) = _
  rw [h x e, mul_one]

private theorem col (ν μ : Prob V) (K : V → V → ℝ)
    (h : ∀ y, 0 < μ.w y → ν.avg (fun x => K x y) = 1) (y : V) :
    ∑ x, edge ν μ K x y = μ.w y := by
  have he (x : V) : edge ν μ K x y = μ.w y * (ν.w x * K x y) := by
    unfold edge
    ring
  simp only [he, ← mul_sum]
  rcases (μ.nn y).eq_or_lt with e | e
  · rw [← e, zero_mul]
  change μ.w y * ν.avg (fun x => K x y) = _
  rw [h y e, mul_one]

private theorem dist_bound (f g : V → ℝ) :
    |(∑ y, f y) - ∑ y, g y| ≤ ∑ y, |f y - g y| := by
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

private theorem excess (pv pw : V → V → ℝ) (μv μw : Prob V)
    (hv : ∀ y, ∑ x, pv x y = μv.w y) (hw : ∀ y, ∑ x, pw x y = μw.w y) :
    (∑ x, ∑ y, if 2 * μw.w y < μv.w y then pw x y else 0) ≤
      ∑ x, ∑ y, |pv x y - pw x y| := by
  rw [sum_comm, sum_comm (s := (univ : Finset V)) (f := fun x y => |pv x y - pw x y|)]
  refine sum_le_sum fun y _ => ?_
  have hd := dist_bound (fun x => pv x y) (fun x => pw x y)
  rw [hv,hw] at hd
  refine le_trans ?_ hd
  by_cases h : 2 * μw.w y < μv.w y
  · simp only [h,ite_true,hw]
    exact le_trans (by linarith : μw.w y ≤ μv.w y - μw.w y) (le_abs_self _)
  simp only [h,ite_false,sum_const_zero]
  exact abs_nonneg _

private theorem good_set (νv νw : Prob V) (D G : V → ℝ) (R : V → Prop)
    {δ τ : ℝ} (hτ : 0 < τ) (hu : τ ≤ 1) (hδ : 0 < δ)
    (hd : ∀ x, |νv.w x - νw.w x| ≤ D x) (hg : ∀ x, 0 ≤ G x)
    (hD : ∑ x, D x ≤ δ*τ/100) (hG : ∑ x, G x ≤ δ*τ/100)
    (hR : νw.mass (fun x => ¬ R x) ≤ δ) :
    ∃ S : V → Prop, νv.mass (fun x => ¬ S x) ≤ 3*δ ∧
      ∀ x, S x → R x ∧ 0 < νv.w x ∧ νv.w x ≤ 2*νw.w x ∧
        2*D x + G x ≤ 2*τ*νw.w x := by
  let S := fun x => R x ∧ 0 < νv.w x ∧ 4*(D x + G x) ≤ τ * νv.w x
  refine ⟨S, ?_, ?_⟩
  · let cut (T : V → Prop) (x : V) := if ¬ T x then (1:ℝ) else 0
    have point (x : V) :
        τ*(νv.w x * cut S x) ≤
        τ*(νw.w x * cut R x) + 4*(D x + G x) := by
      unfold cut
      have hd0 := (abs_nonneg _).trans (hd x)
      have hv := νv.nn x
      have hw := νw.nn x
      have hg0 := hg x
      by_cases hr : R x
      · by_cases hs : S x
        · simp only [not_true_eq_false,hs,hr,ite_false,mul_zero]; linarith
        · simp only [hs,hr,not_false_eq_true,not_true_eq_false,ite_true,ite_false,mul_one,mul_zero]
          by_cases e : 0 < νv.w x
          · have h := mt (fun h' => (show S x from ⟨hr,e,h'⟩)) hs
            linarith
          rw [le_antisymm (not_lt.mp e) hv,mul_zero]; linarith
      · have hs : ¬ S x := fun h => hr h.1
        simp only [hr,hs,not_false_eq_true,ite_true,mul_one]
        have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd x)) hτ.le
        have h2 := mul_le_of_le_one_left hd0 hu
        linarith
    have htotal := sum_le_sum (s := univ) (fun x _ => point x)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib] at htotal
    have unfoldMass (P : Prob V) (T : V → Prop) :
        P.mass (fun x => ¬ T x) = ∑ x, P.w x * cut T x := by
      unfold Prob.mass Prob.avg cut
      exact sum_congr rfl (fun x _ => by by_cases h : T x <;> simp [h])
    rw [unfoldMass] at hR ⊢
    apply (mul_le_mul_iff_right₀ hτ).mp
    refine htotal.trans ?_
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hR hτ.le)
      (mul_le_mul_of_nonneg_left (add_le_add hD hG) (by norm_num : (0:ℝ) ≤ 4)))
    linarith only [mul_pos hδ hτ]
  · rintro x ⟨hr,hx,h⟩
    have hd0 := (abs_nonneg _).trans (hd x)
    have hd1 := (le_abs_self _).trans (hd x)
    have hx' := mul_le_of_le_one_left hx.le hu
    have hc : νv.w x ≤ 2 * νw.w x := by linarith [hg x]
    exact ⟨hr,hx,hc,by linarith [hg x,mul_le_mul_of_nonneg_left hc hτ.le]⟩

/-- Weight left after removing the common part of a receiver row. -/
private def loss (a b x y : ℝ) : ℝ :=
  if 2*b < a then y else max 0 (y - a*x/b)

private theorem loss_bd {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ loss a b x y ∧ loss a b x y ≤ y := by
  unfold loss
  split
  · exact ⟨hy, le_rfl⟩
  exact ⟨le_max_left _ _, max_le hy (sub_le_self _ (div_nonneg (mul_nonneg ha hx) hb))⟩

private theorem loss_one {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    b * (y-loss a b x y) ≤ a*x ∧ y-loss a b x y ≤ 2*x := by
  unfold loss
  split
  · rw [sub_self,mul_zero]
    exact ⟨by positivity,by positivity⟩
  · rename_i h
    have hu : y - max 0 (y - a*x/b) ≤ a*x/b := by
      linarith only [le_max_right (0:ℝ) (y-a*x/b)]
    rcases hb.eq_or_lt with e|hb'
    · rw [← e, div_zero] at hu
      rw [← e, zero_mul, div_zero]
      exact ⟨by positivity, hu.trans (by positivity)⟩
    have h1 := (le_div_iff₀ hb').mp hu
    rw [mul_comm] at h1
    exact ⟨h1,hu.trans ((div_le_iff₀ hb').mpr
      (by linarith only [mul_le_mul_of_nonneg_right (not_lt.mp h) hx]))⟩

private theorem loss_one_bound {u v a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    v * (b * loss a b x y) ≤
      |u*a*x - v*b*y| + |u-v| * (a*x) + (if 2*b < a then v*b*y else 0) := by
  have hp := mul_nonneg (abs_nonneg (u-v)) (mul_nonneg ha hx)
  have hq := abs_nonneg (u*a*x - v*b*y)
  unfold loss
  by_cases ht : 2*b < a
  · simp only [ht,ite_true]
    linarith
  simp only [ht,ite_false,add_zero]
  rcases hb.eq_or_lt with h|hb'
  · rw [← h,zero_mul,mul_zero]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg ha hx))
  rcases le_total 0 (y-a*x/b) with h|h
  · rw [max_eq_right h, mul_sub, mul_div_cancel₀ _ hb'.ne']
    linarith only [neg_le_abs (u*a*x-v*b*y),
      mul_le_mul_of_nonneg_right (le_abs_self (u-v)) (mul_nonneg ha hx)]
  rw [max_eq_left h, mul_zero, mul_zero]
  exact add_nonneg hq hp

private theorem loss_two {a b x x' y y' z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (hz : 0 ≤ z) (hz' : z ≤ 1) :
    b*(y*y'*z) ≤ 2*(a*(x*x'*z)) +
      b*(loss a b x y*y' + y*loss a b x' y') := by
  obtain ⟨hl,hl'⟩ := loss_bd ha hb hx hy
  obtain ⟨hk,hk'⟩ := loss_bd ha hb hx' hy'
  have h1 := (loss_one (y:=y) ha hb hx).1
  have h2 := (loss_one (y:=y') ha hb hx').2
  have ht := mul_le_mul h1 h2 (sub_nonneg.mpr hk') (mul_nonneg ha hx)
  have he := mul_le_of_le_one_right
    (mul_nonneg hb (add_nonneg (mul_nonneg hl hy') (mul_nonneg hy hk))) hz'
  have hp := mul_nonneg (mul_nonneg (mul_nonneg hb hl) hk) hz
  linarith only [mul_le_mul_of_nonneg_right ht hz,he,hp]


private theorem control (νv νw μv μw : Prob V) (Kv Kw : V → V → ℝ)
    (hv : ∀ x y, 0 ≤ Kv x y) (x : V) (hrow : μv.avg (Kv x) = 1) :
    νw.w x * μw.avg (fun y => loss (μv.w y) (μw.w y) (Kv x y) (Kw x y)) ≤
      (∑ y, |edge νv μv Kv x y - edge νw μw Kw x y|) + |νv.w x - νw.w x| +
        ∑ y, if 2 * μw.w y < μv.w y then edge νw μw Kw x y else 0 := by
  have h := sum_le_sum (s:=univ) (fun y _ =>
    loss_one_bound (u:=νv.w x) (v:=νw.w x) (y:=Kw x y)
      (μv.nn y) (μw.nn y) (hv x y))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum] at h
  unfold Prob.avg at hrow
  rw [hrow, mul_one] at h
  exact h

private theorem compare (μv μw : Prob V) (Kv Kw : V → V → ℝ)
    (hv : ∀ x y, 0 ≤ Kv x y) (hw : ∀ x y, 0 ≤ Kw x y)
    (Λ : ℝ) (H : V → V → V → ℝ) (hH : ∀ y x x', 0 ≤ H y x x' ∧ H y x x' ≤ 1)
    (x x' : V) (L : V → V → ℝ)
    (hL : ∀ x y, Real.exp Λ * L x y = loss (μv.w y) (μw.w y) (Kv x y) (Kw x y)) :
    response μw Kw H x x' ≤ 2*response μv Kv H x x' +
      Real.exp Λ * μw.avg (fun y => L x y * Kw x' y + Kw x y * L x' y) := by
  unfold response Prob.avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have ht := loss_two (μv.nn y) (μw.nn y) (hv x y) (hv x' y) (hw x y) (hw x' y)
    (hH y x x').1 (hH y x x').2
  rw [← hL,← hL] at ht
  exact ht.trans_eq (by ring)

end Marker

theorem marker_rows {V : Type} [Fintype V] (νv νw μv μw : Prob V)
    (Kv Kw : V → V → ℝ) (hv : ∀ x y, 0 ≤ Kv x y) (hw : ∀ x y, 0 ≤ Kw x y)
    (hrv : ∀ x, 0 < νv.w x → μv.avg (Kv x) = 1)
    (hrw : ∀ x, 0 < νw.w x → μw.avg (Kw x) = 1)
    (hcv : ∀ y, 0 < μv.w y → νv.avg (fun x => Kv x y) = 1)
    (hcw : ∀ y, 0 < μw.w y → νw.avg (fun x => Kw x y) = 1)
    {Λ δ τ : ℝ} (hc : ∀ x y, Kw x y ≤ Real.exp Λ)
    (htv : (∑ x, ∑ y, |νv.w x * μv.w y * Kv x y - νw.w x * μw.w y * Kw x y|) ≤ δ*τ/100)
    (R : V → Prop) (hR : νw.mass (fun x => ¬ R x) ≤ δ)
    (hτ : 0 < τ) (hu : τ ≤ 1) (hδ : 0 < δ) :
    ∃ S : V → Prop, νv.mass (fun x => ¬ S x) ≤ 3*δ ∧
      (∀ x, S x → R x ∧ 0 < νv.w x ∧ νv.w x ≤ 2*νw.w x) ∧
      ∃ L : V → V → ℝ, (∀ x, S x → Mask (L x) ∧ Real.exp Λ * μw.avg (L x) ≤ 2*τ) ∧
      ∀ H : V → V → V → ℝ, (∀ y x x', 0 ≤ H y x x' ∧ H y x x' ≤ 1) →
        ∀ x x', S x → S x' → response μw Kw H x x' ≤ 2*response μv Kv H x x' +
          Real.exp Λ * μw.avg (fun y => L x y * Kw x' y + Kw x y * L x' y) := by
  let pv := Marker.edge νv μv Kv
  let pw := Marker.edge νw μw Kw
  let D := fun x => ∑ y, |pv x y - pw x y|
  let G := fun x => ∑ y, if 2 * μw.w y < μv.w y then pw x y else 0
  have hd (x) : |νv.w x - νw.w x| ≤ D x := by
    have h := Marker.dist_bound (pv x) (pw x)
    rw [show (∑ y, pv x y) = _ from Marker.row _ _ _ hrv x,
      show (∑ y, pw x y) = _ from Marker.row _ _ _ hrw x] at h
    exact h
  have hg (x) : 0 ≤ G x := by
    refine sum_nonneg fun y _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (νw.nn x) (μw.nn y)) (hw x y)
    exact le_rfl
  have hD : ∑ x, D x ≤ δ*τ/100 := htv
  have hG : ∑ x, G x ≤ δ*τ/100 :=
    (Marker.excess pv pw μv μw (Marker.col _ _ _ hcv) (Marker.col _ _ _ hcw)).trans hD
  obtain ⟨S,hs,ht⟩ := Marker.good_set νv νw D G R hτ hu hδ hd hg hD hG hR
  let L := fun x y => Marker.loss (μv.w y) (μw.w y) (Kv x y) (Kw x y) / Real.exp Λ
  have hL (x y) : Real.exp Λ * L x y =
      Marker.loss (μv.w y) (μw.w y) (Kv x y) (Kw x y) :=
    mul_div_cancel₀ _ (Real.exp_pos _).ne'
  refine ⟨S,hs,fun x h => ⟨(ht x h).1,(ht x h).2.1,(ht x h).2.2.1⟩,L,?_,?_⟩
  · intro x hx
    obtain ⟨_,hxv,hxw,hc'⟩ := ht x hx
    constructor
    · intro y
      have hl := Marker.loss_bd (μv.nn y) (μw.nn y) (hv x y) (hw x y)
      refine ⟨div_nonneg hl.1 (Real.exp_pos _).le, (div_le_iff₀ (Real.exp_pos _)).mpr ?_⟩
      rw [one_mul]
      exact hl.2.trans (hc x y)
    · rw [← Prob.avg_const_mul]
      simp only [hL]
      have hvw : 0 < νw.w x := by linarith
      apply (mul_le_mul_iff_right₀ hvw).mp
      have h1 := Marker.control νv νw μv μw Kv Kw hv x (hrv x hxv)
      refine h1.trans ?_
      change D x + |νv.w x - νw.w x| + G x ≤ νw.w x * (2*τ)
      linarith only [hd x,hc']
  · exact fun H hi x x' _ _ => Marker.compare μv μw Kv Kw hv hw Λ H hi x x' L hL

def Eligible {n a : ℕ} (C : Finset (Fin n)) (t₀ : Fin a) (r : Fin n) (i : Fin a) : Prop :=
  r ∈ C ∨ i = t₀

def activePair {n a : ℕ} {V : Type} (E : V → V → Prop)
    (A C : Finset (Fin n)) (t₀ : Fin a) (g : Fin n → Fin a → V → V → ℝ) (p₀ : ℝ)
    (x y : V) : Prop :=
  E x y ∧ ∀ r ∈ A, ∃ i, Eligible C t₀ r i ∧ p₀ ≤ g r i x y

theorem cover_pairs {n a : ℕ} {V : Type} (E : V → V → Prop) (he : PairOK E)
    (A C : Finset (Fin n)) (t₀ : Fin a) (g : Fin n → Fin a → V → V → ℝ)
    (p₀ : ℝ) (hs : ∀ r i x y, g r i x y = g r i y x) :
    ∃ B : Fin n → V → V → Prop, (∀ r, PairOK (B r)) ∧
      (∀ r x y, B r x y → E x y ∧ r ∈ A ∧ ∀ i, Eligible C t₀ r i → g r i x y < p₀) ∧
      ∀ x y, E x y → ¬ (∃ r, B r x y) → activePair E A C t₀ g p₀ x y := by
  let B := fun (r : Fin n) (x y : V) =>
    E x y ∧ r ∈ A ∧ ∀ i, Eligible C t₀ r i → g r i x y < p₀
  refine ⟨B,?_,fun _ _ _ h => h,?_⟩
  · intro r
    refine ⟨fun x h => he.1 x h.1, ?_⟩
    rintro x y ⟨hxy,hr,hg⟩
    refine ⟨he.2 x y hxy,hr,fun i hi => ?_⟩
    rw [hs r i y x]
    exact hg i hi
  · intro x y he' h
    refine ⟨he',?_⟩
    intro r hr
    by_contra! bad
    exact h ⟨r,he',hr,bad⟩

end R3

end

/-! Local data for a parked site are specified by the summaries at its ports. -/
noncomputable section
open scoped Classical
namespace R3.Station

theorem close {X R U : Type*} (a : X → ℕ) (b : R → ℕ)
    (face : R → U) (needs : X → Set U) (ports : R → Set U)
    (G : Prop) (initial : ∃ x, needs x = ∅)
    (step : ∀ x (W : Set R), needs x ⊆ face '' W →
      G ∨ (∃ y, a y < a x ∧ ∀ u ∈ needs y, u ∈ needs x ∨
        ∃ m, face m = u ∧ b m ≤ a x ∧ ports m ⊆ needs x) ∨
      ∃ r ∈ W, ∃ s, b s ≤ a x ∧ ports s ⊆ needs x ∧
        ∃ y, a y < b r ∧ needs y ⊆ insert (face s) (ports r)) : G := by
  let Y := {z : X × Set R // needs z.1 ⊆ face '' z.2}
  let u (z : Y) := a z.val.1
  let N (z : Y) := z.val.2
  let C (r : R) (Q : Set R) := ports r ⊆ face '' Q
  refine finish u b N C G ?_ ?_
  · obtain ⟨x,hx⟩ := initial
    exact ⟨⟨(x,∅),by simp [hx]⟩,rfl⟩
  · rintro ⟨⟨x,W⟩,hw⟩
    change needs x ⊆ face '' W at hw
    rcases step x W hw with h|⟨y,hy,hnew⟩|⟨r,hr,s,hs,hp,y,hy,hnew⟩
    · exact Or.inl h
    · let W' := W ∪ {m | b m ≤ a x ∧ ports m ⊆ needs x}
      have hh : needs y ⊆ face '' W' := by
        intro v hv
        rcases hnew v hv with ho|⟨m,he,hm⟩
        · exact Set.image_mono Set.subset_union_left (hw ho)
        · exact ⟨m, Or.inr hm, he⟩
      refine Or.inr (Or.inl ⟨⟨(y,W'),hh⟩,hy,?_⟩)
      intro m hm
      rcases (show m ∈ W' from hm) with hold|⟨hb,hsub⟩
      · exact Or.inl hold
      · exact Or.inr ⟨hb,hsub.trans hw⟩
    · refine Or.inr (Or.inr ⟨r,hr,s,hs,hp.trans hw,?_⟩)
      intro Q hQ
      have hh : needs y ⊆ face '' (insert s Q) := by
        rw [Set.image_insert_eq]
        exact hnew.trans (Set.insert_subset_insert hQ)
      exact ⟨⟨(y,insert s Q),hh⟩,hy,Set.Subset.rfl⟩

end R3.Station

end

/-! Local messages and the additive tracking of mixed prices, cf.
Sections 12 and 13 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

structure Port (V : Type) [Fintype V] (q n : ℕ) where
  role : Role q n
  kind : Params.Kind
  age : ℕ
  base : Prob V
  screen : V → V → Prop
  keep : V → Prop
  allowance : ℝ

open Params

variable {V : Type} [Fintype V] {q n p k i j : ℕ}

def Port.Good (h : Port V q n) (p k : ℕ) (π : Prob V) : Prop :=
  h.age ≤ nloc p ∧ h.base.dom (allShift p k h.age) π ∧ 0 ≤ h.allowance ∧
    h.allowance ≤ ((h.age+nloc p:ℕ):ℝ)*(stepCost p+1)

namespace Params

def priceBound (p i j : ℕ) : ℝ := ((i+j:ℕ):ℝ) * (stepCost p+1)

lemma step_pos (p : ℕ) : 0 < stepCost p := sc_pos p 230

lemma price_nonneg (p i j : ℕ) : 0 ≤ priceBound p i j :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (step_pos p).le zero_le_one)

lemma price_comm (p i j : ℕ) : priceBound p i j = priceBound p j i := by
  rw [priceBound, priceBound, Nat.add_comm]

lemma price_mono {i' j' : ℕ} (p : ℕ) (hi : i ≤ i') (hj : j ≤ j') :
    priceBound p i j ≤ priceBound p i' j' :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add hi hj)
    (add_nonneg (step_pos p).le zero_le_one)

lemma price_next (p i j : ℕ) :
    priceBound p (i+1) j = priceBound p i j + (stepCost p+1) := by
  simp only [priceBound, Nat.cast_add, Nat.cast_one]
  ring

lemma price_action {a b c : ℝ} (ha : a ≤ priceBound p i j) (hb : b ≤ priceBound p i j)
    (hc : c ≤ max a b + stepCost p) : c ≤ priceBound p (i+1) j := by
  rw [price_next]
  exact hc.trans (add_le_add (max_le ha hb) (le_add_of_nonneg_right zero_le_one))

lemma price_cap : ∀ᶠ p : ℕ in atTop,
    (2 * (nloc p : ℝ)+10) * (stepCost p+1) ≤ mixedCap p := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb (by decide : 230 < 240) 24 2] with p hp h
  have hi : (nloc p:ℝ) ≤ sc p 230 := sc_mono hp (by decide : 220 ≤ 230)
  have hs := sc_one p 230
  have hu : 2 * (nloc p : ℝ)+10 ≤ 12 * sc p 230 := by linarith
  have hv : stepCost p + 1 ≤ 2 * sc p 230 := by unfold stepCost; linarith
  have hpos := step_pos p
  exact (mul_le_mul hu hv (by positivity) (by linarith)).trans
    (by unfold mixedCap; linarith only [h])

lemma price_spare {a : ℝ} (hcap : (2*(nloc p : ℝ)+10)*(stepCost p+1) ≤ mixedCap p)
    (hi : i ≤ nloc p) (hj : j ≤ nloc p) (ha : a ≤ priceBound p i j) :
    a + 10*(stepCost p+1) ≤ mixedCap p := by
  have h := ha.trans (price_mono p hi hj)
  simp only [priceBound, Nat.cast_add] at h
  linarith only [h,hcap]

end Params

lemma Port.good_of_price {h : Port V q n} {π : Prob V} (hh : h.age ≤ nloc p)
    (hb : h.base.dom (allShift p k h.age) π) (hn : 0 ≤ h.allowance)
    (hi : i ≤ nloc p) (ha : h.allowance ≤ priceBound p i h.age) :
    h.Good p k π := by
  refine ⟨hh, hb, hn, ?_⟩
  rw [price_comm] at ha
  exact ha.trans (price_mono p le_rfl hi)

end R3

end

/-!
The family of transferable pair weights and the two terminal cases of
the splitting schedule. See Sections 1 and 8 in the manuscript submitted
by Ryan Alweiss, Hexagon 2612.02598v2.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

namespace Params
def weightTol (p : ℕ) : ℝ := 1 / (100 * (t p : ℝ))^5
def weightLoss (p : ℕ) : ℝ := 2 * alphaZero p / beta p
end Params
open Params

variable {V : Type} [Fintype V]

structure Weight (p : ℕ) (u : ℝ) (σ τ : Prob V) (w : V → V → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ w x y
  cap : ∀ x y, w x y ≤ Real.exp (oldCap p)
  cost : ∀ x y, 0 < w x y → gap p * Real.log (w x y) ≤ u
  rect : ∀ A B : V → Prop,
    (σ.prod τ).avg (fun z => if A z.1 ∧ B z.2 then w z.1 z.2 else 0) ≤
      (1+weightTol p) * (σ.mass A)^(1-weightLoss p) * (τ.mass B)^(1-weightLoss p)

def pairProd {a : ℕ} (W : Fin a → Fin a → V → V → ℝ) (x : Fin a → V) : ℝ :=
  ∏ i, ∏ j ∈ univ.filter (fun j => i < j), W i j (x i) (x j)

def Rare (p : ℕ) (c : Finset V → Bool) (k : ℕ) (μ : Prob V) (E : V → V → Prop) : Prop :=
  ∀ (ξ : Fin (2^k) → Prob V), (∀ i, (ξ i).dom (rCost p k) μ) →
  ∀ W : Fin (2^k) → Fin (2^k) → V → V → ℝ,
    (∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) →
    (Prob.pi ξ).avg (fun x => if Clique c true E x then pairProd W x else 0) ≤
      Real.exp (-(dCost p k))

theorem Weight.mono {p : ℕ} {u v : ℝ} {σ τ : Prob V} {w : V → V → ℝ}
    (h : Weight p u σ τ w) (hu : u ≤ v) : Weight p v σ τ w :=
  ⟨h.nn,h.cap,fun x y hxy => (h.cost x y hxy).trans hu,h.rect⟩

theorem rect_one (σ τ : Prob V) (A B : V → Prop) :
    (σ.prod τ).avg (fun z => if A z.1 ∧ B z.2 then 1 else 0) = σ.mass A * τ.mass B := by
  rw [Prob.avg_prod, Prob.mass, Prob.mass, ← Prob.avg_mul]
  congr 1
  funext x
  by_cases hx : A x <;> simp [hx,Prob.avg_zero]

theorem Weight.one (p : ℕ) {u : ℝ} (hu : 0 ≤ u) (σ τ : Prob V) :
    Weight p u σ τ (fun _ _ => 1) := by
  refine ⟨fun _ _ => zero_le_one,fun _ _ => Real.one_le_exp_iff.mpr (sc_pos _ _).le,
    fun _ _ _ => by simpa using hu,?_⟩
  intro A B
  rw [rect_one]
  have hd : 0 ≤ weightLoss p := by
    unfold weightLoss alphaZero vbase beta
    have h₁ := sc_pos p 800
    have h₂ := sc_pos p 80
    positivity
  have hρ : 0 ≤ weightTol p := by unfold weightTol; positivity
  have h1 := Real.self_le_rpow_of_le_one (σ.mass_nonneg A) (σ.mass_le_one A)
    (sub_le_self (1:ℝ) hd)
  have h2 := Real.self_le_rpow_of_le_one (τ.mass_nonneg B) (τ.mass_le_one B)
    (sub_le_self (1:ℝ) hd)
  have hf : 1 ≤ 1+weightTol p := le_add_of_nonneg_right hρ
  exact mul_le_mul (h1.trans (le_mul_of_one_le_left
    ((σ.mass_nonneg A).trans h1) hf)) h2 (τ.mass_nonneg B)
    (mul_nonneg (by linarith) ((σ.mass_nonneg A).trans h1))

theorem rare_top {p : ℕ} {c : Finset V → Bool} (h : Avoid c true (2^p))
    (μ : Prob V) : Rare p c p μ Full := by
  intro ξ _ W _
  apply le_trans _ (Real.exp_pos _).le
  apply (Prob.pi ξ).avg_le
  intro x
  rw [ite_eq_right (h x)]

private def twoPerm (V : Type) : (Fin 2 → V) ≃ (V × V) where
  toFun x := (x 0,x 1)
  invFun z := ![z.1,z.2]
  left_inv x := by funext i;fin_cases i <;>rfl
  right_inv _ := rfl

omit [Fintype V] in
private theorem pair_event {c : Finset V → Bool} {E : V → V → Prop}
    (h : PairOK E) (x : Fin 2 → V) :
    Clique c true E x ↔ E (x 0) (x 1) := by
  constructor
  · exact fun h' => h'.2.1 0 1 (by decide)
  · intro he
    have hne : x 0 ≠ x 1 := by
      intro hh
      apply h.1 (x 1)
      exact hh ▸ he
    refine ⟨?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hne,hne.symm]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [he,h.2 _ _ he]
    · intro i j k hij hik hjk
      omega

theorem rare_first {p : ℕ} (hp : 1 ≤ p) {c : Finset V → Bool} {μ : Prob V}
    {E : V → V → Prop} (he : PairOK E) (h : Rare p c 1 μ E) :
    μ.pairMass E ≤ (sc p 3)⁻¹ := by
  have hdom : μ.dom (rCost p 1) μ :=
    fun x => le_mul_of_one_le_left (μ.nn _) (Real.one_le_exp_iff.mpr (r_pos _ _).le)
  have h' := h (fun _ => μ) (fun _ => hdom) (fun _ _ _ _ => 1)
    (fun _ _ _ => Weight.one _ (d_pos _ _).le _ _)
  have heq : μ.pairMass E =
      (Prob.pi (fun _ : Fin 2 => μ)).avg (fun x =>
        if Clique c true E x then pairProd (fun _ _ _ _ => 1) x else 0) := by
    unfold Prob.pairMass Prob.mass Prob.avg
    symm
    refine Fintype.sum_equiv (twoPerm V) _ _ fun x => ?_
    simp only [twoPerm,Prob.pi,Prob.prod,Fin.prod_univ_two,
      pairProd,prod_const_one,pair_event he]
    rfl
  apply heq.le.trans (h'.trans _)
  rw [Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (sc_pos _ _)).mpr
  have hu : sc p 3 ≤ dCost p 1 := by
    simpa only [dCost,pow_one] using sc_mono (p:=p) hp (by decide : 3 ≤ 5)
  exact hu.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
namespace Copies
variable {I J V : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]

def fiber (m : J → I) (i : I) : Finset J := univ.filter fun j => m j = i

def mult (m : J → I) (S : Finset I) : ℝ := ∏ i ∈ S, ((fiber m i).card : ℝ)

def pull (m : J → I) (T : Finset J) (x : J → V) : I → V :=
  x ∘ Function.invFunOn m (T : Set J)

def copies (m : J → I) (S : Finset I) : Finset (Finset J) :=
  univ.filter fun T => T.image m = S ∧ Set.InjOn m (T : Set J)


def selector (m : J → I) (i : I) : Prob J := by
  by_cases h : (fiber m i).Nonempty
  · refine ⟨fun j => if j ∈ fiber m i then ((fiber m i).card : ℝ)⁻¹ else 0,
      fun j => by split <;> positivity, ?_⟩
    have hp : ((fiber m i).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hp
  · let a : J := Classical.arbitrary J
    exact ⟨fun j => if j = a then 1 else 0,fun _ => by split <;> norm_num,by simp⟩

omit [Fintype I] [DecidableEq J] [Nonempty J] in
theorem fiber_iff {m : J → I} {i : I} {j : J} : j ∈ fiber m i ↔ m j = i := by
  simp [fiber]

omit [Fintype I] in
theorem selector_at (m : J → I) (i : I) (h : (fiber m i).Nonempty) (j : J) :
    (selector m i).w j = if m j = i then ((fiber m i).card : ℝ)⁻¹ else 0 := by
  unfold selector
  simp [h,fiber_iff]

theorem selector_lifts (m : J → I) (r : I → J) (h : 0 < (Prob.pi (selector m)).w r)
    (i : I) (hi : (fiber m i).Nonempty) : m (r i) = i := by
  by_contra hn
  have he := selector_at m i hi (r i)
  rw [ite_eq_right hn] at he
  have : (Prob.pi (selector m)).w r = 0 :=
    prod_eq_zero (mem_univ i) he
  exact h.ne' this

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem pull_apply {m : J → I} {T : Finset J} (hi : Set.InjOn m (T : Set J))
    (x : J → V) {j : J} (hj : j ∈ T) : pull m T x (m j) = x j := by
  exact congrArg x (hi.leftInvOn_invFunOn hj)

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem pull_factor [Nonempty V] {m : J → I} {T : Finset J} (f : Fac I V)
    (hd : Depends (T.image m) (f (T.image m))) (x : J → V) :
    f (T.image m) (pull m T x) = relabelFac m f T x := by
  apply hd
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have ht : ∃ a ∈ T, m a = m j := ⟨j,hj,rfl⟩
  simp only [pull,Function.comp_apply,Function.invFunOn,fillFrom,
    mem_coe,ht,dite_eq_left]

omit [Fintype I] [Nonempty J] [DecidableEq J] in
theorem copies_iff {m : J → I} {T : Finset J} {S : Finset I} :
    T ∈ copies m S ↔ T.image m = S ∧ Set.InjOn m (T : Set J) := by
  simp [copies]

omit [Fintype I] [Nonempty J] [DecidableEq J] in
theorem copy_fill {m : J → I} {T : Finset J} {S : Finset I}
    (ht : T ∈ copies m S) {i : I} (hi : i ∈ S) :
    ∃ a ∈ T, m a = i := by
  rw [← (copies_iff.mp ht).1] at hi
  exact mem_image.mp hi

private def chooseHit (m : J → I) (T : Finset J) (i : I) (j : J) : ℝ :=
  if j = Function.invFunOn m (T : Set J) i then 1 else 0

omit [Fintype I] in
private theorem hit_iff {m : J → I} {S : Finset I} {T : Finset J}
    (ht : T ∈ copies m S) (r : I → J) (hr : ∀ i ∈ S, m (r i) = i) :
    (∏ i ∈ S, chooseHit m T i (r i)) =
      if S.image r = T then 1 else 0 := by
  by_cases hx : S.image r = T
  · rw [ite_eq_left hx]
    apply prod_eq_one
    intro i hi
    have item : r i ∈ T := hx ▸ mem_image_of_mem r hi
    have e := (copies_iff.mp ht).2.leftInvOn_invFunOn item
    rw [hr i hi] at e
    exact ite_eq_left e.symm
  · rw [ite_eq_right hx]
    have hz : ∃ i ∈ S, r i ∉ T := by
      by_contra! hall
      apply hx
      apply Subset.antisymm
      · exact image_subset_iff.mpr hall
      · intro j hj
        have hij : m j ∈ S := (copies_iff.mp ht).1 ▸ mem_image_of_mem m hj
        exact mem_image.mpr ⟨m j,hij,(copies_iff.mp ht).2 (hall _ hij) hj (hr _ hij)⟩
    obtain ⟨i,hi,hn⟩ := hz
    apply prod_eq_zero hi
    apply ite_eq_right
    intro h
    exact hn (h.symm ▸ Function.invFunOn_mem (copy_fill ht hi))

omit [Fintype I] [Nonempty J] in
private theorem actual_copy {m : J → I} {S : Finset I} {r : I → J}
    (hr : ∀ i ∈ S, m (r i) = i) : S.image r ∈ copies m S := by
  rw [copies_iff,image_image]
  constructor
  · exact image_congr hr |>.trans image_id
  · intro i hi j hj he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact congrArg r ((hr a ha).symm.trans (he.trans (hr b hb)))

omit [Fintype I] in
private theorem recoverValue {m : J → I} {S : Finset I} (f : (I → V) → ℝ)
    (hd : Depends S f) (x : J → V) (r : I → J) (hr : ∀ i ∈ S, m (r i) = i) :
    f (x ∘ r) = ∑ T ∈ copies m S, (∏ i ∈ S, chooseHit m T i (r i))* f (pull m T x) := by
  have ht := actual_copy hr
  calc
    _ = ∑ T ∈ copies m S, if S.image r = T then f (pull m T x) else 0 := by
      rw [sum_ite_eq_of_mem _ _ (fun T => f (pull m T x)) ht]
      apply hd
      intro i hi
      simpa only [Function.comp_apply,hr i hi] using
        (pull_apply (copies_iff.mp ht).2 x (mem_image_of_mem r hi)).symm
    _ = _ := by
      exact sum_congr rfl fun T hT => by
        rw [hit_iff hT r hr,ite_mul,one_mul,zero_mul]


private theorem hit_mass {m : J → I} {T : Finset J} {S : Finset I}
    (ht : T ∈ copies m S) :
    mult m S * (Prob.pi (selector m)).avg (fun r => ∏ i ∈ S, chooseHit m T i (r i)) = 1 := by
  rw [Prob.avg_pi_prod (selector m) S (chooseHit m T),mult,← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  have hh := copy_fill ht hi
  let a := Function.invFunOn m (T : Set J) i
  have ha : m a = i := Function.invFunOn_eq hh
  have hp : (fiber m i).Nonempty := ⟨a,fiber_iff.mpr ha⟩
  have he : (selector m i).avg (chooseHit m T i) = (selector m i).w a := by
    simp only [Prob.avg,chooseHit,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,a]
  rw [he, selector_at m i hp, ite_eq_left ha]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.card_pos.ne')

theorem score_average (m : J → I) (S : Finset I) (f : (I → V) → ℝ)
    (hd : Depends S f) (x : J → V) :
    (Prob.pi (selector m)).avg (fun r => mult m S * f (x ∘ r)) =
      ∑ T ∈ copies m S, f (pull m T x) := by
  by_cases h : ∀ i ∈ S, (fiber m i).Nonempty
  · let P := Prob.pi (selector m)
    let g := fun T (r : I → J) => (∏ i ∈ S, chooseHit m T i (r i))*f (pull m T x)
    have he : P.avg (fun r => f (x ∘ r)) =
        P.avg (fun r => ∑ T ∈ copies m S, g T r) := by
      unfold Prob.avg
      refine sum_congr rfl ?_
      intro r _
      rcases (P.nn r).eq_or_lt with hr|hr
      · simp [← hr]
      · exact congrArg (P.w r * ·) (recoverValue f hd x r (fun i hi => selector_lifts m r hr i (h i hi)))
    change P.avg _ = _
    rw [P.avg_const_mul,he,P.avg_sum (copies m S) g,mul_sum]
    apply sum_congr rfl
    intro T ht
    unfold g
    rw [P.avg_mul,← mul_assoc,hit_mass ht,one_mul]
  · push Not at h
    obtain ⟨i,hi,hm⟩ := h
    have h0 : mult m S = 0 := prod_eq_zero hi (by simp [hm])
    have hn : copies m S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨j,_,hj⟩ := copy_fill hT hi
      have : j ∈ fiber m i := fiber_iff.mpr hj
      simp [hm] at this
    simp [h0,hn,Prob.avg_zero]


def retained (m : J → I) (E : Finset (Finset I)) : Finset (Finset J) :=
  univ.filter fun T => T.image m ∈ E ∧ Set.InjOn m (T : Set J)

omit [Fintype I] [DecidableEq J] [Nonempty J] in
theorem retained_iff {m : J → I} {E : Finset (Finset I)} {T : Finset J} :
    T ∈ retained m E ↔ T.image m ∈ E ∧ Set.InjOn m (T : Set J) := by
  simp [retained]

theorem sum_average [Nonempty V] (m : J → I) (E : Finset (Finset I)) (K : Fac I V)
    (hd : ∀ S ∈ E, Depends S (K S)) (x : J → V) :
    (Prob.pi (selector m)).avg (fun r => ∑ S ∈ E, mult m S * K S (x ∘ r)) =
      ∑ T ∈ retained m E, relabelFac m K T x := by
  have hi : ∀ T ∈ retained m E, T.image m ∈ E := fun _ h => (retained_iff.mp h).1
  rw [← sum_fiberwise_of_maps_to (g:=Finset.image m) hi (fun T => relabelFac m K T x)]
  rw [Prob.avg_sum _ E (fun S r => mult m S * K S (x ∘ r))]
  refine sum_congr rfl ?_
  intro S hS
  rw [score_average m S (K S) (hd S hS)]
  have he : {T ∈ retained m E | T.image m = S} = copies m S := by
    ext T
    simp only [mem_filter,retained_iff,copies_iff]
    grind
  rw [he]
  apply sum_congr rfl
  intro T hT
  have ht := (copies_iff.mp hT).1
  have hp : Depends (T.image m) (K (T.image m)) := by rw [ht];exact hd S hS
  simpa only [ht] using pull_factor K hp x

end Copies
end R3

end

/-! Integrating the transfer at a designated tag against an arbitrary mask on the leaves.
This avoids a separate exceptional set for each ordered pair. -/

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def ShiftUpper (ν μ : Prob V) (K : V → V → ℝ) (ε : ℝ) : Prop :=
  ∀ u v : V → ℝ, Mask u → Mask v →
    ν.avg (fun x => u x * μ.avg (fun y => K x y * v y)) ≤
      3/2 * ν.avg u * μ.avg v + ε

namespace Marker

private theorem resample (ξ : I → Prob V) (j : I) (f : (I → V) → ℝ) :
    (Prob.pi ξ).avg f = (Prob.pi ξ).avg (fun x =>
        (ξ j).avg (fun u => f (Function.update x j u))) := by
  rw [← Prob.avg_pi_splice ξ (univ.erase j) f]
  apply congrArg (Prob.pi ξ).avg
  funext x
  have h (y : I → V) : splice (univ.erase j) x y = Function.update x j (y j) := by
    funext i
    by_cases he : i = j <;> simp [he,splice]
  simp only [h]
  exact Prob.avg_pi_apply ξ j (fun u => f (Function.update x j u))

private theorem coord_pos {ξ : I → Prob V} {x : I → V} (hx : 0 < (Prob.pi ξ).w x) (i : I) :
    0 < (ξ i).w (x i) := by
  apply ((ξ i).nn _).lt_of_ne
  intro he
  exact hx.ne' (prod_eq_zero (mem_univ i) he.symm)

private theorem row_amount (ξ : I → Prob V) (μ : Prob V) (i j : I) (hij : i ≠ j)
    (M : (I → V) → ℝ) (hM : Mask M) (K L : V → V → ℝ)
    (C τ ε : ℝ) (hC : 0 ≤ C)
    (hr : ∀ x, 0 < (ξ i).w x → Mask (L x) ∧ C * μ.avg (L x) ≤ 2*τ)
    (hU : ShiftUpper (ξ j) μ K ε) :
    C * (Prob.pi ξ).avg (fun x =>
      M x * μ.avg (fun y => K (x j) y * L (x i) y)) ≤
        3*τ * (Prob.pi ξ).avg M + C*ε := by
  let Q := Prob.pi ξ
  let a := fun x : I → V => M x * μ.avg (fun y => K (x j) y * L (x i) y)
  have hb (x : I → V) (hx : 0 < Q.w x) :
      C * (ξ j).avg (fun v => a (Function.update x j v)) ≤
        3*τ * (ξ j).avg (fun v => M (Function.update x j v)) + C*ε := by
    let u := fun v => M (Function.update x j v)
    obtain ⟨hl,hc'⟩ := hr (x i) (coord_pos hx i)
    have hk := hU u (L (x i)) (fun _ => hM _) hl
    have hu : 0 ≤ (ξ j).avg u := (ξ j).avg_nonneg (fun v => (hM _).1)
    have e (v : V) : a (Function.update x j v) =
        u v * μ.avg (fun y => K v y * L (x i) y) := by
      simp only [a,u,Function.update_self,Function.update_of_ne hij]
    simp only [e]
    change _ ≤ 3*τ * (ξ j).avg u + C*ε
    apply (mul_le_mul_of_nonneg_left hk hC).trans
    linarith only [mul_le_mul_of_nonneg_left hc' hu]
  change C * Q.avg a ≤ 3 * τ * Q.avg M + C * ε
  rw [show Q.avg a = _ from resample ξ j a, show Q.avg M = _ from resample ξ j M]
  have hL := Q.avg_mono_w hb
  rw [Prob.avg_const_mul,Prob.avg_add,Prob.avg_const_mul,Prob.avg_const] at hL
  exact hL

end Marker

theorem marker_average (ξ : I → Prob V) (μv μw : Prob V) (i j : I) (hij : i ≠ j)
    (Kv Kw L : V → V → ℝ) (S : V → Prop)
    (H : V → V → V → ℝ) (M : (I → V) → ℝ) (hM : Mask M)
    (C τ ε p₀ : ℝ) (hC : 0 ≤ C)
    (hS : ∀ k x, 0 < (ξ k).w x → S x)
    (hL : ∀ x, S x → Mask (L x) ∧ C * μw.avg (L x) ≤ 2*τ)
    (hU : ∀ k, ShiftUpper (ξ k) μw Kw ε)
    (hcmp : ∀ x x', S x → S x' → response μw Kw H x x' ≤ 2*response μv Kv H x x' +
      C * μw.avg (fun y => L x y * Kw x' y + Kw x y * L x' y))
    (hin : ∀ x, 0 < (Prob.pi ξ).w x → 0 < M x → response μv Kv H (x i) (x j) ≤ p₀)
    (hε : 2*C*ε ≤ (3*p₀-6*τ) * (Prob.pi ξ).avg M) :
    (Prob.pi ξ).avg (fun x => M x * response μw Kw H (x i) (x j)) ≤
      5*p₀ * (Prob.pi ξ).avg M := by
  let P := Prob.pi ξ
  let A := fun (k l : I) (x : I → V) => M x * μw.avg (fun y => Kw (x l) y * L (x k) y)
  have bound (k l : I) (hkl : k ≠ l) :
      C * P.avg (A k l) ≤ 3*τ * P.avg M + C*ε :=
    Marker.row_amount ξ μw k l hkl M hM Kw L C τ ε hC
      (fun x hx => hL x (hS k x hx)) (hU l)
  have row (x : I → V) (hx : 0 < P.w x) :
      M x * response μw Kw H (x i) (x j) ≤
        2*p₀ * M x + C * A i j x + C * A j i x := by
    have hi := hS i (x i) (Marker.coord_pos hx i)
    have hj := hS j (x j) (Marker.coord_pos hx j)
    have hc := hcmp _ _ hi hj
    rw [Prob.avg_add] at hc
    have rev : μw.avg (fun y => L (x i) y * Kw (x j) y) =
        μw.avg (fun y => Kw (x j) y * L (x i) y) := by
      exact congrArg μw.avg (funext (fun _ => mul_comm _ _))
    rw [rev] at hc
    unfold A
    rcases (hM x).1.eq_or_lt with h0 | h0
    · simp [← h0]
    have hin' := hin x hx h0
    linarith only [mul_le_mul_of_nonneg_left hc h0.le,mul_le_mul_of_nonneg_left hin' h0.le]
  have havg := P.avg_mono_w row
  rw [Prob.avg_add, Prob.avg_add, Prob.avg_const_mul, Prob.avg_const_mul,
    Prob.avg_const_mul] at havg
  change 2*C*ε ≤ (3*p₀-6*τ) * P.avg M at hε
  change P.avg _ ≤ 5*p₀ * P.avg M
  linarith only [havg,bound i j hij,bound j i hij.symm,hε]

end R3

end

/-! Ordered kernels and the blue-triple demands at a pair of future points. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {I V : Type} [DecidableEq I]

def pairAt (K : Fac I V) (i j : I) (x y : V) : ℝ :=
  K {i,j} (fun l => if l = i then x else y)

theorem pairAt_eq {K : Fac I V} {i j : I}
    (hij : i ≠ j) (hd : Depends {i,j} (K {i,j})) (z : I → V) :
    pairAt K i j (z i) (z j) = K {i,j} z := by
  apply hd
  intro l hl
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl|rfl
  · simp
  simp [Ne.symm hij]

theorem pairAt_swap {K : Fac I V} {i j : I}
    (hij : i ≠ j) (hd : Depends {i,j} (K {i,j})) (x y : V) :
    pairAt K j i y x = pairAt K i j x y := by
  unfold pairAt
  rw [pair_comm j i]
  apply hd
  intro l hl
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl|rfl
  · simp [hij]
  simp [hij.symm]

def blueMark (c : Finset V → Bool) (y x x' : V) : ℝ :=
  if c {y,x,x'} = false then 1 else 0

theorem blueMark_bd (c : Finset V → Bool) (y x x' : V) :
    0 ≤ blueMark c y x x' ∧ blueMark c y x x' ≤ 1 := by
  unfold blueMark
  split <;> norm_num

theorem blueMark_swap (c : Finset V → Bool) (y x x' : V) :
    blueMark c y x x' = blueMark c y x' x := by
  unfold blueMark
  rw [pair_comm x x']

theorem blueMark_lt {c : Finset V → Bool} {y x x' : V}
    (h : blueMark c y x x' < 1) : c {y,x,x'} = true := by
  cases h' : c {y,x,x'}
  · simp [blueMark,h'] at h
  rfl

variable [Fintype V]

theorem response_blue_symm (μ : Prob V) (K : V → V → ℝ)
    (c : Finset V → Bool) (x x' : V) :
    response μ K (blueMark c) x x' = response μ K (blueMark c) x' x := by
  unfold response
  apply congrArg μ.avg
  funext y
  rw [blueMark_swap, mul_comm (K x y) (K x' y)]

def roleSignal {q n a : ℕ} (ν : Pos q n a → Prob V) (K : Fac (Pos q n a) V)
    (c : Finset V → Bool) (r : Role q n) (i : Fin a) :=
  response (ν (Sum.inl (r,i))) (pairAt K (fstY q n a) (Sum.inl (r,i))) (blueMark c)

theorem roleSignal_symm {q n a : ℕ} (ν : Pos q n a → Prob V) (K : Fac (Pos q n a) V)
    (c : Finset V → Bool) (r : Role q n) (i : Fin a) (x x' : V) :
    roleSignal ν K c r i x x' = roleSignal ν K c r i x' x :=
  response_blue_symm _ _ _ _ _

end R3

end

/-! A joint change of priors on a star of blocks, for Sections 7 and 12
of Hexagon 2612.02598v2. A block index of none denotes the centre. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

def centreLoss (p : ℕ) := (sc p 142)⁻¹ ^ 2

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
variable {p k : ℕ}

structure Meeting (p k : ℕ) (I V J : Type) [Fintype I] [DecidableEq I] [Fintype V]
    [Fintype J] where
  A : Option J → OptProblem I V
  Z : ∀ j, OptResult (A j)
  S : ∀ j, Sender (Z j).Q (A j).future
  pre : ∀ j, Pre p k (Z j)
  val : ∀ j, Valid p (Z j) (S j)
  first : I
  first_in : ∀ j, first ∈ (A j).future
  Y : J → I
  X : J → I
  inj : Function.Injective Y
  Yold : ∀ j, Y j ∈ (A none).old
  Xold : ∀ j, X j ∈ (A (some j)).old
  size : Fintype.card (Option J) * Fintype.card I ≤ Params.t p
  passed : (S none).acceptable (univ.image Y) (centreLoss p)
  accepted : ∀ j x, 0 < (Z none).Q.w x →
    (S (some j)).gate (X j) (x (Y j)) (x (S none).sel)
  inc : J → ℝ
  inc_nn : ∀ j, 0 ≤ inc j
  inc_bound : ∀ j, inc j ≤ Params.shiftPre p k
  prior_shift : ∀ j, ((Z none).Q.marg (Y j)).dom (inc j)
      ((Z (some j)).ν (S (some j)).sel)
  small : ∀ j, (A (some j)).α (S (some j)).sel * (inc j + 10) ≤ (sc p 710)⁻¹
  ordinary : ∀ j i, i ∈ (A j).old → (A j).α i = Params.alphaPre p
  cent : (A none).α (S none).sel = Params.alphaTwo p k
  neigh : ∀ j, (A (some j)).α (S (some j)).sel ≤ Params.alphaPre p

namespace Meeting
variable (M : Meeting p k I V J)

def coeff : Option J → I → ℝ
  | none, i => if i ∈ (M.A none).future then Params.alphaOne p k else Params.alphaZero p
  | some j, i => if i = M.X j then Params.alphaOne p k else Params.alphaZero p

def baseline : Option J → I → Prob V
  | none, i => source (M.Z none) (M.S none).sel i
  | some j, i =>
      if i ∈ (M.A (some j)).future then (M.Z none).ν (M.Y j)
      else if i = M.X j then (M.Z none).ν (M.S none).sel
      else (M.Z (some j)).ν i

def cap : Option J → Finset I → ℝ
  | none, e => bump p (M.A none) e
  | some j, e =>
      if M.X j ∈ e ∧ ¬ e ⊆ (M.A (some j)).old then
        (M.A none).L {M.Y j,(M.S none).sel} + sc p 220
      else bump p (M.A (some j)) e

def support : Option J → (I → V) → Prop
  | none, x => (M.A none).hard x
  | some j, x => (M.A (some j)).hard x ∧
      ∀ y ∈ (M.A (some j)).future, (M.S none).gate (M.Y j) (x (M.X j)) (x y)

def edges : Option J → Finset (Finset I)
  | none => arms (univ.image M.Y) M.first
  | some j => {{M.X j,M.first}}

def after (j : Option J) (π : I → Prob V) (T : Prob (I → V)) : OptProblem I V :=
  { M.A j with
    π := π
    α := M.coeff j
    L := M.cap j
    hard := M.support j
    ω := Params.omegaPrice p
    targets := M.edges j
    T := fun _ => T }

def compatible (π : Option J → I → Prob V) : Prop :=
  (∀ j, Prior p (M.A j).future (M.baseline j) (π j) (M.coeff j)) ∧
    ∀ j, π none M.first = π (some j) (M.X j) ∧
      π none (M.Y j) = π (some j) M.first

def exactTrial (T : Option J → Prob (I → V)) : Prop :=
  ∀ j, sep (T none) M.first (M.Y j) = sep (T (some j)) (M.X j) M.first

def loss (p : ℕ) : ℝ := Params.decrease p + Params.t p * Params.decrease p

def close (Q : Option J → Prob (I → V)) : Prop :=
  ∀ j, discrepancy (sep (Q none) M.first (M.Y j)) (sep (Q (some j)) (M.X j) M.first)
    ≤ loss p / Params.omegaPrice p

def success : Prop :=
  ∃ (π : Option J → I → Prob V) (T : Option J → Prob (I → V)),
    M.compatible π ∧ M.exactTrial T ∧
    ∃ U : ∀ j, OptResult (M.after j (π j) (T j)),
      (∃ j, (U j).E < (M.Z j).E - Params.decrease p) ∨
      ((∀ j, (U j).E ≤ (M.Z j).E + loss p) ∧ M.close (fun j => (U j).Q))

end Meeting
end R3.Transfer

end

/-! Uniform bounds on one local history and the two endpoints of an edge. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Params

variable {p k i j : ℕ}

def cash (p k : ℕ) : ℝ :=
  1 + (t p:ℝ) * ((prom p k + (t p:ℝ)*(ins p k+1) + 2) + (ins p k+1))

structure CarryScale (p k : ℕ) : Prop where
  large : 100 ≤ vbase p
  small : (nloc p:ℝ) ≤ vbase p
  cap : cash p k ≤ energy p k / 100
  limit : energy p k / 100 ≤ (nloc p:ℝ) * sigma p
  clear : 20*(ins p k+1) ≤ clearCost p k
  fresh : ∀ {j}, j ≤ nloc p → oldShift p k .fresh j + 10 ≤ shiftPost p k
  first : ∀ {j}, j ≤ nloc p → oldShift p k .first j + 10 ≤ shiftMid p
  joint : ∀ {j}, j ≤ nloc p → oldShift p k .joint j + 10 ≤ shiftPre p k
  hot : ∀ {j}, j ≤ nloc p → hotShift p k j + 10 ≤ shiftPost p k
  all : allShift p k (nloc p+5) ≤ lawCost p k
  price : (2*(nloc p:ℝ)+10)*(stepCost p+1) ≤ mixedCap p

lemma ins_pos (p k : ℕ) : 0 < ins p k := mul_pos (sc_pos p 4) (d_pos p k)
lemma prom_pos (p k : ℕ) : 0 < prom p k := mul_pos (pow_pos (sc_pos p 4) _) (d_pos p k)
lemma sigma_pos (p : ℕ) : 0 < sigma p := by
  have := sc_pos p 150
  unfold sigma
  positivity
lemma sigma_le_one (p : ℕ) : sigma p ≤ 1 :=
  div_le_self zero_le_one (by linarith [sc_one p 150] : (1:ℝ) ≤ 4 * sc p 150)

def CarryScale.clock (h : CarryScale p k) : Station.Clock where
  t := t p
  N := nloc p
  ci := ins p k
  cp := prom p k
  σ := sigma p
  ci_nn := (ins_pos p k).le
  cp_nn := (prom_pos p k).le
  pos := sigma_pos p
  small := sigma_le_one p
  cap := h.cap.trans h.limit

lemma CarryScale.budget (h : CarryScale p k) :
    h.clock.budget ≤ energy p k / 100 := h.cap

private lemma cash_aux {T y z : ℝ} (hT : 0 ≤ T) (ht : T ≤ y) (hy : 1000 ≤ y) (hz : 1 ≤ z) :
    1 + T * ((y^3*z + T*(y*z+1)+2)+(y*z+1)) ≤ y^10*z/100 ∧
    20*(y*z+1) ≤ y^2*z := by
  have h : 1 ≤ y := by linarith
  have hx := one_le_mul_of_one_le_of_one_le h hz
  have h₁ : y*z ≤ y^3*z :=
    mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 3))
      (zero_le_one.trans hz)
  have h₂ : T*(y*z+1) ≤ 2*(y^3*z) := by
    calc
      _ ≤ y*(2*(y*z)) := mul_le_mul ht (by linarith) (by linarith) (by linarith)
      _ = 2*(y^2*z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide)) (zero_le_one.trans hz))
        (by norm_num)
  have h₃ : (y^3*z + T*(y*z+1)+2)+(y*z+1) ≤ 7*(y^3*z) := by linarith
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hT).trans
    (mul_le_mul_of_nonneg_right ht (show 0 ≤ 7*(y^3*z) by linarith))
  have h₅ := mul_le_mul_of_nonneg_right hy
    (mul_nonneg (pow_nonneg (zero_le_one.trans h) 4) (zero_le_one.trans hz))
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide : 5 ≤ 10))
    (zero_le_one.trans hz)
  have h₇ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=4) h) hz
  have h₈ := mul_le_mul_of_nonneg_right hy (zero_le_one.trans hx)
  constructor
  · linarith only [h₄,h₅,h₆,h₇]
  · linarith only [h₈,hx]

private lemma carry_aux {R V j z : ℝ} (hR : 1 ≤ R) (hV : 100 ≤ V)
    (hj : j ≤ V) (hz : 1 ≤ z) :
    R+2+(j+3)*(2*(R*z))+10 ≤ R*(z*V^2) := by
  have h := one_le_mul_of_one_le_of_one_le hR hz
  have hr := le_mul_of_one_le_right (zero_le_one.trans hR) hz
  have he : 13 + (V+3)*2 ≤ V^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right he (zero_le_one.trans h)
  have h₂ := mul_le_mul_of_nonneg_right hj (zero_le_one.trans h)
  linarith

private lemma misc_bounds {V R j : ℝ} (hV : 100 ≤ V) (hR : 1 ≤ R)
    (hj : j ≤ V) (hj0 : 0 ≤ j) :
    R+1+(j+3)*V^16 + 10 ≤ R*V^26 ∧
    1+(j+3)*V^16 + 10 ≤ V^18 ∧
    R+2+(j+3)*(R*V^32) + 10 ≤ R*V^38 ∧
    R+1+(j+3)*(V^18+V^24) + 10 ≤ R*V^26 ∧
    (j+6)*(2*(R*V^38)+3*(R*V^52)) ≤ R*V^60 := by
  have hv : 1 ≤ V := by linarith
  have hR0 := zero_le_one.trans hR
  have h₁ := carry_aux (R:=1) le_rfl hV hj (one_le_pow₀ (n:=16) hv)
  have h₂ := carry_aux hR hV hj (one_le_pow₀ (n:=32) hv)
  have h₃ := carry_aux hR hV hj (one_le_pow₀ (n:=24) hv)
  have hV0 : 0 < V := by linarith
  have h₄ := mul_le_mul_of_nonneg_right (show j+6 ≤ 2*V by linarith)
    (show 0 ≤ 2*(R*V^38)+3*(R*V^52) by positivity)
  have h25 := pow_le_pow_right₀ hv (by decide : 16 ≤ 24)
  have h26 := pow_le_pow_right₀ hv (by decide : 18 ≤ 24)
  have hR24 := le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ (n:=24) hv)) hR
  have h5 := mul_le_mul_of_nonneg_left (le_trans h25 hR24) (by linarith : 0 ≤ j+3)
  have h6 := mul_le_mul_of_nonneg_left (le_trans h26 hR24) (by linarith : 0 ≤ j+3)
  have h7 := mul_le_mul_of_nonneg_left hR24 (by linarith : 0 ≤ j+3)
  have h8 := mul_nonneg (by linarith : 0 ≤ j+3)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (n:=24) hv)))
  have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by decide : 34 ≤ 38)) hR0
  have h10 := mul_nonneg (by linarith : 0 ≤ j+3)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (n:=32) hv)))
  have h11 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by decide : 39 ≤ 53)) hR0
  have h12 := mul_le_mul_of_nonneg_right hV
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (n:=53) hv)))
  have h13 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by decide : 54 ≤ 60)) hR0
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h₃,h5,h8]
  · linarith only [h₁,hj0,mul_nonneg (by linarith : 0 ≤ j+3)
      (zero_le_one.trans (one_le_pow₀ (n:=16) hv))]
  · linarith only [h₂,h9,h10]
  · linarith only [h₃,h6,h7]
  · linarith only [h₄,h11,h12,h13,
      one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (n:=53) hv)]

theorem carry_scale : ∀ᶠ p : ℕ in atTop, ∀ k ≤ p, CarryScale p k := by
  filter_upwards [eventually_ge_atTop 2, sc_large (by decide : 1 ≤ 4) 1000,
    sc_absorb (by decide : 800 < 900) 4 60, score_scale, price_cap]
    with p hp h4 h60 hs hprice k hk
  have ho : 1 ≤ p := by omega
  have hv : 100 ≤ vbase p :=
    (show (100:ℝ) ≤ 1000 by norm_num).trans (h4.trans (sc_mono ho (by decide : 4 ≤ 800)))
  have hN : (nloc p:ℝ) ≤ vbase p := sc_mono ho (by decide : 220 ≤ 800)
  have haux {j : ℕ} (hj : j ≤ nloc p) :=
    misc_bounds hv (r_one p k) ((Nat.cast_le.mpr hj).trans hN) (Nat.cast_nonneg _)
  have ht : (t p:ℝ) ≤ sc p 4 := sc_mono ho (by decide : 3 ≤ 4)
  have hcash := cash_aux (Nat.cast_nonneg _) ht h4 (d_one p k)
  refine ⟨hv,hN,hcash.1,?_,hcash.2,fun hj => (haux hj).1,
    fun hj => (haux hj).2.1, fun hj => (haux hj).2.2.1,fun hj => (haux hj).2.2.2.1,?_,hprice⟩
  · rw [sigma, mul_one_div, div_le_div_iff₀ (by norm_num) (by have := sc_pos p 150; positivity)]
    have hE := (hs k hk).energy_le.trans (sc_mono ho (by decide : 8 ≤ 150))
    have hm := mul_le_mul_of_nonneg_right hE (sc_pos p 150).le
    have hpw : sc p 150 ^ 2 ≤ (nloc p:ℝ) :=
      sc_pow_le ho (by decide : 150 < 220) hp
    linarith only [hm,hpw,sc_pos p 150,sq_nonneg (sc p 150)]
  · have hN' := (haux (j:=nloc p) le_rfl).2.2.2.2
    have h₆₀ := mul_le_mul_of_nonneg_left h60 (r_pos p k).le
    unfold allShift unitShift shiftPre carryTwo lawCost
    push_cast
    change 4 * vbase p ^ 60 ≤ sc p 900 at h60
    unfold vbase at *
    linarith only [hN',h₆₀]

end R3.Params

end

/-!
Concatenating two weighted tuples in Sections 1 and 11 of Hexagon 2612.02598v2.
The old leaf weights and the cross weights have separate roles in the argument.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {a b k p : ℕ} {V : Type}

def joinWeights (X : Fin a → Fin a → V → V → ℝ)
    (Z : Fin b → Fin b → V → V → ℝ) (Y : Fin a → Fin b → V → V → ℝ) :
    Fin (a+b) → Fin (a+b) → V → V → ℝ :=
  Fin.append (fun i => Fin.append (X i) (Y i))
    (fun j => Fin.append (fun i y x => Y i j x y) (Z j))

def crossProd (Y : Fin a → Fin b → V → V → ℝ) (x : Fin a → V) (z : Fin b → V) :=
  ∏ i, ∏ j, Y i j (x i) (z j)

private theorem join_lt (i j : Fin a) (b : ℕ) :
    Fin.castAdd b i < Fin.castAdd b j ↔ i < j := Iff.rfl

private theorem left_lt_right (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j := by
  change i.val < a + j.val
  omega

theorem pairProd_join (X : Fin a → Fin a → V → V → ℝ)
    (Z : Fin b → Fin b → V → V → ℝ) (Y : Fin a → Fin b → V → V → ℝ)
    (x : Fin a → V) (z : Fin b → V) :
    pairProd (joinWeights X Z Y) (Fin.append x z) =
      pairProd X x * pairProd Z z * crossProd Y x z := by
  have hnot (i : Fin a) (j : Fin b) : ¬ Fin.natAdd a j < Fin.castAdd b i :=
    (left_lt_right i j).not_gt
  simp only [pairProd, crossProd, Finset.prod_filter, joinWeights, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, join_lt, Fin.natAdd_lt_natAdd_iff,
    left_lt_right, hnot, ite_true, ite_false, Finset.prod_const_one, Finset.prod_mul_distrib]
  ring

theorem pairProd_nonneg {W : Fin a → Fin a → V → V → ℝ}
    (hn : ∀ i j, i < j → ∀ v w, 0 ≤ W i j v w) (x : Fin a → V) :
    0 ≤ pairProd W x :=
  prod_nonneg fun i _ => prod_nonneg fun j h => hn i j (mem_filter.mp h).2 _ _

theorem crossProd_nonneg {Y : Fin a → Fin b → V → V → ℝ}
    (hn : ∀ i j v w, 0 ≤ Y i j v w) (x : Fin a → V) (z : Fin b → V) :
    0 ≤ crossProd Y x z :=
  prod_nonneg fun i _ => prod_nonneg fun j _ => hn i j _ _

theorem pairProd_cap {W : Fin a → Fin a → V → V → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hn : ∀ i j, i < j → ∀ v w, 0 ≤ W i j v w)
    (hc : ∀ i j, i < j → ∀ v w, W i j v w ≤ Real.exp Λ)
    (x : Fin a → V) :
    pairProd W x ≤ Real.exp ((a:ℝ)^2 * Λ) := by
  have h1 := Real.one_le_exp_iff.mpr hΛ
  unfold pairProd
  simp only [prod_filter]
  calc
    _ ≤ ∏ _i : Fin a, ∏ _j : Fin a, Real.exp Λ := by
      refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => ?_) ?_
      · split
        · exact hn _ _ (by assumption) _ _
        exact zero_le_one
      intro i _
      refine prod_le_prod₀ ?_ ?_
      · intro j _
        split
        · exact hn _ _ (by assumption) _ _
        exact zero_le_one
      intro j _
      split
      · exact hc _ _ (by assumption) _ _
      exact h1
    _ = _ := by
      rw [Fin.prod_const, Fin.prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring

theorem clique_append {c : Finset V → Bool} {E F : V → V → Prop} (he : PairOK E)
    (hsub : ∀ v w, F v w → E v w) {x : Fin a → V} {z : Fin b → V}
    (hx : Clique c true F x) (hz : Clique c true E z)
    (hh : ∀ i j, E (x i) (z j))
    (hxx : ∀ i j l, i ≠ j → c {x i,x j,z l} = true)
    (hzz : ∀ i j l, i ≠ j → c {z i,z j,x l} = true) :
    Clique c true E (Fin.append x z) := by
  have cross (i j) : x i ≠ z j := by
    intro h
    have h' := hh i j
    rw [h] at h'
    exact he.1 _ h'
  refine ⟨Fin.append_injective_iff.mpr ⟨hx.1,hz.1,cross⟩,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      intro h <;> simp only [Fin.append_left, Fin.append_right]
    · exact hsub _ _ (hx.2.1 _ _ (fun e => h (congrArg _ e)))
    · exact hh _ _
    · exact he.2 _ _ (hh _ _)
    exact hz.2.1 _ _ (fun e => h (congrArg _ e))
  intro i j l
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases l using Fin.addCases <;>
    intro hij hil hjl <;> simp only [Fin.append_left, Fin.append_right]
  · exact hx.2.2 _ _ _ (fun e => hij (congrArg _ e))
      (fun e => hil (congrArg _ e)) (fun e => hjl (congrArg _ e))
  · exact hxx _ _ _ (fun e => hij (congrArg _ e))
  · rw [pair_comm (z _) (x _)]
    exact hxx _ _ _ (fun e => hil (congrArg _ e))
  · rw [insert_comm, pair_comm (x _) (z _)]
    exact hzz _ _ _ (fun e => hjl (congrArg _ e))
  · rw [insert_comm, pair_comm (z _) (x _)]
    exact hxx _ _ _ (fun e => hjl (congrArg _ e))
  · rw [pair_comm (x _) (z _)]
    exact hzz _ _ _ (fun e => hil (congrArg _ e))
  · exact hzz _ _ _ (fun e => hij (congrArg _ e))
  exact hz.2.2 _ _ _ (fun e => hij (congrArg _ e))
    (fun e => hil (congrArg _ e)) (fun e => hjl (congrArg _ e))

variable [Fintype V]

theorem Prob.avg_join (ξ : Fin a → Prob V) (ρ : Fin b → Prob V)
    (f : (Fin (a+b) → V) → ℝ) :
    (Prob.pi (Fin.append ξ ρ)).avg f =
    (Prob.pi ξ).avg (fun x => (Prob.pi ρ).avg (fun z => f (Fin.append x z))) := by
  symm
  rw [← Prob.avg_prod (Prob.pi ξ) (Prob.pi ρ) (fun p => f (Fin.append p.1 p.2))]
  apply Fintype.sum_equiv (Fin.appendEquiv a b)
  rintro ⟨x,z⟩
  change (Prob.pi ξ).w x * (Prob.pi ρ).w z * f (Fin.append x z) =
    (Prob.pi (Fin.append ξ ρ)).w (Fin.append x z) * f (Fin.append x z)
  simp only [Prob.pi, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem join_weight_ok {d : ℝ} {ξ : Fin a → Prob V} {ρ : Fin b → Prob V}
    {X : Fin a → Fin a → V → V → ℝ} {Z : Fin b → Fin b → V → V → ℝ}
    {Y : Fin a → Fin b → V → V → ℝ}
    (hx : ∀ i j, i < j → Weight p d (ξ i) (ξ j) (X i j))
    (hz : ∀ i j, i < j → Weight p d (ρ i) (ρ j) (Z i j))
    (hy : ∀ i j, Weight p d (ξ i) (ρ j) (Y i j)) :
    ∀ i j, i < j →
      Weight p d (Fin.append ξ ρ i) (Fin.append ξ ρ j) (joinWeights X Z Y i j) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [joinWeights, Fin.append_left, Fin.append_right,
      join_lt, Fin.natAdd_lt_natAdd_iff]
  · exact hx _ _
  · exact fun _ => hy _ _
  · exact fun h => ((left_lt_right _ _).not_gt h).elim
  exact hz _ _

theorem rare_size {k a : ℕ} {c : Finset V → Bool} {E : V → V → Prop}
    {π : Prob V} (h : Rare p c k π E) (ha : 2^k = a) (ξ : Fin a → Prob V)
    (hξ : ∀ i, (ξ i).dom (rCost p k) π) (W : Fin a → Fin a → V → V → ℝ)
    (hW : ∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) :
    (Prob.pi ξ).avg (fun x => if Clique c true E x then pairProd W x else 0) ≤
      Real.exp (-(dCost p k)) := by
  subst a
  exact h ξ hξ W hW

theorem rare_join {k : ℕ} {c : Finset V → Bool} {E : V → V → Prop}
    {π : Prob V} (h : Rare p c (k+1) π E) (ha : 2^k = a)
    {ξ ρ : Fin a → Prob V}
    (hξ : ∀ i, (ξ i).dom (rCost p (k+1)) π)
    (hρ : ∀ i, (ρ i).dom (rCost p (k+1)) π)
    {X Z Y : Fin a → Fin a → V → V → ℝ}
    (hx : ∀ i j, i < j → Weight p (dCost p (k+1)) (ξ i) (ξ j) (X i j))
    (hz : ∀ i j, i < j → Weight p (dCost p (k+1)) (ρ i) (ρ j) (Z i j))
    (hy : ∀ i j, Weight p (dCost p (k+1)) (ξ i) (ρ j) (Y i j)) :
    (Prob.pi ξ).avg (fun x => (Prob.pi ρ).avg (fun z =>
      if Clique c true E (Fin.append x z) then pairProd X x * pairProd Z z * crossProd Y x z
      else 0)) ≤ Real.exp (-(dCost p (k+1))) := by
  have ha' : 2^(k+1) = a+a := by rw [pow_succ, ha, mul_two]
  have hd (i) : (Fin.append ξ ρ i).dom (rCost p (k+1)) π := by
    cases i using Fin.addCases
    · rw [Fin.append_left]; exact hξ _
    rw [Fin.append_right]; exact hρ _
  have h' := rare_size h ha' (Fin.append ξ ρ) hd (joinWeights X Z Y) (join_weight_ok hx hz hy)
  rw [Prob.avg_join] at h'
  simp only [pairProd_join] at h'
  exact h'

end R3

end

/-! Products, scores and copying data in Sections 8 to 11. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
namespace Pressure

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [Nonempty V] {A : OptProblem I V}

def target (A : OptProblem I V) (future : Finset I) (hard : (I → V) → Prop)
    (π : I → Prob V) (α : I → ℝ) (L : Finset I → ℝ) : OptProblem I V :=
  { A with future := future, hard := hard, π := π, α := α, L := L, ω := 0, targets := ∅ }

def uncharged (A : OptProblem I V) (B : OptProblem J V) (m : J → I) :=
  B.edges \ Copies.retained m A.edges

def graph (Z : OptResult A) (m : J → I) (extra : Fac J V) : Fac J V :=
  fun e => if e ∈ Copies.retained m A.edges then relabelFac m Z.K e else extra e

def score (Z : OptResult A) (D : ℝ) (m : J → I) (x : J → V) : ℝ :=
  (∑ e ∈ Copies.retained m A.edges, relabelFac m Z.d e x) +
    ∑ f ∈ Copies.retained m A.faces, Real.log (relabelFac m (Z.F D) f x)

def reps (Z : OptResult A) (D : ℝ) (m : J → I) (x : I → V) : ℝ :=
  (∑ e ∈ A.edges, Copies.mult m e * Z.d e x) +
    ∑ f ∈ A.faces, Copies.mult m f * Real.log (Z.F D f x)

def product (Z : OptResult A) (D : ℝ) (x : I → V) : ℝ :=
  mulF Z.K A.edges x * mulF (Z.F D) A.faces x

def localOK (Z : OptResult A) (D J₀ : ℝ) (S : Finset I) (x : I → V) : Prop :=
  0 < Z.Q.within S x ∧
  (S ∈ A.edges → 0 < Z.K S x ∧ 0 < Z.Mdagger S x ∧ -J₀ ≤ Z.d S x) ∧
  (S ∈ A.faces → 0 < Z.F D S x ∧ -J₀ ≤ Real.log (Z.F D S x))

def certified (Z : OptResult A) (D J₀ : ℝ) (m : J → I) (x : I → V) : Prop :=
  ∀ S : Finset I, S.card ≤ 3 → A.allowed S →
    S ⊆ univ.image m → localOK Z D J₀ S x

def profile (Z : OptResult A) (D J₀ A₀ H : ℝ) (m : J → I) (x : I → V) : Prop :=
  certified Z D J₀ m x ∧ |reps Z D m x - (Z.E-A₀)| ≤ H

def weight (Z : OptResult A) (D : ℝ) (B : OptProblem J V) (m : J → I)
    (extra : Fac J V) (event : (J → V) → Prop) (x : J → V) : ℝ :=
  if event x then mulF (graph Z m extra) B.edges x *
    mulF (relabelFac m (Z.F D)) (Copies.retained m A.faces) x else 0

structure Move (Z : OptResult A) (B : OptProblem J V) (m : J → I) : Prop where
  good : (∃ x, 0 < B.prior.w x ∧ B.hard x) → B.Good
  beta : B.β = A.β
  pairs : Copies.retained m A.edges ⊆ B.edges
  cheaper : ∀ e ∈ Copies.retained m A.edges, B.c e ≤ A.c (e.image m)
  change : ∀ e ∈ Copies.retained m A.edges,
    (A.c (e.image m)-B.c e) * (A.L (e.image m)+2) ≤ 1
  caps : ∀ e ∈ Copies.retained m A.edges, A.L (e.image m) ≤ B.L e
  grow : ∀ j, A.b (m j) ≤ B.b j
  dom : ∀ j, ∃ r : ℝ, 0 ≤ r ∧ (B.π j).dom r (Z.ν (m j)) ∧ A.α (m j)*r ≤ 1
  small : ∀ i, A.α i * Real.log (1/A.γ) ≤ A.β

structure Extra (A : OptProblem I V) (B : OptProblem J V) (m : J → I)
    (K M : Fac J V) (u : Finset J → ℝ) : Prop where
  ok : ∀ e ∈ uncharged A B m, Depends e (M e) ∧
    (∀ x, 0 ≤ M e x ∧ M e x ≤ Real.exp (B.L e)) ∧ Price B.π e (B.c e) B.b (M e)
  cost : ∀ e ∈ uncharged A B m, ∀ x, 0 < K e x →
    0 < M e x ∧ B.β * Real.log (K e x) - B.c e * Real.log (M e x) ≤ u e

structure Ready (Z : OptResult A) (D : ℝ) (B : OptProblem J V) (m : J → I)
    (K : Fac J V) (event : (J → V) → Prop) (H a L : ℝ) : Prop where
  cap : BoundedFac (graph Z m K) B.edges L
  cap_nn : 0 ≤ L
  norm : B.prior.avg (mulF (graph Z m K) B.edges) ≤ 2
  tiny : B.η * (B.edges.card:ℝ) * L ≤ 1
  mass : Real.exp (-a) ≤ B.prior.avg (weight Z D B m K event)
  data : ∀ x, 0 < B.prior.w x → 0 < weight Z D B m K event x →
    B.hard x ∧ (∀ e ∈ Copies.retained m A.edges, 0 < relabelFac m Z.Mdagger e x) ∧
    score Z D m x ≤ H

end Pressure
end R3

end

/-!
The log-density bookkeeping of Section 13. A copy is evaluated relative
to its own reference. On a return the saved age is used only for the
local future, not for an old label pointing to an older remote site.
-/

noncomputable section
open scoped Classical
open Filter
namespace R3.Params

variable {p k i j l : ℕ} {a b d : ℝ}
variable {V : Type} [Fintype V] {μ ν π ξ : Prob V}

/-- Change the upper bound on an existing domination. -/
lemma dom_raise (h : μ.dom a ν) (hab : a ≤ b) : μ.dom b ν :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) (ν.nn x))

lemma dom_self (P : Prob V) {a : ℝ} (ha : 0 ≤ a) : P.dom a P :=
  fun x => le_mul_of_one_le_left (P.nn x) (Real.one_le_exp ha)

lemma dom_chain (h : μ.dom a ν) (g : ν.dom b π) : μ.dom (a+b) π := by
  intro x
  rw [Real.exp_add, mul_assoc]
  exact (h x).trans <| mul_le_mul_of_nonneg_left (g x) (Real.exp_pos _).le

lemma dom_via (h : μ.dom a ν) (g : ν.dom b π) (hab : a+b ≤ d) : μ.dom d π :=
  dom_raise (dom_chain h g) hab

lemma dom_support (h : μ.dom a ν) {x : V} (hx : μ.w x ≠ 0) : ν.w x ≠ 0 := by
  intro he
  have H := h x
  rw [he, mul_zero] at H
  exact hx (le_antisymm H (μ.nn x))

lemma dom_keep {S : V → Prop} (h : μ.dom a ν) (hg : ∀ x, ν.w x ≠ 0 → S x) :
    ∀ x, μ.w x ≠ 0 → S x := fun x hx => hg x (dom_support h hx)

lemma dom_double (h : ∀ x, μ.w x ≤ 2 * ν.w x) : μ.dom 1 ν := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (ν.nn x))

lemma carryPre_one (p : ℕ) : 1 ≤ carryPre p := one_le_pow₀ (v_one p)
lemma carryMid_one (p : ℕ) : 1 ≤ carryMid p := one_le_pow₀ (v_one p)
lemma carryOne_one (p k : ℕ) : 1 ≤ carryOne p k :=
  one_le_mul_of_one_le_of_one_le (r_one p k) (one_le_pow₀ (v_one p))
lemma carryTwo_one (p k : ℕ) : 1 ≤ carryTwo p k :=
  one_le_mul_of_one_le_of_one_le (r_one p k) (one_le_pow₀ (v_one p))
lemma shiftMid_one (p : ℕ) : 1 ≤ shiftMid p := one_le_pow₀ (v_one p)
lemma shiftPost_one (p k : ℕ) : 1 ≤ shiftPost p k :=
  one_le_mul_of_one_le_of_one_le (r_one p k) (one_le_pow₀ (v_one p))
lemma shiftPre_one (p k : ℕ) : 1 ≤ shiftPre p k :=
  one_le_mul_of_one_le_of_one_le (r_one p k) (one_le_pow₀ (v_one p))

lemma carryPre_mid (p : ℕ) : carryPre p ≤ carryMid p :=
  pow_le_pow_right₀ (v_one p) (by decide : 16 ≤ 24)
lemma carryMid_one_le (p k : ℕ) : carryMid p ≤ carryOne p k :=
  (pow_le_pow_right₀ (v_one p) (by decide : 24 ≤ 32)).trans
    (le_mul_of_one_le_left (pow_nonneg (v_pos p).le 32) (r_one p k))
lemma carryOne_two (p k : ℕ) : carryOne p k ≤ carryTwo p k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (v_one p) (by decide : 32 ≤ 52)) (r_pos p k).le
lemma carryPre_one_le (p k : ℕ) : carryPre p ≤ carryOne p k :=
  (carryPre_mid p).trans (carryMid_one_le p k)
lemma carryMid_two (p k : ℕ) : carryMid p ≤ carryTwo p k :=
  (carryMid_one_le p k).trans (carryOne_two p k)
lemma shiftMid_post (p k : ℕ) : shiftMid p ≤ shiftPost p k :=
  (pow_le_pow_right₀ (v_one p) (by decide : 18 ≤ 26)).trans
    (le_mul_of_one_le_left (pow_nonneg (v_pos p).le 26) (r_one p k))
lemma shiftPost_pre (p k : ℕ) : shiftPost p k ≤ shiftPre p k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (v_one p) (by decide : 26 ≤ 38)) (r_pos p k).le
lemma shiftMid_pre (p k : ℕ) : shiftMid p ≤ shiftPre p k :=
  (shiftMid_post p k).trans (shiftPost_pre p k)
lemma r_le_shift (p k : ℕ) : rCost p k ≤ shiftPre p k :=
  le_mul_of_one_le_right (r_pos p k).le (one_le_pow₀ (v_one p))

lemma unitShift_nn (p k : ℕ) : 0 ≤ unitShift p k := by
  unfold unitShift
  linarith only [shiftPre_one p k,carryTwo_one p k]

lemma all_mono (p k : ℕ) (h : i ≤ j) : allShift p k i ≤ allShift p k j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) (unitShift_nn p k)

lemma all_next (p k j : ℕ) : allShift p k (j+1) = allShift p k j + unitShift p k := by
  simp only [allShift, Nat.cast_add, Nat.cast_one]
  ring

lemma old_next (p k j : ℕ) (kind : Kind) :
    carryPre p + oldShift p k kind j ≤ oldShift p k kind (j+1) := by
  cases kind <;> simp only [oldShift, Nat.cast_add, Nat.cast_one]
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · linarith only [carryPre_one_le p k]

lemma old_mono (p k : ℕ) (kind : Kind) (h : i ≤ j) :
    oldShift p k kind i ≤ oldShift p k kind j := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    exact ih.trans ((le_add_of_nonneg_left (zero_le_one.trans (carryPre_one p))).trans
      (old_next p k j kind))

lemma hot_next (p k j : ℕ) :
    hotShift p k (j+1) = shiftMid p + carryMid p + hotShift p k j := by
  simp only [hotShift, Nat.cast_add, Nat.cast_one]
  ring

lemma old_copy {kind : Kind} (h : μ.dom (carryPre p) ν)
    (g : ν.dom (oldShift p k kind j) π) : μ.dom (oldShift p k kind (j+1)) π :=
  dom_via h g (old_next p k j kind)

lemma old_fresh (j : ℕ) (h : μ.dom (carryPre p) ξ) (g : ξ.dom (rCost p k + 1) π) :
    μ.dom (oldShift p k .fresh j) π := by
  apply dom_via h g
  unfold oldShift
  linarith only [mul_nonneg (Nat.cast_nonneg j) (zero_le_one.trans (carryPre_one p)),
    carryPre_one p]

lemma old_first (k j : ℕ) (h : μ.dom (carryPre p) ξ) (g : ξ.dom 1 π) :
    μ.dom (oldShift p k .first j) π := by
  apply dom_via h g
  unfold oldShift
  linarith only [mul_nonneg (Nat.cast_nonneg j) (zero_le_one.trans (carryPre_one p)),
    carryPre_one p]

lemma old_joint (j : ℕ) (h : μ.dom (carryOne p k + rCost p k + 2) π) :
    μ.dom (oldShift p k .joint j) π := by
  apply dom_raise h
  unfold oldShift
  linarith only [mul_nonneg (Nat.cast_nonneg j) (zero_le_one.trans (carryOne_one p k)),
    carryOne_one p k]

lemma hot_copy (h : μ.dom (carryMid p) ν) (g : ν.dom (hotShift p k j) π) :
    μ.dom (hotShift p k (j+1)) π := by
  apply dom_via h g
  rw [hot_next]
  linarith only [shiftMid_one p]

lemma hot_birth (j : ℕ) (h : μ.dom (carryMid p) ξ) (g : ξ.dom (rCost p k + 1) π) :
    μ.dom (hotShift p k j) π := by
  apply dom_via h g
  unfold hotShift
  linarith only [mul_nonneg (Nat.cast_nonneg j)
    (add_nonneg (zero_le_one.trans (shiftMid_one p)) (zero_le_one.trans (carryMid_one p))),
    shiftMid_one p, carryMid_one p]

lemma hot_return (h : μ.dom (carryMid p) ξ) (g : ξ.dom (shiftMid p) ν)
    (ho : ν.dom (hotShift p k j) π) : μ.dom (hotShift p k (j+1)) π := by
  apply dom_via (dom_chain h g) ho
  rw [hot_next]
  linarith

lemma global_move (h : μ.dom (unitShift p k) ν) (g : ν.dom (allShift p k j) π) :
    μ.dom (allShift p k (j+1)) π :=
  dom_via h g (by rw [all_next, add_comm])

lemma global_return (h : μ.dom (carryTwo p k) ξ) (g : ξ.dom (shiftPre p k) ν)
    (ho : ν.dom (allShift p k j) π) : μ.dom (allShift p k (j+1)) π := by
  apply global_move _ ho
  apply dom_via h g
  unfold unitShift
  linarith only [carryTwo_one p k, shiftPre_one p k]

lemma global_birth (h : μ.dom (carryMid p) ξ) (g : ξ.dom (rCost p k+1) ν)
    (hpost : ν.dom (carryTwo p k) π) : μ.dom (unitShift p k) π := by
  apply dom_via (dom_chain h g) hpost
  unfold unitShift
  linarith only [carryMid_two p k, r_le_shift p k, carryTwo_one p k, shiftPre_one p k]

lemma CarryScale.old_le (s : CarryScale p k) (h : j ≤ nloc p) (kind : Kind) :
    oldShift p k kind j + 10 ≤ shiftPre p k := by
  cases kind with
  | fresh => exact (s.fresh h).trans (shiftPost_pre p k)
  | first => exact (s.first h).trans (shiftMid_pre p k)
  | joint => exact s.joint h

lemma CarryScale.old_global (s : CarryScale p k) (hj : j ≤ nloc p) (hi : i ≤ nloc p)
    {kind : Kind} (h : μ.dom (oldShift p k kind j) ν) (g : ν.dom (allShift p k i) π) :
    μ.dom (allShift p k (nloc p+1)) π := by
  apply dom_via h g
  rw [all_next]
  unfold unitShift
  linarith only [s.old_le hj kind, all_mono p k hi, shiftPre_one p k, carryTwo_one p k]

lemma CarryScale.output (s : CarryScale p k) (hj : j ≤ nloc p+4)
    (h : μ.dom (carryTwo p k + 1) ν) (g : ν.dom (allShift p k j) π) :
    μ.dom (lawCost p k) π := by
  apply dom_via h g
  have hs := (all_mono p k (Nat.succ_le_succ hj)).trans s.all
  rw [all_next p k j] at hs
  unfold unitShift at hs
  linarith only [hs, shiftPre_one p k, carryTwo_one p k]

lemma old_price {a b : ℝ} (h : a ≤ priceBound p i j)
    (h' : b ≤ a + stepCost p) : b ≤ priceBound p (i+1) j :=
  price_action h h (by simpa using h')

lemma old_price_copy {a : ℝ} (h : a ≤ priceBound p i j) (hi : i ≤ k) (hj : j ≤ l) :
    a ≤ priceBound p k l := h.trans (price_mono p hi hj)


lemma global_copy (h : μ.dom (carryTwo p k) ν) (g : ν.dom (allShift p k j) π) :
    μ.dom (allShift p k (j+1)) π := by
  apply global_move _ g
  apply dom_raise h
  unfold unitShift
  linarith only [carryTwo_one p k, shiftPre_one p k]

lemma old_first_bound (j : ℕ) (h : μ.dom (1 + carryPre p) ξ) :
    μ.dom (oldShift p k .first j) ξ := by
  apply dom_raise h
  unfold oldShift
  linarith only [mul_nonneg (Nat.cast_nonneg j) (zero_le_one.trans (carryPre_one p)),
    carryPre_one p]

lemma old_joint_bound (j : ℕ) (h : μ.dom (rCost p k + 2 + carryOne p k) ξ) :
    μ.dom (oldShift p k .joint j) ξ :=
  old_joint j (dom_raise h (by linarith))

lemma old_fresh_bound (j : ℕ) (h : μ.dom (rCost p k + 1 + carryPre p) ξ) :
    μ.dom (oldShift p k .fresh j) ξ := by
  apply dom_raise h
  unfold oldShift
  linarith only [mul_nonneg (Nat.cast_nonneg j) (zero_le_one.trans (carryPre_one p)),
    carryPre_one p]

lemma CarryScale.first_future (s : CarryScale p k) (hi : i ≤ nloc p)
    (h : μ.dom (carryTwo p k) ξ) (g : ξ.dom (oldShift p k .fresh i) ν)
    (ho : ν.dom (allShift p k j) π) : μ.dom (allShift p k (j+1)) π :=
  global_return h (dom_raise g (by linarith only [s.old_le hi .fresh])) ho

lemma CarryScale.first_hot (s : CarryScale p k) (hi : i ≤ nloc p)
    (h : μ.dom (carryMid p) ξ) (g : ξ.dom (oldShift p k .first i) ν)
    (ho : ν.dom (hotShift p k j) π) : μ.dom (hotShift p k (j+1)) π :=
  hot_return h (dom_raise g (by linarith only [s.first hi])) ho

lemma CarryScale.joint_future (s : CarryScale p k) (hi : i ≤ nloc p)
    (h : μ.dom (carryTwo p k) ξ) {kind : Kind} (g : ξ.dom (oldShift p k kind i) ν)
    (ho : ν.dom (allShift p k j) π) : μ.dom (allShift p k (j+1)) π :=
  global_return h (dom_raise g (by linarith only [s.old_le hi kind])) ho

lemma CarryScale.p_pos (s : CarryScale p k) : 1 ≤ p := by
  by_contra! h
  have hz : p = 0 := by omega
  have hl := s.large
  rw [hz, vbase, sc_eq] at hl
  norm_num at hl

lemma CarryScale.alpha_ok (s : CarryScale p k) :
    0 < alphaTwo p k ∧ alphaTwo p k ≤ alphaOne p k ∧ alphaOne p k ≤ alphaMid p ∧
    alphaMid p ≤ alphaPre p ∧ alphaPre p ≤ alphaZero p ∧
    alphaZero p ≤ alphaPacket p ∧ alphaPacket p < beta p / 2 := by
  refine ⟨?_, alpha_order s.p_pos s.large k⟩
  have := v_pos p
  have := r_pos p k
  unfold alphaTwo
  positivity

lemma CarryScale.price_left (s : CarryScale p k) :
    10 * sc p 700 ≤ vbase p ^ 2 := by
  have h : sc p 700 ≤ vbase p := sc_mono s.p_pos (by decide : 700 ≤ 800)
  nlinarith only [s.large, h]

lemma carry_eq (p k : ℕ) :
    carryPre p * alphaPre p = vbase p ^ 2 ∧
    carryMid p * alphaMid p = vbase p ^ 2 ∧
    carryOne p k * alphaOne p k = vbase p ^ 2 ∧
    carryTwo p k * alphaTwo p k = vbase p ^ 2 := by
  have hv := v_pos p
  have hr := r_pos p k
  unfold carryPre carryMid carryOne carryTwo alphaPre alphaMid alphaOne alphaTwo
  exact ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩

lemma CarryScale.charges (s : CarryScale p k) :
    10 * (sc p 700 / alphaPre p) ≤ carryPre p ∧
    10 * (sc p 700 / alphaMid p) ≤ carryMid p ∧
    10 * (sc p 700 / alphaOne p k) ≤ carryOne p k ∧
    10 * (sc p 700 / alphaTwo p k) ≤ carryTwo p k := by
  obtain ⟨ha,hb,hc,hd,_⟩ := s.alpha_ok
  obtain ⟨a,b,c,d⟩ := carry_eq p k
  have H {x y : ℝ} (hx : 0 < x) (h : y*x = vbase p ^ 2) :
      10 * (sc p 700 / x) ≤ y := by
    rw [← mul_div_assoc, div_le_iff₀ hx, h]
    exact s.price_left
  exact ⟨H (((ha.trans_le hb).trans_le hc).trans_le hd) a, H ((ha.trans_le hb).trans_le hc) b,
    H (ha.trans_le hb) c, H ha d⟩

lemma dom_ten {x y : ℝ} (h : μ.dom a ν) (hx : 0 < x) (hxy : x ≤ y)
    (ha : a ≤ sc p 700 / y) (hprice : 10 * (sc p 700 / x) ≤ b) :
    μ.dom (b/10) ν := by
  apply dom_raise h
  exact ha.trans ((div_le_div_of_nonneg_left (sc_pos p 700).le hx hxy).trans (by linarith))

lemma dom_cost {a b d : ℝ} (h : μ.dom a ν) (g : ν.dom b π)
    (ha : a ≤ d/10) (hb : b ≤ d/10) (hd : 0 ≤ d) : μ.dom d π :=
  dom_via h g (by linarith)

lemma CarryScale.special (s : CarryScale p k) :
    alphaMid p * shiftMid p ≤ (sc p 710)⁻¹ ∧
    alphaOne p k * shiftPost p k ≤ (sc p 710)⁻¹ ∧
    alphaTwo p k * shiftPre p k ≤ (sc p 710)⁻¹ := by
  have hv := v_pos p
  have hr := r_pos p k
  have h : sc p 710 ≤ vbase p := sc_mono s.p_pos (by decide : 710 ≤ 800)
  have h4 : sc p 710 ≤ vbase p ^ 4 :=
    h.trans (by simpa using pow_le_pow_right₀ (v_one p) (by decide : 1 ≤ 4))
  have h12 := h4.trans (pow_le_pow_right₀ (v_one p) (by decide : 4 ≤ 12))
  have h₁ : alphaMid p * shiftMid p = 1 / vbase p ^ 4 := by
    unfold alphaMid shiftMid
    field_simp
  have h₂ : alphaOne p k * shiftPost p k = 1 / vbase p ^ 4 := by
    unfold alphaOne shiftPost
    field_simp
  have h₃ : alphaTwo p k * shiftPre p k = 1 / vbase p ^ 12 := by
    unfold alphaTwo shiftPre
    field_simp
  rw [h₁,h₂,h₃,← one_div]
  exact ⟨one_div_le_one_div_of_le (sc_pos _ _) h4, one_div_le_one_div_of_le (sc_pos _ _) h4,
    one_div_le_one_div_of_le (sc_pos _ _) h12⟩

lemma CarryScale.first_small (s : CarryScale p k) (hj : j ≤ nloc p) :
    alphaMid p * (oldShift p k .first j + 10) ≤ (sc p 710)⁻¹ := by
  have hp := (s.alpha_ok.1.trans_le s.alpha_ok.2.1).trans_le s.alpha_ok.2.2.1
  exact (mul_le_mul_of_nonneg_left (s.first hj) hp.le).trans s.special.1

lemma CarryScale.joint_small (s : CarryScale p k) (hj : j ≤ nloc p) :
    alphaTwo p k * (oldShift p k .joint j + 10) ≤ (sc p 710)⁻¹ :=
  (mul_le_mul_of_nonneg_left (s.joint hj) s.alpha_ok.1.le).trans s.special.2.2

lemma bump_scale : ∀ᶠ p : ℕ in atTop, 10 * sc p 220 ≤ stepCost p :=
  sc_absorb_one (by decide : 220 < 230) 10

end R3.Params

end

/-!
Local data for one level in the split. A port exposes just the demands on
its endpoint. A message records the other demands of the adjacent site,
without recursively storing their fillings. This permits the use of the
one-step argument in R3.Close for the construction of Section 12.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params

variable {V : Type} [Fintype V] {p k q n a : ℕ}

structure Input (V : Type) [Fintype V] (p k q : ℕ) where
  c : Finset V → Bool
  π : Prob V
  E : Fin q → V → V → Prop
  valid : ∀ j, PairOK (E j)
  rare : ∀ j, Rare p c (k+1) π (E j)
  blue : Avoid c false (2^p)
  hk : 1 ≤ k
  small : k < p
  pos : 1 ≤ q
  bound : q ≤ (2^p)^p
  scale : CarryScale p k

def Goal (G : Input V p k q) : Prop :=
  ∃ (μ : Prob V) (B : Fin q → Fin (2^p) → V → V → Prop),
    (∀ j l, PairOK (B j l)) ∧ (∀ j l, Rare p G.c k μ (B j l)) ∧
    (∀ ν : Prob V, ν.dom (rCost p k) μ → ν.dom (rCost p (k+1)) G.π) ∧
    ∀ ν : Prob V, ν.dom (rCost p k) μ → ∀ j,
      ν.pairMass (fun x y => G.E j x y ∧ ¬ ∃ l, B j l x y) ≤ (sc p 3)⁻¹

abbrev Idx (p k q : ℕ) := Pos q (2^p) (2^k)
abbrev Slot (p k q : ℕ) := Tag q (2^p) (2^k)
abbrev Label (p q : ℕ) := Role q (2^p)
abbrev Summary (V : Type) [Fintype V] (p q : ℕ) := Port V q (2^p)

structure Frame (V : Type) [Fintype V] (p k q : ℕ) where
  A : Finset (Label p q)
  C : Finset (Label p q)
  port : Slot p k q → Summary V p q

namespace Frame
variable (f : Frame V p k q)
def gate : Gate q (2^p) (2^k) V := fun i => (f.port i).screen
def need : Set (Summary V p q) := {h | ∃ i, i.1 ∈ f.A ∧ f.port i = h}
def except (i : Slot p k q) : Set (Summary V p q) :=
  {h | ∃ j, j.1 ∈ f.A ∧ j ≠ i ∧ f.port j = h}
def hot : Prop := ∃ i, i.1 ∈ f.A ∧ (f.port i).kind = .fresh
def rate (y : Idx p k q) : ℝ :=
  if y ∈ future (2^k) f.A then
    if f.hot then alphaMid p else alphaTwo p k
  else alphaPre p
def localHard (G : Input V p k q) :=
  hard G.c G.E f.A f.C f.gate

def InRange (G : Input V p k q) (j : ℕ) (i : Idx p k q) (μ : Prob V) : Prop :=
  (∀ x : Slot p k q, i = Sum.inl x → x.1 ∈ f.A →
    let h := f.port x
    μ.dom (oldShift p k h.kind j) h.base ∧
      (h.kind = .fresh → ∀ v, 0 < μ.w v → h.keep v)) ∧
  (i ∈ future (2^k) f.A → μ.dom (allShift p k j) G.π ∧
    ∀ h ∈ f.need, h.kind = .fresh →
      μ.dom (hotShift p k j) h.base ∧ ∀ v, 0 < μ.w v → h.keep v)
end Frame

structure Live (G : Input V p k q) where
  f : Frame V p k q
  age : ℕ
  A : OptProblem (Idx p k q) V
  z : OptResult A
  pre : Transfer.Pre p k z
  hard : A.hard = f.localHard G
  future_eq : A.future = future (2^k) f.A
  rate : A.α = f.rate
  cert : f.C ⊆ f.A
  paid : G.scale.clock.Paid age f.A.card f.C.card z.E
  lower : -1 ≤ z.E
  count : f.A.card ≤ Params.t p
  ports : ∀ i, i.1 ∈ f.A →
    (f.port i).role = i.1 ∧ (f.port i).Good p k G.π ∧
    ((f.port i).kind = .fresh → i.1 ∉ f.C)
  costs : ∀ i : Slot p k q, i.1 ∈ f.A →
    (f.port i).allowance ≤ priceBound p age (f.port i).age ∧
    ∀ y ∈ A.future, A.L {Sum.inl i,y} ≤ priceBound p age (f.port i).age
  density : ∀ i, f.InRange G age i (z.ν i) ∧ f.InRange G age i (z.Q.marg i)

variable {G : Input V p k q}

namespace Live
variable (x : Live G)

def credit : ℕ := nloc p - x.age

lemma age_le : x.age ≤ nloc p :=
  x.paid.age x.count ((card_le_card x.cert).trans x.count) x.lower

lemma tiny : x.z.E + 1 ≤ energy p k / 100 := by
  have h := (x.paid.bound x.count ((card_le_card x.cert).trans x.count)).trans G.scale.cap
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    G.scale.clock.pos.le)) h

lemma first : fstY q (2^p) (2^k) ∈ x.A.future := by
  rw [x.future_eq]
  exact fstY_mem _ _

lemma old_eq : x.A.old = old (2^k) x.f.A := by
  rw [OptProblem.old,x.future_eq,future,Finset.sdiff_sdiff_eq_self (subset_univ _)]

lemma old_inl (i : Slot p k q) (h : i.1 ∈ x.f.A) : Sum.inl i ∈ x.A.old := by
  rw [x.old_eq,mem_old_inl]
  exact h

lemma old_not (i : Slot p k q) (h : i.1 ∈ x.f.A) : Sum.inl i ∉ x.A.future := by
  rw [x.future_eq,mem_future_inl]
  exact not_not.mpr h

lemma supports (u : Idx p k q → V) (hu : 0 < x.z.Q.w u) :
    R3.hard G.c G.E x.f.A x.f.C x.f.gate u := by
  have h := x.z.hard u hu
  rw [x.hard] at h
  exact h
end Live

structure Choice (G : Input V p k q) where
  x : Live G
  S : Transfer.Sender x.z.Q x.A.future
  valid : Transfer.Valid p x.z S
  accept : S.acceptable x.A.old (Transfer.centreLoss p)

structure Park (G : Input V p k q) extends Choice G where
  i : Slot p k q
  active : i.1 ∈ x.f.A
  free : i.1 ∉ x.f.C

namespace Park
variable (w : Park G)
def face : Summary V p q :=
  ⟨w.i.1, if w.x.f.hot then .first else .joint, w.x.age, w.x.z.ν w.S.sel,
    w.S.gate (Sum.inl w.i), fun _ => True, w.x.A.L {Sum.inl w.i,w.S.sel}⟩
def ports : Set (Summary V p q) := w.x.f.except w.i
end Park

/-- A new edge records the universal first-arrival guarantee. The proof
that constructs such a record supplies the data from the promotion trial. -/
structure Birth (G : Input V p k q) where
  face : Summary V p q
  fresh : face.kind = .fresh
  ports : Set (Summary V p q)
  reply : ∀ w : Park G, w.x.f.port w.i = face →
    ∃ y : Live G, y.age = face.age + 1 ∧ y.f.need ⊆ insert w.face ports

inductive Msg (G : Input V p k q)
  | birth (b : Birth G)
  | park (w : Park G)

namespace Msg
def face : Msg G → Summary V p q
  | .birth b => b.face
  | .park w => w.face

def ports : Msg G → Set (Summary V p q)
  | .birth b => b.ports
  | .park w => w.ports

def credit (m : Msg G) : ℕ := nloc p - m.face.age
end Msg

end R3.Site

end

/-! An event on the leaf tuple with a pair product as density.
The normalized mask is used for both insertion and extension. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {V : Type} {a p : ℕ}

def packetMask (F : (Fin a → V) → Prop)
    (W : Fin a → Fin a → V → V → ℝ) (Λ : ℝ) (x : Fin a → V) : ℝ :=
  (if F x then pairProd W x else 0) * Real.exp (-((a:ℝ)^2 * Λ))

theorem packetMask_pos {F : (Fin a → V) → Prop}
    {W : Fin a → Fin a → V → V → ℝ} {Λ : ℝ} {x : Fin a → V}
    (h : 0 < packetMask F W Λ x) : F x := by
  by_contra h'
  simp [packetMask,h'] at h

variable [Fintype V]

theorem packetMask_mask (F : (Fin a → V) → Prop)
    {W : Fin a → Fin a → V → V → ℝ} {Λ d : ℝ}
    {ξ : Fin a → Prob V} (hΛ : Params.oldCap p ≤ Λ)
    (hW : ∀ i j, i < j → Weight p d (ξ i) (ξ j) (W i j)) :
    Mask (packetMask F W Λ) := by
  intro x
  unfold packetMask
  by_cases h : F x
  · rw [ite_eq_left h]
    have hnn := fun i j hij => (hW i j hij).nn
    have hcap := fun i j hij v w =>
      ((hW i j hij).cap v w).trans (Real.exp_le_exp.mpr hΛ)
    have h0 : 0 ≤ Λ := (Params.sc_pos p 280).le.trans hΛ
    refine ⟨mul_nonneg (pairProd_nonneg hnn x) (Real.exp_pos _).le,?_⟩
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact pairProd_cap h0 hnn hcap x
  simp [h]

theorem packetMask_mean (μ : Prob (Fin a → V)) (F : (Fin a → V) → Prop)
    (W : Fin a → Fin a → V → V → ℝ) (Λ : ℝ) :
    μ.avg (packetMask F W Λ) =
      μ.avg (fun x => if F x then pairProd W x else 0) * Real.exp (-((a:ℝ)^2 * Λ)) :=
  μ.avg_mul _ _

theorem packetMask_lower (μ : Prob (Fin a → V)) (F : (Fin a → V) → Prop)
    (W : Fin a → Fin a → V → V → ℝ) (Λ d : ℝ)
    (h : Real.exp (-d) / 2 ≤ μ.avg (fun x => if F x then pairProd W x else 0)) :
    Real.exp (-d - (a:ℝ)^2 * Λ) / 2 ≤ μ.avg (packetMask F W Λ) := by
  rw [packetMask_mean, sub_eq_add_neg, Real.exp_add, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem packetMask_gain (μ : Prob (Fin a → V)) (F : (Fin a → V) → Prop)
    (W : Fin a → Fin a → V → V → ℝ) (Λ d : ℝ) (T : (Fin a → V) → ℝ)
    (h : Real.exp (-d) / 2 ≤ μ.avg (fun x => if F x then pairProd W x else 0))
    (ht : 1/2 * μ.avg (packetMask F W Λ) - Real.exp (-(d+(a:ℝ)^2*Λ+10)) ≤
      μ.avg (fun x => packetMask F W Λ x * T x)) :
    Real.exp (-d) / 8 ≤
      μ.avg (fun x => (if F x then pairProd W x else 0) * T x) := by
  let r := Real.exp (-((a:ℝ)^2 * Λ))
  have hr : 0 < r := Real.exp_pos _
  have he : μ.avg (fun x => packetMask F W Λ x * T x) =
      μ.avg (fun x => (if F x then pairProd W x else 0) * T x) * r := by
    rw [← Prob.avg_mul]
    exact congrArg μ.avg (funext fun x => mul_right_comm _ _ _)
  have h10 : Real.exp (-10) ≤ 1/8 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 10])
  have he' : Real.exp (-(d+(a:ℝ)^2*Λ+10)) = Real.exp (-d) * r * Real.exp (-10) := by
    unfold r
    rw [neg_add, Real.exp_add, neg_add, Real.exp_add]
  rw [he, he', packetMask_mean] at ht
  apply (mul_le_mul_iff_left₀ hr).mp
  apply le_trans _ ht
  change _ ≤ 1/2 * (_ * r) - _
  linarith only [mul_le_mul_of_nonneg_right h hr.le,
    mul_le_mul_of_nonneg_left h10 (mul_nonneg (Real.exp_pos (-d)).le hr.le)]

end R3

end

/-! The post-optimization conditions and the messages emitted by
the score comparison. Each selected role is copied from a single tag. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {q n a p k : ℕ}

def copyCap (p : ℕ) (A : OptProblem I V) (m : I → I) (e : Finset I) : ℝ :=
  if e ⊆ A.old then Params.oldCap p else A.L (e.image m)

structure Post (p k : ℕ) {A : OptProblem I V} (Z : OptResult A) : Prop where
  sz : A.t = Params.t p
  be : A.β = Params.beta p
  gap : A.g = Params.gap p
  eta : A.η = Params.eta p
  ref : A.γ = Params.refresh p
  penalty : A.ω = Params.omegaPrice p
  rates : ∀ i, Params.alphaOne p k ≤ A.α i ∧ A.α i ≤ Params.alphaZero p
  equal : ∀ i ∈ A.future, ∀ j ∈ A.future, A.α i = A.α j
  old : ∀ e ∈ pairs A.old, A.L e = Params.oldCap p
  arm : ∀ i ∈ A.old, ∀ y ∈ A.future, A.L {i,y} ≤ Params.mixedCap p
  same : ∀ i ∈ A.old, ∀ y ∈ A.future, ∀ z ∈ A.future, A.L {i,y} = A.L {i,z}
  lower : -1 ≤ Z.E
  cost : Z.E ≤ Params.energy p k

def oneProduct {A : OptProblem I V} (Z : OptResult A) (D : ℝ) (y : I)
    (x : I → V) : ℝ :=
  kg Z.K (insert y A.old) x * mulF (Z.F D) (triples (insert y A.old)) x

def tol (p : ℕ) := 1/(Params.t p:ℝ)^100
def floorCost (p : ℕ) := (Params.t p:ℝ)^2
def spread (p : ℕ) (A₀ : ℝ) := (Params.t p:ℝ)^132 * (1+A₀)

variable {A : OptProblem (Pos q n a) V}

def adjust (p : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (E : Fin q → V → V → Prop) (L C S : Finset (Role q n)) (gate : Gate q n a V)
    (rep : Role q n → Fin a) (sel : Option (Pos q n a)) :
    OptProblem (Pos q n a) V :=
  let m := relabel L S rep sel
  target A A.future (hard c E L (C \ S) (gate ∘ copy S rep))
    (Z.ν ∘ m) (A.α ∘ m) (copyCap p A m)

def Cheap (p : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (E : Fin q → V → V → Prop) (L C R : Finset (Role q n)) (gate : Gate q n a V)
    (A₀ : ℝ) : Prop :=
  ∃ (S : Finset (Role q n)) (rep : Role q n → Fin a) (sel : Option (Pos q n a)),
    S ⊆ R ∧ S.card ≤ 3 ∧ (∀ y ∈ sel, y ∈ A.future) ∧
    let B := adjust p Z c E L C S gate rep sel
    ∃ Q : OptTrial B, B.energy Q.Q Q.M < Z.E - if S = ∅ ∧ sel = none then 1 else A₀

def ProfileGood (p k : ℕ) (Z : OptResult A) (L R : Finset (Role q n))
    (A₀ : ℝ) (x : Pos q n a → V) : Prop :=
  ∀ rep : Role q n → Fin a,
    profile Z (Params.energy p k) (floorCost p) A₀ (spread p A₀)
      (relabel L R rep (some (fstY q n a))) x

def GoodMass (p k : ℕ) (Z : OptResult A) (L R : Finset (Role q n)) (A₀ : ℝ) : Prop :=
  (Prob.pi Z.ν).avg (fun x => if ProfileGood p k Z L R A₀ x then 0
    else oneProduct Z (Params.energy p k) (fstY q n a) x) ≤ 2 * tol p

def ComparisonAt (p : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (q n a k : ℕ),
    1 ≤ k → k ≤ p → 2 ≤ a →
    ∀ (A : OptProblem (Pos q n a) V) (Z : OptResult A),
    Post p k Z → ∀ (c : Finset V → Bool) (E : Fin q → V → V → Prop)
      (L C R : Finset (Role q n)) (gate : Gate q n a V),
    C ⊆ L → R ⊆ L → A.future = future a L → A.hard = hard c E L C gate →
    ∀ A₀ : ℝ, 1 ≤ A₀ → Cheap p Z c E L C R gate A₀ ∨ GoodMass p k Z L R A₀

end R3.Pressure

end

/-! The initial site has no old positions. Its independent law and constant
unit fields realize energy zero. See Hexagon 2612.02598v2, section 12. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

def initProblem {V : Type} [Fintype V] (p k q n a : ℕ) (π : Prob V) :
    OptProblem (Pos q n a) V where
  future := univ
  hard := fun _ => True
  π := fun _ => π
  α := fun _ => alphaTwo p k
  L := fun _ => 0
  t := t p
  β := beta p
  g := gap p
  η := eta p
  γ := refresh p
  ω := 0
  targets := ∅
  T := fun _ => Prob.pi fun _ => π

namespace StationInit
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

private lemma kl_self {α : Type} [Fintype α] (P : Prob α) : KL P P = 0 := by
  rw [KL, ← P.avg_zero]
  apply Opt.avg_eq
  intro x hx
  rw [div_self hx.ne',Real.log_one]

private lemma prior_score {A : OptProblem I V} (h : A.Good) : A.G₀ A.prior = 0 := by
  have hi := OptProblem.G₀_le_D₀ h (Opt.ac_self A.prior)
  rw [OptProblem.D₀,kl_self] at hi
  exact le_antisymm hi (OptProblem.G₀_nonneg h (Opt.ac_self A.prior))

private lemma prior_energy {A : OptProblem I V} (h : A.Good) :
    A.energy A.prior (fun _ _ => 1) = 0 := by
  rw [OptProblem.energy,prior_score h,OptProblem.valueAt,OptProblem.D₀,kl_self]
  have hm (i : I) : KL (A.prior.marg i) (A.π i) = 0 := by
    rw [OptProblem.prior,Opt.marg_pi,kl_self]
  simp only [hm,mul_zero,sum_const_zero,sub_zero]
  have hz : A.charge (fun _ _ => 1) = fun _ => 0 := by
    funext x
    simp [OptProblem.charge]
  rw [hz,Prob.avg_zero,sub_zero]

private lemma no_edges_lb {A : OptProblem I V} (h : A.Good) (he : A.edges = ∅)
    (Y : OptTrial A) : 0 ≤ A.energy Y.Q Y.M := by
  have hu := OptProblem.G₀_le_D₀ h Y.ac
  have htc : 0 ≤ TC Y.Q := KL_nonneg (Opt.ac_pi_marg _)
  have hsum : 0 ≤ ∑ i, A.α i * KL (Y.Q.marg i) (A.π i) :=
    sum_nonneg fun i _ => mul_nonneg (h.small i).1.le (KL_nonneg (Opt.ac_marg Y.ac i))
  have hm : Y.Q.avg (A.charge Y.M) = 0 := by
    have hz : A.charge Y.M = fun _ => 0 := by
      funext x
      simp [OptProblem.charge,he]
    rw [hz,Prob.avg_zero]
  rw [OptProblem.energy,OptProblem.value_identity Y.ac,hm,sub_zero]
  exact add_nonneg (add_nonneg
    (mul_nonneg (by linarith [h.beta.2]) (sub_nonneg.mpr hu))
    (mul_nonneg h.beta.1.le htc)) hsum

variable {p k q n a : ℕ}

private theorem empty_edges (π : Prob V) : (initProblem p k q n a π).edges = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have ht : e ∈ pairs (univ : Finset (Pos q n a)) ∧
      (initProblem p k q n a π).allowed e := mem_filter.mp he
  have hc := (mem_powersetCard.mp ht.1).2
  have hd : (e ∩ univ).card ≤ 1 := ht.2
  rw [Finset.inter_univ] at hd
  omega

private lemma init_result {π : Prob V} (h : (initProblem p k q n a π).Good) :
    ∃ Z : OptResult (initProblem p k q n a π), Z.E = 0 ∧ Z.Q = (initProblem p k q n a π).prior := by
  let A := initProblem p k q n a π
  have he : A.edges = ∅ := empty_edges π
  have hpen (Q : Prob (Pos q n a → V)) : A.penalty Q = 0 := by
    simp [OptProblem.penalty,A,initProblem]
  let Z : OptResult A := {
    Q := A.prior
    M := fun _ _ => 1
    ac := Opt.ac_self _
    hard := fun _ _ => trivial
    price := OptProblem.one_template h
    pos := fun _ _ _ _ => zero_lt_one
    good := h
    H := fun _ _ => 1
    adm := A.one_adm _
    best := (prior_score h).trans (A.one_score _).symm
    optimal := by
      intro Y
      rw [hpen, hpen, prior_energy h, zero_add, add_zero]
      exact no_edges_lb h he Y
  }
  exact ⟨Z,prior_energy h,rfl⟩

private lemma rate_packet (p k : ℕ) : alphaTwo p k ≤ alphaPacket p := by
  have hv : 1 ≤ vbase p := sc_one p 800
  have hr := r_one p k
  have ht : 1 ≤ (t p : ℝ) := sc_one p 3
  have hvp : 0 < vbase p := by linarith
  have hrp := r_pos p k
  unfold alphaTwo alphaPacket
  refine div_le_div₀ (by positivity) (by linarith : (1:ℝ) ≤ 10 * t p) (by positivity) ?_
  exact (pow_le_pow_right₀ hv (by decide : 10 ≤ (50:ℕ))).trans
    (le_mul_of_one_le_left (by positivity) hr)

private lemma params :
    ∀ᶠ p : ℕ in atTop, 0 < beta p ∧ beta p < 1/4 ∧ 0 < gap p ∧ gap p < beta p/2 ∧
      0 < eta p ∧ eta p < 1/10 ∧ 0 < refresh p ∧ refresh p < 1/10 ∧
      ∀ k, 0 < alphaTwo p k ∧ alphaTwo p k < beta p/2 := by
  filter_upwards [eventually_ge_atTop 1, sc_large (i:=80) (by decide) 10,
    sc_absorb_one (i:=80) (j:=260) (by decide) 4] with p hp hm hl
  have hs := sc_pos p 80
  have hh := sc_pos p 260
  have hx : 10 ≤ sc p 740 := hm.trans (sc_mono hp (by decide))
  have he : eta p < 1/10 := by
    rw [eta, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (sc p 740)]
  have he₀ : 0 < eta p := Real.exp_pos _
  have hg : gap p < beta p/2 := by
    rw [gap,beta,← one_div, ← one_div, div_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨inv_pos.mpr hs, ?_, inv_pos.mpr hh, hg, he₀, he, pow_pos he₀ _, ?_, ?_⟩
  · rw [beta,inv_lt_iff_one_lt_mul₀ hs]
    linarith
  · exact (pow_le_of_le_one he₀.le (by linarith) (by decide : 3 ≠ 0)).trans_lt he
  · intro k
    have hr := r_one p k
    have hv : 1 ≤ vbase p := sc_one p 800
    have hvp : 0 < vbase p := by linarith
    have hrp := r_pos p k
    have ht : sc p 260 ≤ vbase p := sc_mono hp (by decide)
    refine ⟨by unfold alphaTwo; positivity,lt_of_le_of_lt ?_ hg⟩
    rw [alphaTwo,gap,← one_div]
    exact one_div_le_one_div_of_le hh ((ht.trans (le_self_pow₀ hv (by decide))).trans
      (le_mul_of_one_le_left (by positivity) hr))


end StationInit
theorem init_exists :
    ∀ᶠ p : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V],
      ∀ k ≤ p, ∀ q n a, Fintype.card (Pos q n a) + 1 ≤ t p →
      ∀ π : Prob V, ∃ Z : OptResult (initProblem p k q n a π), Z.E = 0 ∧ Transfer.Pre p k Z ∧
        ∀ i, (Z.ν i).dom (allShift p k 0) π ∧ (Z.Q.marg i).dom (allShift p k 0) π := by
  filter_upwards [StationInit.params] with p hp
  intro V _ _ k _ q n a hsz π
  obtain ⟨hb₁,hb₂,hg₁,hg₂,he₁,he₂,hr₁,hr₂,hk⟩ := hp
  let A := initProblem p k q n a π
  have hgood : A.Good := by
    refine ⟨hsz, ?_, ⟨hb₁,hb₂⟩, ⟨hg₁,hg₂⟩, fun _ => hk k, ⟨he₁,he₂⟩, ⟨hr₁,hr₂⟩,
      le_rfl, fun _ _ => le_rfl, empty_subset _, ?_, fun _ _ => trivial⟩
    · change 2 ≤ (univ : Finset (Pos q n a)).card
      rw [card_univ]
      change 2 ≤ Fintype.card (Tag q n a ⊕ Fin 4)
      rw [Fintype.card_sum,Fintype.card_fin]
      omega
    · obtain ⟨x,hx⟩ := A.prior.pos_some
      exact ⟨x,hx,trivial⟩
  obtain ⟨Z,hZ,hQ⟩ := StationInit.init_result hgood
  have hold : A.old = ∅ := by simp [OptProblem.old,A,initProblem]
  refine ⟨Z,hZ,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,fun _ _ => trivial,?_⟩
    · exact ⟨fun _ => le_rfl,fun _ => StationInit.rate_packet p k,fun _ _ _ _ => rfl⟩
    · intro e he
      have hs := (mem_powersetCard.mp he).1
      have hc := (mem_powersetCard.mp he).2
      change e ⊆ A.old at hs
      rw [hold] at hs
      have hb := card_le_card hs
      simp [hc] at hb
    · intro i hi
      change i ∈ A.old at hi
      rw [hold] at hi
      exact (notMem_empty _ hi).elim
    · intro i hi
      change i ∈ A.old at hi
      rw [hold] at hi
      exact (notMem_empty _ hi).elim
    · rw [hZ]
      unfold energy
      exact mul_nonneg (pow_nonneg (sc_pos _ _).le _) (d_pos _ _).le
  · intro i
    have hm : Z.Q.marg i = π := by
      rw [hQ,OptProblem.prior,Opt.marg_pi]
      rfl
    have hn : Z.ν i = π := by
      apply Opt.prob_ext
      funext x
      change (1-A.γ)*(Z.Q.marg i).w x + A.γ*π.w x = π.w x
      rw [hm]

      ring
    have ha : 0 ≤ allShift p k 0 := by
      have hv : 0 < vbase p := sc_pos _ _
      have ht := r_pos p k
      unfold allShift unitShift shiftPre carryTwo
      positivity
    have hd : π.dom (allShift p k 0) π :=
      fun x => le_mul_of_one_le_left (π.nn x) (Real.one_le_exp_iff.mpr ha)
    rw [hm,hn]
    exact ⟨hd,hd⟩

end R3

end

/-! Size bounds, and passage from a child at layer k to its parent. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Params

variable {p k q : ℕ}

structure SizeScale (p k q : ℕ) : Prop where
  site : Fintype.card (Pos q (2^p) (2^k)) + 1 ≤ t p
  team : (1+q*2^p)*Fintype.card (Pos q (2^p) (2^k)) ≤ t p
  wide : (100*2^p*q)^10 ≤ t p
  roles : q*2^p ≤ t p
  labels : q*2^p*2^k ≤ t p
  reserve : (1+q*2^p)*(Fintype.card (Pos q (2^p) (2^k))+1) ≤ t p

lemma card_pos (q n a : ℕ) : Fintype.card (Pos q n a) = q*n*a+4 := by
  simp [Pos, Tag, Role, Fintype.card_sum, Fintype.card_prod]

private lemma size_aux {x q n a : ℕ} (hx : 100 ≤ x) (hq : q ≤ x) (hn : n ≤ x)
    (ha : a ≤ x) :
    (1+q*n)*(q*n*a+5) ≤ x^30 ∧ (100*n*q)^10 ≤ x^30 := by
  have ho : 1 ≤ x := by omega
  have h₂ : q*n ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul hq hn
  have h₃ : q*n*a ≤ x^3 := by rw [pow_succ]; exact Nat.mul_le_mul h₂ ha
  have h₁₂ : 100 ≤ x^2 := hx.trans (Nat.le_self_pow (by decide : 2 ≠ 0) x)
  have h₁₃ : 100 ≤ x^3 := hx.trans (Nat.le_self_pow (by decide : 3 ≠ 0) x)
  constructor
  · calc
      _ ≤ (2*x^2)*(2*x^3) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*x^5 := by ring
      _ ≤ x*x^5 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right ho (by decide)
  · have hb : 100*n*q ≤ x^3 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hx hn) hq
    exact (Nat.pow_le_pow_left hb 10).trans (by rw [← pow_mul])

theorem size_scale : ∀ᶠ p : ℕ in atTop, ∀ k ≤ p, ∀ q ≤ (2^p)^p, SizeScale p k q := by
  filter_upwards [eventually_ge_atTop 30, sc_large (by decide : 1 ≤ 2) 100]
    with p hp hx k hk q hq
  have ho : 1 ≤ p := by omega
  have hn : 2^p ≤ scN p 2 := by
    have h := scN_mono ho (by decide : 1 ≤ 2)
    simpa only [scN, pow_one] using h
  have ha : 2^k ≤ scN p 2 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk).trans hn
  have hq' : q ≤ scN p 2 := by
    exact_mod_cast (show (q:ℝ) ≤ (scN p 2:ℝ) from q_upper ho hq)
  have h100 : 100 ≤ scN p 2 := by
    exact_mod_cast (show (100:ℝ) ≤ (scN p 2:ℝ) from hx)
  have hw : scN p 2 ^ 30 ≤ t p := scN_pow_le ho (by decide : 2 < 3) hp
  obtain ⟨h₁,h₂⟩ := size_aux h100 hq' hn ha
  have hh := h₁.trans hw
  have h₃ : q*2^p*2^k+5 ≤ t p := (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+q*2^p)).trans hh
  have h₄ := (Nat.le_mul_of_pos_right (q * 2^p) (by positivity : 0 < 2^k))
  constructor
  · rw [card_pos]; omega
  · rw [card_pos]
    exact le_trans (Nat.mul_le_mul_left (1+q*2^p) (by omega)) hh
  · exact h₂.trans hw
  · omega
  · omega
  · rw [card_pos]; exact hh

lemma law_step (hp : 1 ≤ p) (k : ℕ) :
    rCost p k + lawCost p k ≤ rCost p (k+1) := by
  rw [r_step, lawCost]
  have h := mul_le_mul_of_nonneg_left (sc_two hp 900) (r_pos p k).le
  linarith only [h,r_pos p k]

lemma child_admissible {V : Type} [Fintype V] {μ π ν : Prob V} (hp : 1 ≤ p)
    (hμ : μ.dom (lawCost p k) π) (hν : ν.dom (rCost p k) μ) :
    ν.dom (rCost p (k+1)) π := dom_via hν hμ (law_step hp k)

lemma extension_admissible {V : Type} [Fintype V] {μ π : Prob V} (hp : 1 ≤ p)
    (hμ : μ.dom (lawCost p k) π) :
    μ.dom (rCost p (k+1)) π :=
  dom_raise hμ ((le_add_of_nonneg_left (r_pos p k).le).trans (law_step hp k))

lemma d_cost_step (hp : 2 ≤ p) (k : ℕ) :
    dCost p k + extend p k + Real.log 2 ≤ dCost p (k+1) := by
  rw [d_step, extend]
  have h : (4:ℝ) ≤ sc p 5 := by
    rw [sc_eq]
    have hle : 2 ≤ p^5 := hp.trans (Nat.le_self_pow (by decide) _)
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle)
  have h₁ := mul_le_mul_of_nonneg_left h (d_pos p k).le
  linarith only [h₁, d_one p k, Real.log_two_lt_d9]

lemma terminal_cost : ∀ᶠ p : ℕ in atTop, Real.exp (-dCost p 1) ≤ (sc p 3)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with p hp
  rw [Real.exp_neg, dCost, pow_one]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (sc_pos p 3)
  exact (sc_mono hp (by decide : 3 ≤ 5)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end R3.Params

end
