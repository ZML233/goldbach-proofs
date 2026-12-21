import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen.Switching

section

namespace HamOdd.Thin
open Finset Equiv
variable {Q I : Type}

def Touch (P : Perm Q) (x z e : Q) :=
  e = x ∧ P e = z ∨ e = z ∧ P e = x

lemma force [DecidableEq Q] {P : Perm Q} {U : Finset Q} {R : Q → Q → Prop}
    (hc : Stable P U R) {x y : Q} (hne : x ≠ y) (anti : ∀ v, P (P v) ≠ v)
    (free : ∀ a b, R a b → a ≠ y ∧ b ≠ y) :
    ∃ e ∈ U, (e = y ∨ P e = y) ∧ (∀ v ∈ U.erase e, ¬Touch P x y v) ∧
      Stable P (U.erase e) (fun a b => R a b ∨ a = x ∧ b = y) := by
  by_cases h : ∃ e ∈ U, Touch P x y e
  · obtain ⟨e,he,ht⟩ := h
    refine ⟨e,he,by unfold Touch at ht; tauto,?_,?_⟩
    · intro v hv ht'
      have ne := (mem_erase.mp hv).1
      specialize anti e
      unfold Touch at ht ht'
      grind only
    · intro f hf hr
      refine hc f ?_ (fun a b hab => hr a b (Or.inl hab))
      intro v hv
      by_cases e' : v=e
      · subst v
        have hxy := hr x y (Or.inr ⟨rfl,rfl⟩)
        unfold Touch at ht
        grind only
      exact hf _ (mem_erase.mpr ⟨e',hv⟩)
  obtain ⟨e,he,hy,hc'⟩ := drop hc hne free
  exact ⟨e,he,hy,fun v hv t => h ⟨v,mem_of_mem_erase hv,t⟩,hc'⟩

def Labeled (P : Perm Q) (U : Finset Q) (d : Q) (W : Q → Prop) : Prop :=
  ∃ l : Q → Q,
    (∀ v, v ∉ U → v ≠ d → (l v = v ∨ l v = P v) ∧ W (l v)) ∧
    ∀ v w, v ∉ U → w ∉ U → v ≠ d → w ≠ d → l v = l w → v = w

lemma Labeled.mono {P : Perm Q} {U : Finset Q} {d : Q} {W W' : Q → Prop}
    (h : Labeled P U d W) (sub : ∀ v, W v → W' v) : Labeled P U d W' := by
  obtain ⟨l,hl,hi⟩ := h
  exact ⟨l,fun v hv hne => ⟨(hl v hv hne).1,sub _ (hl v hv hne).2⟩,hi⟩

lemma Labeled.add [DecidableEq Q] {P : Perm Q} {U : Finset Q} {d : Q} {W : Q → Prop}
    (h : Labeled P U d W) {u e : Q} (_he : e ∈ U) (hu : e=u ∨ P e=u) (hn : ¬W u) :
    Labeled P (U.erase e) d (fun v => v=u ∨ W v) := by
  obtain ⟨l,hl,hi⟩ := h
  refine ⟨Function.update l e u,?_,?_⟩
  · intro v hv hne
    by_cases e' : v=e
    · subst v
      rw [Function.update_self]
      exact ⟨by grind only,Or.inl rfl⟩
    rw [Function.update_of_ne e']
    have hs := hl v (fun hh => hv (mem_erase.mpr ⟨e',hh⟩)) hne
    exact ⟨hs.1,Or.inr hs.2⟩
  · intro v w hv hw nv nw eq
    by_cases ev : v=e <;> by_cases ew : w=e
    · exact ev.trans ew.symm
    · subst v
      rw [Function.update_self,Function.update_of_ne ew] at eq
      exact (hn (eq.symm ▸ (hl w (fun hh => hw (mem_erase.mpr ⟨ew,hh⟩)) nw).2)).elim
    · subst w
      rw [Function.update_self,Function.update_of_ne ev] at eq
      exact (hn (eq ▸ (hl v (fun hh => hv (mem_erase.mpr ⟨ev,hh⟩)) nv).2)).elim
    rw [Function.update_of_ne ev,Function.update_of_ne ew] at eq
    exact hi v w (fun hh => hv (mem_erase.mpr ⟨ev,hh⟩))
      (fun hh => hw (mem_erase.mpr ⟨ew,hh⟩)) nv nw eq

def marked (y z : I → Q) (S : Finset I) (v : Q) := ∃ i ∈ S, v = y i ∨ v = z i

def missingExtra (P : Perm Q) (U : Finset Q) (v d : Q) := ∃ e ∉ U, e ≠ d ∧ (e=v ∨ P e=v)

lemma missingExtra_mono {P : Perm Q} {U V : Finset Q} {v d : Q}
    (sub : V ⊆ U) (m : missingExtra P U v d) : missingExtra P V v d := by
  obtain ⟨e,he,hn,ht⟩ := m
  exact ⟨e,fun h => he (sub h),hn,ht⟩

lemma chooseEdges [Fintype Q] (P : Perm Q) (hp : P.IsCycleOn Set.univ)
    (anti : ∀ v, P (P v) ≠ v) (x y z : I → Q) (hs : Separate x y z) (d : Q) (S : Finset I) :
    ∃ U : Finset Q, d ∉ U ∧ U.card+2*S.card+1=Fintype.card Q ∧
      (∀ i ∈ S, missingExtra P U (y i) d ∧ missingExtra P U (z i) d) ∧
      Labeled P U d (marked y z S) ∧ (∀ i ∈ S, ∀ e ∈ U, ¬ Touch P (x i) (z i) e) ∧
      Stable P U (links x y z S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨univ.erase d,notMem_erase _ _,?_,by simp,?_,by simp,start P hp d _⟩
    · have he := card_erase_add_one (mem_univ d)
      simpa using he
    · exact ⟨id,by simp,by simp⟩
  | @insert i S hnot ih =>
    obtain ⟨U,hd,hu,hm,hlab,hanti,hc⟩ := ih
    have neq (a b : Q) (h : links x y z S a b) :
        (a ≠ y i ∧ b ≠ y i) ∧ (a ≠ z i ∧ b ≠ z i) := by
      obtain ⟨j,hj,rfl,hb⟩ := h
      have ji : j ≠ i := by rintro rfl; exact hnot hj
      have h1 := hs.apart j i ji (x j) (Or.inl rfl)
      have h2 := hs.apart j i ji b (Or.inr hb)
      exact ⟨⟨h1.2.1,h2.2.1⟩,⟨h1.2.2,h2.2.2⟩⟩
    obtain ⟨xy,xz,yz⟩ := hs.distinct i
    obtain ⟨e,he,ey,hc'⟩ := drop hc xy (fun a b h => (neq a b h).1)
    obtain ⟨u,hu',uz,hclear,hc''⟩ := force hc' xz anti (by
      rintro a b (h|⟨rfl,rfl⟩)
      · exact (neq a b h).2
      · exact ⟨xz,yz⟩)
    have sub := (erase_subset u (U.erase e)).trans (erase_subset e U)
    refine ⟨_,fun h => hd (sub h),?_,?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem hnot]
      have h1 := card_erase_add_one he
      have h2 := card_erase_add_one hu'
      omega
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨⟨e,fun h => notMem_erase e U (erase_subset _ _ h),fun t => hd (t ▸ he),ey⟩,
          ⟨u,notMem_erase _ _,fun t => hd (t ▸ mem_of_mem_erase hu'),uz⟩⟩
      exact ⟨missingExtra_mono sub (hm j hj).1,missingExtra_mono sub (hm j hj).2⟩
    · have ny : ¬ marked y z S (y i) := by
        rintro ⟨j,hj,h⟩
        have ij : i ≠ j := by rintro rfl; exact hnot hj
        have hi := hs.apart i j ij (y i) (Or.inr (Or.inl rfl))
        exact h.elim hi.2.1 hi.2.2
      have nz : ¬ marked y z S (z i) := by
        rintro ⟨j,hj,h⟩
        have ij : i ≠ j := by rintro rfl; exact hnot hj
        have hi := hs.apart i j ij (z i) (Or.inr (Or.inr rfl))
        exact h.elim hi.2.1 hi.2.2
      refine ((hlab.add he ey ny).add hu' uz (not_or.mpr ⟨yz.symm,nz⟩)).mono ?_
      rintro v (h|h|⟨j,hj,h⟩)
      · exact ⟨i,mem_insert_self _ _,Or.inr h⟩
      · exact ⟨i,mem_insert_self _ _,Or.inl h⟩
      · exact ⟨j,mem_insert_of_mem hj,h⟩
    · intro j hj v hv
      rcases mem_insert.mp hj with rfl|hj
      · exact hclear _ hv
      exact hanti _ hj _ (sub hv)
    · intro f hf hr
      refine hc'' f hf ?_
      rintro a b ((⟨j,hj,ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
      · exact hr a b ⟨j,mem_insert_of_mem hj,ha,hb⟩
      · exact hr a b ⟨i,mem_insert_self _ _,ha,Or.inl hb⟩
      · exact hr a b ⟨i,mem_insert_self _ _,ha,Or.inr hb⟩

end HamOdd.Thin

end

section


namespace HamOdd
open Equiv Finset
variable {Q I : Type}

structure Spaced (P : Perm Q) (x y z : I → Q) (j : I) (r : Q) : Prop extends Separate x y z where
  side : ∀ i l, i ≠ l → ∀ a, (a=x l ∨ a=y l ∨ a=z l) → a ≠ P (z i) ∧ a ≠ P.symm (z i)
  far : ∀ i l, i ≠ l → P (P (z i)) ≠ z l
  root : ∀ i a, (a=r ∨ a=P r ∨ a=P (P r)) → a ≠ x i ∧ a ≠ y i ∧ a ≠ z i
  buffer : ∀ i, i ≠ j → ∀ a, (a=r ∨ a=P r ∨ a=P (P r)) → a ≠ P (z i) ∧ a ≠ P.symm (z i)

namespace Place
variable [Fintype Q]

lemma power_ne {P : Perm Q} (hp : P.IsCycleOn Set.univ) {k : ℕ}
    (hk : 0 < k) (hk' : k < Fintype.card Q) (a : Q) : (P ^ k) a ≠ a := by
  have cp : P.IsCycleOn ((univ : Finset Q) : Set Q) := by simpa
  intro e
  have eq : k = 0 := cp.injOn_pow_apply (mem_univ a)
    (show k ∈ Set.Iio (univ : Finset Q).card from by simpa using hk')
    (show 0 ∈ Set.Iio (univ : Finset Q).card from by simpa using hk.trans hk')
    (by simpa using e)
  omega

lemma lengths {P : Perm Q} (hp : P.IsCycleOn Set.univ)
    (hn : 9 ≤ Fintype.card Q) (a : Q) :
    P a ≠ a ∧ P (P a) ≠ a ∧ P (P (P a)) ≠ a ∧ P (P (P (P a))) ≠ a := by
  have p (k : ℕ) (h : 0 < k) (h' : k ≤ 4) := power_ne hp h (show k < Fintype.card Q by omega) a
  refine ⟨?_,?_,?_,?_⟩
  · simpa using p 1 (by decide) (by decide)
  · simpa [pow_succ',Perm.mul_apply] using p 2 (by decide) (by decide)
  · simpa [pow_succ',Perm.mul_apply] using p 3 (by decide) (by decide)
  · simpa [pow_succ',Perm.mul_apply] using p 4 (by decide) (by decide)

variable [DecidableEq Q]

def win (P : Perm Q) (x : Q) : Finset Q := {x,P.symm x,P.symm (P.symm x)}

omit [Fintype Q] in
lemma win_card (P : Perm Q) (x : Q) : (win P x).card ≤ 3 := by
  unfold win
  have := card_insert_le x ({P.symm x,P.symm (P.symm x)} : Finset Q)
  have := card_insert_le (P.symm x) ({P.symm (P.symm x)} : Finset Q)
  simp only [card_singleton] at *
  omega

omit [Fintype Q] in
lemma win_mem (P : Perm Q) (x y : Q) : x ∈ win P y ↔ x=y ∨ P x=y ∨ P (P x)=y := by
  simp only [win,mem_insert,mem_singleton,P.eq_symm_apply]

lemma win_inj {P : Perm Q} (hp : P.IsCycleOn Set.univ) (hn : 9 ≤ Fintype.card Q)
    {x y : Q} (e : win P x = win P y) : x = y := by
  have hx : x ∈ win P y := e ▸ (win_mem P x x).mpr (Or.inl rfl)
  have hy : y ∈ win P x := e.symm ▸ (win_mem P y y).mpr (Or.inl rfl)
  rw [win_mem] at hx hy
  have h := lengths hp hn x
  grind only

lemma initial {P J : Perm Q} (hp : P.IsCycleOn Set.univ) (hj : J.IsCycleOn Set.univ)
    (hn : 9 ≤ Fintype.card Q) :
    ∃ x r : Q, r ∉ win P x ∪ win P (J x) ∪ win P (J (J x)) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  by_contra! hall
  let F := win P (J x) ∪ win P (J (J x))
  have cf : F.card ≤ 6 := (card_union_le _ _).trans
    (Nat.add_le_add (win_card _ _) (win_card _ _))
  let R := univ \ F
  have cr : 3 ≤ R.card := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have h1 : R ⊆ win P x := by
    intro r hr
    have e := (mem_sdiff.mp hr).2
    have h := hall x r
    simp only [F,mem_union] at e h
    tauto
  have h2 : R ⊆ win P (J (J (J x))) := by
    intro r hr
    exact (mem_union.mp (hall (J x) r)).resolve_left (mem_sdiff.mp hr).2
  have eq := (eq_of_subset_of_card_le h2 ((win_card _ _).trans cr)).symm.trans
    (eq_of_subset_of_card_le h1 ((win_card _ _).trans cr))
  exact (lengths hj hn x).2.2.1 (win_inj hp hn eq)

omit [Fintype Q] in
lemma win_out {P : Perm Q} {r y : Q} (h : r ∉ win P y) {a : Q}
    (ha : a = r ∨ a = P r ∨ a = P (P r)) : a ≠ y := by
  rw [win_mem] at h
  grind only

def low (P : Perm Q) (x y z : Q) : Finset Q := [x,y,z,P z,P.symm z].toFinset

def high (P : Perm Q) (x y z : Q) : Finset Q :=
  [x,y,z,P z,P.symm z,P x,P.symm x,P y,P.symm y,P (P z),P.symm (P.symm z)].toFinset

def Good (P : Perm Q) (x y z a b c : Q) :=
  a ∉ low P x y z ∧ b ∉ low P x y z ∧ c ∉ high P x y z

omit [Fintype Q] in
lemma Good.symm {P : Perm Q} {x y z a b c : Q}
    (h : Good P x y z a b c) : Good P a b c x y z := by
  simp only [Good,low,high,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
    P.eq_symm_apply] at *
  grind only

omit [Fintype Q] in
lemma Good.out {P : Perm Q} {x y z a b c : Q}
    (h : Good P x y z a b c) {u : Q} (hu : u=a ∨ u=b ∨ u=c) :
    (u ≠ x ∧ u ≠ y ∧ u ≠ z) ∧ (u ≠ P z ∧ u ≠ P.symm z) ∧ P (P z) ≠ c := by
  simp only [Good,low,high,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
  grind only

def bad (P J : Perm Q) (x y z : Q) : Finset Q :=
  low P x y z ∪ (low P x y z).image J.symm ∪
    (high P x y z).image (fun v => J.symm (J.symm v))

omit [Fintype Q] in
lemma bad_card (P J : Perm Q) (x y z : Q) : (bad P J x y z).card ≤ 21 := by
  have h1 : (low P x y z).card ≤ 5 := List.toFinset_card_le _
  have h2 : (high P x y z).card ≤ 11 := List.toFinset_card_le _
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h1 (card_image_le.trans h1)))
    (card_image_le.trans h2))

omit [Fintype Q] in
lemma good_of_out {P J : Perm Q} {x y z a : Q}
    (h : a ∉ bad P J x y z) : Good P x y z a (J a) (J (J a)) := by
  simp only [bad,mem_union,not_or] at h
  refine ⟨h.1.1,fun e => h.1.2 (mem_image.mpr ⟨J a,e,by simp⟩),
    fun e => h.2 (mem_image.mpr ⟨J (J a),e,by simp⟩)⟩

lemma cost (m : ℕ) : 21*m < 3^(m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      change 21*(m+1) < 3^(m+3) at ih
      change 21*(m+1+1) < 3^(m+1+2+1)
      rw [pow_succ]
      omega

lemma room (m : ℕ) (h : 2 ≤ m) : 3*(5*m-2) < 3^(m+1) := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

omit [Fintype Q] in
lemma cost_union (S : Finset I) (f : I → Finset Q) (k : ℕ) (h : ∀ i, (f i).card ≤ k) :
    (S.biUnion f).card ≤ k*S.card := by
  exact card_biUnion_le.trans (by
    simpa [mul_comm] using sum_le_card_nsmul S (fun i => (f i).card) k (fun i _ => h i))

lemma fresh {S : Finset Q} (h : S.card < Fintype.card Q) : ∃ a, a ∉ S := by
  by_contra! e
  exact (not_le.mpr h) (by
    simpa using card_le_card (show (univ : Finset Q) ⊆ S from fun a _ => e a))

variable [Fintype I]

lemma greedy (P : Perm Q) (J : I → Perm Q) (hn : 3^(Fintype.card I + 1) ≤ Fintype.card Q)
    (S : Finset I) : ∃ x : I → Q, ∀ i ∈ S, ∀ l ∈ S, i ≠ l →
      Good P (x i) (J i (x i)) (J i (J i (x i))) (x l) (J l (x l)) (J l (J l (x l))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) hn)
    exact ⟨fun _ => a,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx⟩ := ih
    let F := fun l => bad P (J i) (x l) (J l (x l)) (J l (J l (x l)))
    have hcard := card_le_univ (insert i S)
    rw [card_insert_of_notMem hi] at hcard
    have size := (cost S.card).trans_le ((Nat.pow_le_pow_right
      (by decide : 0 < 3) (show S.card+2 ≤ Fintype.card I + 1 by omega)).trans hn)
    obtain ⟨v,hv⟩ := fresh (lt_of_le_of_lt (cost_union S F 21 (fun _ => bad_card _ _ _ _ _)) size)
    have hv' (l : I) (hl : l ∈ S) := good_of_out (P := P) (J := J i)
      (x := x l) (y := J l (x l)) (z := J l (J l (x l))) (a := v)
      (fun h => hv (mem_biUnion.mpr ⟨l,hl,h⟩))
    have ne (l : I) (hl : l ∈ S) : l ≠ i := fun e => hi (e ▸ hl)
    refine ⟨Function.update x i v,?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with e|hb
    · exact (hab e.symm).elim
    · rw [Function.update_self,Function.update_of_ne (ne _ hb)]
      exact (hv' _ hb).symm
    · subst b
      rw [Function.update_self,Function.update_of_ne (ne _ ha)]
      exact hv' _ ha
    · rw [Function.update_of_ne (ne _ ha),Function.update_of_ne (ne _ hb)]
      exact hx a ha b hb hab

lemma roots (P : Perm Q) (x y z : I → Q) (j : I)
    (hn : 3^(Fintype.card I + 1) ≤ Fintype.card Q) (hm : 2 ≤ Fintype.card I) :
    ∃ r : Q,
      (∀ i a, (a=r ∨ a=P r ∨ a=P (P r)) → a ≠ x i ∧ a ≠ y i ∧ a ≠ z i) ∧
      (∀ i, i ≠ j → ∀ a, (a=r ∨ a=P r ∨ a=P (P r)) → a ≠ P (z i) ∧ a ≠ P.symm (z i)) := by
  classical
  let L := fun i => [x i,y i,z i].toFinset
  let F := fun i => [P (z i),P.symm (z i)].toFinset
  let T := univ.biUnion L ∪ (univ.erase j).biUnion F
  have h1 := cost_union univ L 3 (fun _ => List.toFinset_card_le _)
  have h2 := cost_union (univ.erase j) F 2 (fun _ => List.toFinset_card_le _)
  rw [card_univ] at h1
  rw [card_erase_of_mem (mem_univ j),card_univ] at h2
  have h3 := (card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have h4 : T.card ≤ 5*Fintype.card I-2 := by unfold T; omega
  obtain ⟨r,hr⟩ := fresh (lt_of_le_of_lt (cost_union T (win P) 3 (win_card _))
    ((Nat.mul_le_mul_left 3 h4).trans_lt ((room _ hm).trans_le hn)))
  have h (u : Q) (hu : u ∈ T) {a : Q} (ha : a=r ∨ a=P r ∨ a=P (P r)) : a ≠ u :=
    win_out (P := P) (r := r) (fun e => hr (mem_biUnion.mpr ⟨u,hu,e⟩)) ha
  refine ⟨r,?_,?_⟩
  · intro i a ha
    have h' (u : Q) (hu : u ∈ L i) := h u
      (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hu⟩)) ha
    exact ⟨h' _ (by simp [L]),h' _ (by simp [L]),h' _ (by simp [L])⟩
  · intro i hi a ha
    have h' (u : Q) (hu : u ∈ F i) := h u
      (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,hu⟩)) ha
    exact ⟨h' _ (by simp [F]),h' _ (by simp [F])⟩

omit [DecidableEq Q] in
lemma size (j : I) (hn : 3^(Fintype.card I + 1) ≤ Fintype.card Q) :
    9 ≤ Fintype.card Q := by
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 2 ≤ Fintype.card I + 1 by omega)).trans hn

omit [DecidableEq Q] in
lemma triples (P : Perm Q) (hp : P.IsCycleOn Set.univ)
    (J : I → Perm Q) (hj : ∀ i,(J i).IsCycleOn Set.univ)
    (j : I) (hn : 3^(Fintype.card I + 1) ≤ Fintype.card Q) :
    ∃ (x : I → Q) (r : Q),
      Spaced P x (fun i => J i (x i)) (fun i => J i (J i (x i))) j r := by
  classical
  have h := size j hn
  have distinct (i : I) (u : Q) : u ≠ J i u ∧ u ≠ J i (J i u) ∧ J i u ≠ J i (J i u) :=
    ⟨(lengths (hj i) h u).1.symm,(lengths (hj i) h u).2.1.symm,
      (lengths (hj i) h (J i u)).1.symm⟩
  by_cases hm : 2 ≤ Fintype.card I
  · obtain ⟨x,hx⟩ := greedy P J hn univ
    obtain ⟨r,hr,hb⟩ := roots P x (fun i => J i (x i)) (fun i => J i (J i (x i))) j hn hm
    have g (i l) (ne : i ≠ l) := hx i (mem_univ _) l (mem_univ _) ne
    refine ⟨x,r,⟨⟨fun i => distinct i _,?_⟩,?_,?_,hr,hb⟩⟩
    · exact fun i l ne _ ha => ((g l i ne.symm).out ha).1
    · exact fun i l ne _ ha => ((g i l ne).out ha).2.1
    · exact fun i l ne => ((g i l ne).out (Or.inl rfl)).2.2
  obtain ⟨x,r,hr⟩ := initial hp (hj j) h
  have eq : ∀ a b : I, a = b := Fintype.card_le_one_iff.mp (by omega)
  refine ⟨fun _ => x,r,⟨⟨fun i => distinct i _,?_⟩,?_,?_,?_,?_⟩⟩
  · exact fun i l ne => (ne (eq _ _)).elim
  · exact fun i l ne => (ne (eq _ _)).elim
  · exact fun i l ne => (ne (eq _ _)).elim
  · intro i a ha
    rw [eq i j]
    simp only [mem_union,not_or] at hr
    exact ⟨win_out hr.1.1 ha,win_out hr.1.2 ha,win_out hr.2 ha⟩
  · exact fun i ne => (ne (eq _ _)).elim

end Place
end HamOdd

end

section


namespace HamOdd.Thin
open Equiv Finset
variable {Q I : Type} {P : Perm Q} {U : Finset Q} {d : Q} {W : Q → Prop}

def Gap (P : Perm Q) (U : Finset Q) (e f : Q) :=
  ∃ n : ℕ, (P^n) (P e) = f ∧ ∀ i < n, (P^i) (P e) ∉ U

def Reach (P : Perm Q) (U : Finset Q) (d : Q) (W : Q → Prop) (l : Q → Q) (A v : Q) :=
  v = A ∨ (v = P d ∧ A = P.symm d) ∨ W v ∧ P v = A ∨
  W v ∧ ∃ t, t ∉ U ∧ t ≠ d ∧ P t=v ∧ l t=v ∧ (v=d → A=P.symm d)

lemma gap_barrier (lab : Labeled P U d W) (fixed : ∀ v, P v ≠ v)
    (hv : W d) (left : ¬ W (P.symm d)) (right : ¬ W (P d))
    {e f A B : Q} (ha : P e=A ∨ W (P e) ∧ P (P e)=A)
    (hb : f=B ∨ P B=f ∧ f ≠ P e) (oa : ¬W A) (ob : ¬W B)
    (ne : A ≠ B) (nd : A ≠ P.symm d ∨ B ≠ P d) : ¬ Gap P U e f := by
  rintro ⟨n,rfl,h⟩
  obtain ⟨l,hl,hi⟩ := lab
  have step (v : Q) (hr : Reach P U d W l A v) (hn : v ∉ U) :
      Reach P U d W l A (P v) := by
    by_cases h1 : P v = A
    · exact Or.inl h1
    by_cases hd : v = d
    · refine Or.inr (Or.inl ⟨congrArg P hd,?_⟩)
      unfold Reach at hr
      rcases hr with rfl | ⟨_,eq⟩ | ⟨_,e'⟩ | ⟨_,t,_,_,_,_,ht⟩
      · exact (oa (hd.symm ▸ hv)).elim
      · exact eq
      · exact (h1 e').elim
      · exact ht hd
    obtain ⟨hx,hm⟩ := hl v hn hd
    have he : l v = P v := by
      rcases hx with hx | hx
      · rw [hx] at hm
        rcases hr with rfl | ⟨rfl,_⟩ | ⟨_,e'⟩ | ⟨_,t,ht,ht',hpt,hlt,_⟩
        · exact (oa hm).elim
        · exact (right hm).elim
        · exact (h1 e').elim
        · exact (fixed t (hpt.trans (hi v t hn ht hd ht' (hx.trans hlt.symm)))).elim
      exact hx
    rw [he] at hm
    refine Or.inr (Or.inr (Or.inr ⟨hm,v,hn,hd,rfl,he,?_⟩))
    intro e'
    have h' : v=P.symm d := P.eq_symm_apply.mpr e'
    have hnv : ¬ W v := h' ▸ left
    unfold Reach at hr
    grind only
  have build (m : ℕ) (hm : m ≤ n) : Reach P U d W l A ((P^m) (P e)) := by
    induction m with
    | zero =>
      simpa only [pow_zero,Perm.one_apply,Reach] using
        (show Reach P U d W l A (P e) from ha.imp id (fun he => Or.inr (Or.inl he)))
    | succ m ih =>
      rw [pow_succ',Perm.mul_apply]
      exact step _ (ih (by omega)) (h _ hm)
  have bad : ∀ m ≤ n, (P^m) (P e) ≠ B := by
    intro m hm he
    have hr := build m hm
    rw [he] at hr
    unfold Reach at hr
    grind only
  rcases hb with hb | ⟨hb,hb'⟩
  · exact bad _ (le_refl _) hb
  cases n with
  | zero => exact hb' (by simp)
  | succ n =>
    rw [pow_succ',Perm.mul_apply] at hb
    exact bad n (by omega) (P.injective hb.symm)

def Incident (P : Perm Q) (e v : Q) : Prop := e = v ∨ P e=v

lemma inc_unique {v : Q} (h : missingExtra P U v d) {e f : Q}
    (he : e ∈ U) (hf : f ∈ U) (ie : Incident P e v) (if' : Incident P f v) : e=f := by
  obtain ⟨g,hg,_,hg'⟩ := h
  have inj := P.injective
  unfold Incident at *
  grind only [Function.Injective]

structure Frame [Fintype I] (P : Perm Q) (U : Finset Q) (x y z : I → Q) (j : I) (r : Q) : Prop
    extends Spaced P x y z j r where
  fixed : ∀ a, P a ≠ a
  zero : z j ∉ U
  missing : ∀ i, missingExtra P U (y i) (z j) ∧ missingExtra P U (z i) (z j)
  labels : Labeled P U (z j) (marked y z univ)
  touch : ∀ i, ∀ e ∈ U, ¬Touch P (x i) (z i) e
  dist : ∀ i, z i ≠ P (y i) ∧ z i ≠ P.symm (y i)

namespace Frame
variable [Fintype I] {x y z : I → Q} {j : I} {r : Q}
  (s : Frame P U x y z j r)
include s

lemma nofirst {e : Q} (he : e ∈ U) : ¬ Incident P e (z j) := by
  obtain ⟨g,hg,gn,gs⟩ := (s.missing j).2
  intro h
  have ne : e ≠ z j := fun hh => s.zero (hh ▸ he)
  have inj := P.injective
  unfold Incident at h
  grind only [Function.Injective]

lemma noMark (i : I) :
    ¬marked y z univ (P (z i)) ∧ ¬marked y z univ (P.symm (z i)) := by
  have one (l : I) (a : Q) (ha : a=y l ∨ a=z l) :
      a ≠ P (z i) ∧ a ≠ P.symm (z i) := by
    by_cases h : i=l
    · subst l
      have hd := s.dist i
      have hf := s.fixed (z i)
      simp only [ne_eq,P.eq_symm_apply] at *
      grind only
    exact s.side i l h a (Or.inr ha)
  exact ⟨fun ⟨l,_,h⟩ => (one l _ h).1 rfl,fun ⟨l,_,h⟩ => (one l _ h).2 rfl⟩

lemma noRoot {a : Q} (ha : a = r ∨ a = P r ∨ a = P (P r)) : ¬ marked y z univ a := by
  rintro ⟨i,_,h⟩
  have o := s.root i a ha
  exact h.elim o.2.1 o.2.2

lemma roots : r ∈ U ∧ P r ∈ U := by
  obtain ⟨l,hl,_⟩ := s.labels
  have inU (a : Q) (ha : ¬ marked y z univ a) (hb : ¬ marked y z univ (P a)) :
      a ∈ U := by
    by_contra h
    obtain ⟨he,hm⟩ := hl a h (fun e => ha ⟨j,mem_univ _,Or.inr e⟩)
    grind only
  have hr := s.noRoot (Or.inl rfl)
  have hp := s.noRoot (Or.inr (Or.inl rfl))
  have hpp := s.noRoot (Or.inr (Or.inr rfl))
  exact ⟨inU _ hr hp,inU _ hp hpp⟩

lemma noXY {e : Q} (he : e ∈ U) {i : I} (hi : Incident P e (z i)) (l : I) :
    ¬ Incident P e (x l) ∧ ¬ Incident P e (y l) := by
  have h := s.toSeparate.distinct i
  have g := s.touch i e he
  unfold Incident at hi ⊢
  unfold Touch at g
  by_cases eq : i=l
  · subst l
    have h' := s.dist i
    simp only [ne_eq,P.eq_symm_apply] at h'
    grind only
  have ht := s.apart i l eq (z i) (Or.inr (Or.inr rfl))
  have hx := s.side i l eq (x l) (Or.inl rfl)
  have hy := s.side i l eq (y l) (Or.inr (Or.inl rfl))
  simp only [ne_eq,P.eq_symm_apply] at hx hy
  grind only

lemma onlyZ {e : Q} {i : I} (hi : Incident P e (z i)) {l : I} (hl : Incident P e (z l)) : i=l := by
  by_contra h
  have ht := s.apart i l h (z i) (Or.inr (Or.inr rfl))
  have hz := s.side i l h (z l) (Or.inr (Or.inr rfl))
  simp only [ne_eq,P.eq_symm_apply] at hz
  unfold Incident at hi hl
  grind only

lemma barrier {e f A B : Q} (ha : P e=A ∨ marked y z univ (P e) ∧ P (P e)=A)
    (hb : f=B ∨ P B=f ∧ f ≠ P e) (oa : ¬marked y z univ A) (ob : ¬marked y z univ B)
    (ne : A ≠ B) (nd : A ≠ P.symm (z j) ∨ B ≠ P (z j)) : ¬ Gap P U e f :=
  gap_barrier s.labels s.fixed ⟨j,mem_univ _,Or.inr rfl⟩ (s.noMark j).2 (s.noMark j).1
    ha hb oa ob ne nd

lemma preZ {e : Q} {i : I} (hi : Incident P e (z i)) :
    P e=P (z i) ∨ marked y z univ (P e) ∧ P (P e)=P (z i) := by
  rcases hi with rfl|hi
  · exact Or.inl rfl
  exact Or.inr ⟨⟨i,mem_univ _,Or.inr hi⟩,congrArg P hi⟩

lemma postZ {f v : Q} {i : I} (hi : Incident P f (z i)) (hn : z i ≠ v) :
    f=P.symm (z i) ∨ P (P.symm (z i))=f ∧ f ≠ v := by
  rcases hi with h|h
  · exact Or.inr ⟨(P.apply_symm_apply _).trans h.symm,h.symm ▸ hn⟩
  exact Or.inl (P.eq_symm_apply.mpr h)

lemma rightFar (i : I) (h : i ≠ j) : P.symm (z i) ≠ P (z j) :=
  fun eq => (s.far j i h.symm) (P.eq_symm_apply.mp eq.symm)

lemma afterRoot {f : Q} (hf : f ∈ U) {i : I} (hi : Incident P f (z i)) : ¬ Gap P U (P r) f := by
  have h : i ≠ j := fun e => s.nofirst hf (e ▸ hi)
  have ho := s.root i _ (Or.inr (Or.inr rfl))
  exact s.barrier (Or.inl rfl) (s.postZ hi ho.2.2.symm)
    (s.noRoot (Or.inr (Or.inr rfl))) (s.noMark i).2
    (s.buffer i h _ (Or.inr (Or.inr rfl))).2 (Or.inr (s.rightFar i h))

lemma beforeRoot {e : Q} (he : e ∈ U) {i : I} (hi : Incident P e (z i)) : ¬ Gap P U e r := by
  have h : i ≠ j := fun a => s.nofirst he (a ▸ hi)
  exact s.barrier (s.preZ hi) (Or.inl rfl) (s.noMark i).1 (s.noRoot (Or.inl rfl))
    (s.buffer i h _ (Or.inl rfl)).1.symm
    (Or.inl (fun eq => s.far i j h (P.eq_symm_apply.mp eq)))

lemma separated {e f : Q} (he : e ∈ U) (hf : f ∈ U) (ne : e ≠ f)
    {i l : I} (hi : Incident P e (z i)) (hl : Incident P f (z l)) : ¬ Gap P U e f := by
  have h : i ≠ l := fun a => ne (inc_unique (s.missing l).2 he hf (a ▸ hi) hl)
  have hn : z l ≠ P e := by
    unfold Incident at hi
    have hx := s.apart i l h (z i) (Or.inr (Or.inr rfl))
    have hz := s.side i l h (z l) (Or.inr (Or.inr rfl))
    grind only
  exact s.barrier (s.preZ hi) (s.postZ hl hn) (s.noMark i).1 (s.noMark l).2
    (fun eq => s.far i l h (P.eq_symm_apply.mp eq))
    (Or.inr (s.rightFar l (fun a => s.nofirst hf (a ▸ hl))))

end Frame
end HamOdd.Thin

end

section

namespace HamOdd.Thin
open Equiv Finset
variable {Q I : Type} [Fintype Q] {P : Perm Q} {U : Finset Q} {r : Q}

structure Ordered (P : Perm Q) (U : Finset Q) (r : Q) (L : List Q) : Prop where
  sorted : (r :: P r :: L).Pairwise (fun u v => place P r u < place P r v)
  mem : ∀ v, v ∈ r :: P r :: L ↔ v ∈ U
  len : L.length + 2 = U.card

lemma ordered_exists (hp : P.IsCycleOn Set.univ) (hn : 1 < Fintype.card Q)
    (hr : r ∈ U) (hpr : P r ∈ U) : ∃ L, Ordered P U r L := by
  let _ : LinearOrder Q := LinearOrder.lift' (place P r) (place_injective hp r)
  let T := (U.erase r).erase (P r)
  let L := T.sort (· ≤ ·)
  have hs : L.Pairwise (fun u v => place P r u < place P r v) :=
    (sortedLT_sort T).pairwise
  have hm (v : Q) : v ∈ L ↔ v ≠ P r ∧ v ≠ r ∧ v ∈ U := by
    simp [L,T]
  have h0 := place_self hp r
  have h1 := place_next hp r hn
  have ne : P r ≠ r := by grind only
  have high (v : Q) (hv : v ∈ L) : 1 < place P r v := by
    obtain ⟨n₁,n₂,_⟩ := (hm v).mp hv
    have n₁' : place P r v ≠ place P r (P r) := fun e => n₁ (place_injective hp r e)
    have n₂' : place P r v ≠ place P r r := fun e => n₂ (place_injective hp r e)
    omega
  refine ⟨L,?_,?_,?_⟩
  · rw [List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,hs⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      have := high _ h
      omega
    intro v hv
    rw [h1]
    exact high _ hv
  · intro v
    rw [List.mem_cons,List.mem_cons,hm]
    grind only
  · have a := card_erase_add_one hr
    have b := card_erase_add_one (mem_erase.mpr ⟨ne,hpr⟩ : P r ∈ U.erase r)
    rw [show L.length = T.card from length_sort _]
    unfold T
    omega

lemma gap_of_rank (hp : P.IsCycleOn Set.univ) {e f : Q} {n : ℕ}
    (h : place P r e < n) (hn : n ≤ Fintype.card Q) (hf : (P^n) r=f)
    (empty : ∀ a ∈ U, place P r e < place P r a → n ≤ place P r a) : Gap P U e f := by
  have shift (i : ℕ) : (P^i) (P e) = (P^(place P r e + 1 + i)) r := by
    rw [add_comm _ i,pow_add,Perm.mul_apply,pow_succ',Perm.mul_apply,pow_place hp]
  refine ⟨n-(place P r e + 1),?_,?_⟩
  · rw [shift,Nat.add_sub_of_le h]
    exact hf
  · intro i hi ha
    rw [shift] at ha
    have h' : place P r e + 1 + i < n := by omega
    have eq := place_pow hp r (h'.trans_le hn)
    have := empty _ ha (by rw [eq]; omega)
    omega

lemma next_gap (hp : P.IsCycleOn Set.univ) {w : List Q}
    (hs : w.Pairwise (fun u v => place P r u < place P r v))
    (hm : ∀ v, v ∈ w ↔ v ∈ U) {i : ℕ} (hi : i + 1 < w.length) :
    Gap P U w[i] w[i+1] := by
  have ord := List.pairwise_iff_getElem.mp hs
  have he : i < w.length := by omega
  refine gap_of_rank hp (ord i (i+1) he hi (by omega)) (place_lt hp _ _).le
    (pow_place hp _ _) ?_
  intro a ha h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((hm _).mpr ha)
  rcases lt_trichotomy j i with hlt|rfl|hgt
  · have := ord j i hj he hlt
    omega
  · omega
  rcases eq_or_lt_of_le (show i+1 ≤ j by omega) with rfl|hlt
  · exact le_refl _
  exact (ord _ _ hi hj hlt).le

lemma last_gap (hp : P.IsCycleOn Set.univ) {w : List Q}
    (hs : w.Pairwise (fun u v => place P r u < place P r v))
    (hm : ∀ v, v ∈ w ↔ v ∈ U) {i : ℕ} (hi : i < w.length) (h : w.length = i+1) :
    Gap P U w[i] r := by
  refine gap_of_rank hp (place_lt hp r _) (le_refl _) (pow_size hp r) ?_
  intro a ha e
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((hm _).mpr ha)
  rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl|hlt
  · omega
  have := List.pairwise_iff_getElem.mp hs j i hj hi hlt
  omega

namespace Ordered
variable {L : List Q} (o : Ordered P U r L)
include o

omit [Fintype Q] in
lemma nodup : L.Nodup :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp o.sorted).2).2.imp
    (fun h e => (Nat.ne_of_lt h) (congrArg (place P r) e))

omit [Fintype Q] in
lemma incl {e : Q} (h : e ∈ L) : e ∈ U := (o.mem _).mp (by simp [h])

lemma isolated [Fintype I] {x y z : I → Q} {j : I}
    (hp : P.IsCycleOn Set.univ) (s : Frame P U x y z j r)
    (changed : Q → Bool) (hc : ∀ e, changed e = true → ∃ i, Incident P e (z i)) :
    ∀ t (ht : t < L.length), changed L[t] = true →
      0 < t ∧ t+1 < L.length ∧ ∀ h : t+1 < L.length, changed L[t+1] = false := by
  intro t ht hch
  obtain ⟨i,hi⟩ := hc _ hch
  have he := o.incl (List.getElem_mem ht)
  refine ⟨?_,?_,?_⟩
  · by_contra! eq
    obtain rfl := Nat.eq_zero_of_le_zero eq
    have gap := next_gap hp o.sorted o.mem (i := 1) (by simp; omega)
    exact s.afterRoot he hi (by simpa using gap)
  · by_contra! eq
    have gap := last_gap hp o.sorted o.mem (i := t+2) (by simp; omega) (by simp; omega)
    exact s.beforeRoot he hi (by simpa only [List.getElem_cons_succ] using gap)
  · intro h
    by_contra! h'
    obtain ⟨l,hl⟩ := hc L[t+1] (by simpa using h')
    have hf := o.incl (List.getElem_mem h)
    have ne : L[t] ≠ L[t+1] := fun e => (show t ≠ t+1 by omega) (o.nodup.getElem_inj_iff.mp e)
    have gap := next_gap hp o.sorted o.mem (i := t+2) (by simp; omega)
    exact s.separated he hf ne hi hl (by simpa only [List.getElem_cons_succ] using gap)

end Ordered
end HamOdd.Thin

end

section

namespace HamOdd.Thin
open Equiv Finset
variable {Q I : Type} {ℓ : ℕ} [NeZero ℓ]

lemma one_two (hl : 3 ≤ ℓ) :
    (1 : Fin ℓ).val = 1 ∧ (2 : Fin ℓ).val = 2 ∧ (-1 : Fin ℓ).val = ℓ-1 := by
  have h1 : (1 : Fin ℓ).val = 1 := Nat.mod_eq_of_lt (show 1 < ℓ by omega)
  have h2 : (2 : Fin ℓ).val = 2 := Nat.mod_eq_of_lt (show 2 < ℓ by omega)
  have ne : (1 : Fin ℓ) ≠ 0 := by
    intro eq
    rw [eq,Fin.val_zero] at h1
    omega
  exact ⟨h1,h2,by rw [Fin.val_neg,ite_eq_right ne,h1]⟩

lemma noEven (hl : 3 ≤ ℓ) (t : ℕ) : ¬ evenSlot ℓ (rowChoice ℓ false t).val := by
  by_cases e : Even t <;> simp [rowChoice,e,evenSlot,Nat.mod_eq_of_lt (show 1 < ℓ by omega)]

lemma noOdd (hl : 3 ≤ ℓ) (ho : Odd ℓ) (b k : Bool) (t : ℕ)
    (eq : b = true ↔ (k=true ↔ Even t)) : ¬ oddSlot ℓ k (rowChoice ℓ b t).val := by
  obtain ⟨_,_,h3⟩ := one_two hl
  rw [Nat.odd_iff] at ho
  cases b <;> cases k <;> by_cases e : Even t <;>
    simp [rowChoice,e,oddSlot,h3,Nat.odd_iff] at * <;> omega

variable [Fintype I] {P : Perm Q} {U : Finset Q} {r : Q} {L : List Q}
  {x y z : I → Q} {j : I}

lemma slots [Fintype Q] (hp : P.IsCycleOn Set.univ) (s : Frame P U x y z j r)
    (o : Ordered P U r L) (hl : 3 ≤ ℓ) (ho : Odd ℓ) :
    ∃ (skip : I → Bool) (color : Q → Fin ℓ) (changed : Q → Bool),
    (∀ t (ht : t < L.length), color L[t] = rowChoice ℓ (changed L[t]) t) ∧
    (∀ t (ht : t < L.length), changed L[t] = true →
      0 < t ∧ t+1 < L.length ∧ ∀ h : t+1 < L.length, changed L[t+1] = false) ∧
    (∀ e ∈ L, ∀ i, ((e=x i ∨ P e=x i ∨ e=y i ∨ P e=y i) → ¬evenSlot ℓ (color e).val) ∧
      ((e=z i ∨ P e=z i ∨ e=y i ∨ P e=y i) → ¬oddSlot ℓ (skip i) (color e).val)) := by
  classical
  let skip := fun i => decide (∃ e ∈ U, Incident P e (y i) ∧ ¬Even (L.idxOf e))
  let changed := fun e => decide (∃ i, Incident P e (z i) ∧ (skip i = true ↔ Even (L.idxOf e)))
  let color := fun e => rowChoice ℓ (changed e) (L.idxOf e)
  have ch (e : Q) : changed e = true ↔
      ∃ i, Incident P e (z i) ∧ (skip i = true ↔ Even (L.idxOf e)) := decide_eq_true_iff
  have zch (e : Q) (h : changed e = true) : ∃ i, Incident P e (z i) := by
    obtain ⟨i,hi,_⟩ := (ch e).mp h
    exact ⟨i,hi⟩
  have plain (e : Q) (he : e ∈ U) (i : I) (h : Incident P e (x i) ∨ Incident P e (y i)) :
      changed e = false := by
    by_contra! h'
    obtain ⟨l,hl⟩ := zch _ (by simpa using h')
    exact h.elim (s.noXY he hl i).1 (s.noXY he hl i).2
  refine ⟨skip,color,changed,?_,o.isolated hp s changed zch,?_⟩
  · intro t ht
    unfold color
    rw [o.nodup.idxOf_getElem t ht]
  intro e he i
  have h := o.incl he
  constructor
  · intro hx
    have hc := plain e h i (by unfold Incident; tauto)
    unfold color
    rw [hc]
    exact noEven hl _
  intro hz
  apply noOdd hl ho
  have h' : Incident P e (z i) ∨ Incident P e (y i) := by unfold Incident; tauto
  rcases h' with iz | iy
  · rw [ch]
    constructor
    · rintro ⟨l,il,eq⟩
      obtain rfl := s.onlyZ iz il
      exact eq
    exact fun h => ⟨i,iz,h⟩
  have eq : skip i = true ↔ ¬Even (L.idxOf e) := by
    unfold skip
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨f,hf,if',nf⟩
      exact (inc_unique (s.missing i).1 hf h if' iy) ▸ nf
    exact fun ne => ⟨e,h,iy,ne⟩
  rw [plain e h i (Or.inr iy),eq]
  by_cases a : Even (L.idxOf e) <;> simp [a]
end HamOdd.Thin

end

section

namespace HamOdd
open Equiv Finset Thin
variable {Q I : Type} [Fintype Q] [Fintype I] [Nonempty I]

theorem forward_flat (ℓ : ℕ) [NeZero ℓ] (hl : 3 ≤ ℓ) (ho : Odd ℓ)
    (P : Perm Q) (p : I → Perm Q) (hp : P.IsCycleOn Set.univ)
    (hj : ∀ i,(p i).IsCycleOn Set.univ)
    (dis : ∀ i v,p i v ≠ P v ∧ p i v ≠ P⁻¹ v)
    (hn : 3^(Fintype.card I + 1) ≤ Fintype.card Q) :
    ∃ F : FlatPlan ℓ P p, ∀ i, p i (F.x i)=F.y i ∧ p i (F.y i)=F.z i := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨x,r,hx⟩ := Place.triples P hp p hj j hn
  let y := fun i => p i (x i)
  let z := fun i => p i (y i)
  have h9 := Place.size j hn
  have anti (a : Q) := (Place.lengths hp h9 a).2.1
  obtain ⟨U,hd,hu,hm,hlab,ht,hc⟩ := chooseEdges P hp anti x y z hx.toSeparate (z j) univ
  have s : Frame P U x y z j r := {
    toSpaced := hx
    fixed := fun a => (Place.lengths hp h9 a).1
    zero := hd
    missing := fun i => hm i (mem_univ _)
    labels := hlab
    touch := fun i => ht i (mem_univ _)
    dist := fun i => dis i (y i)
  }
  obtain ⟨L,hL⟩ := ordered_exists hp (by omega) s.roots.1 s.roots.2
  obtain ⟨skip,color,changed,cols,isolated,safe⟩ := slots hp s hL hl ho
  refine ⟨{
    r := r
    U := L
    x := x
    y := y
    z := z
    skip := skip
    color := color
    changed := changed
    sep := s.toSeparate
    order := fun i => Or.inl ⟨rfl,rfl⟩
    spare := ?_
    sorted := hL.sorted
    len := ?_
    connected := ?_
    cols := cols
    isolated := isolated
    safe := safe
  },fun _ => ⟨rfl,rfl⟩⟩
  · intro i a ha
    have root (v : Q) (hv : v=r ∨ v=P r ∨ v=P (P r)) : a ≠ v := by
      have := s.root i v hv
      grind only
    exact ⟨root _ (Or.inl rfl),root _ (Or.inr (Or.inl rfl)),root _ (Or.inr (Or.inr rfl))⟩
  · rw [card_univ] at hu
    have := hL.len
    omega
  · intro f hf hr
    refine hc f (fun e he => hf e ((hL.mem _).mpr he)) ?_
    rintro _ _ ⟨i,_,rfl,h|h⟩
    · rw [h]
      exact (hr i).1
    · rw [h]
      exact (hr i).1.trans (hr i).2

theorem flat_exists (ℓ : ℕ) [NeZero ℓ] (hl : 3 ≤ ℓ) (ho : Odd ℓ)
    (P : Perm Q) (p : I → Perm Q) (hp : P.IsCycleOn Set.univ)
    (hj : ∀ i,(p i).IsCycleOn Set.univ)
    (dis : ∀ i v,p i v ≠ P v ∧ p i v ≠ P⁻¹ v)
    (hn : 3^(Fintype.card I + 1) ≤ Fintype.card Q) :
    Nonempty (FlatPlan ℓ P p) :=
  ⟨(forward_flat ℓ hl ho P p hp hj dis hn).choose⟩

end HamOdd

end

section


namespace HamOdd.FlatPlan
open Equiv
open scoped Fin.CommRing
variable {ℓ : ℕ} [NeZero ℓ]

def height (b : Bool) (j : ℕ) : ℤ :=
  if b then (if Even j then 2 else -1) else (if Even j then 0 else 1)

lemma height_cast (b : Bool) (j : ℕ) : (height b j : Fin ℓ) = rowChoice ℓ b j := by
  cases b <;> by_cases h : Even j <;> simp [height,rowChoice,h]

lemma height_step (a b : Bool) (j : ℕ) (h : a=true → b=false) :
    height b (j+1) = height a j + 1 ∨ height a j = height b (j+1) + 1 := by
  cases a <;> cases b <;> by_cases z : Even j <;>
    norm_num [height,Nat.even_add_one,z] at *

omit [NeZero ℓ] in
lemma sub_value (a b : Fin ℓ) : (a-b).val = if b.val ≤ a.val then a.val-b.val else ℓ-b.val+a.val := by
  split
  next h => exact Fin.sub_val_of_le h
  next h => rw [Fin.val_sub,Nat.mod_eq_of_lt (by omega)]

def baseSlot (ℓ : ℕ) [NeZero ℓ] (b : Bool) : Fin ℓ := if b then 2 else 1

lemma active_slot (hl : 3 ≤ ℓ) (ho : Odd ℓ) (b : Bool) (j : Fin ℓ)
    (h : Active (baseSlot ℓ b) j) :
    ((EvenAt (baseSlot ℓ b) j ↔ b=true) → evenSlot ℓ j.val) ∧
    (¬ (EvenAt (baseSlot ℓ b) j ↔ b=true) → oddSlot ℓ b j.val) := by
  obtain ⟨h1,h2,_⟩ := Thin.one_two hl
  rw [Nat.odd_iff] at ho
  have hj := j.isLt
  cases b <;>
    simp only [Active,baseSlot,EvenAt,evenSlot,oddSlot,sub_value,Bool.false_eq_true,
      ite_false,ite_true,iff_false,iff_true,h1,h2,Nat.even_iff,Nat.odd_iff] at * <;>
    split at h <;> split_ifs <;> omega

variable {H I : Type} [Fintype H] [Fintype I] {P : Perm H} {p : I → Perm H}
    (F : FlatPlan ℓ P p)

def flag (j : ℕ) : Bool :=
  if h : j < F.U.length then F.changed F.U[j] else false

def levels (j : ℕ) : ℤ := height (F.flag j) j

lemma at_zero : F.levels 0 = 0 := by
  suffices h : F.flag 0 = false by simp [levels,h,height]
  unfold flag
  split
  next h =>
    by_contra! e
    exact (Nat.lt_irrefl _) (F.isolated 0 h (by simpa using e)).1
  rfl

lemma at_end (h : Even F.U.length) : F.levels F.U.length = 0 := by
  simp [levels,flag,height,h]

lemma by_one (j : ℕ) (hj : j < F.U.length) :
    F.levels (j+1) = F.levels j + 1 ∨ F.levels j = F.levels (j+1) + 1 := by
  apply height_step
  intro h
  rw [flag,dite_eq_left hj] at h
  have hf := F.isolated _ hj h
  rw [flag,dite_eq_left hf.2.1]
  exact hf.2.2 _

lemma at_edge (j : ℕ) (hj : j < F.U.length) : F.color F.U[j] = (F.levels j : Fin ℓ) := by
  rw [F.cols,levels,height_cast,flag,dite_eq_left hj]

end HamOdd.FlatPlan

end

section

namespace HamOdd
open Equiv
open scoped Fin.CommRing
variable {ℓ k : ℕ} [NeZero ℓ] {H Q : Type}

namespace FlatPlan

def liftPlan [Fintype H] (m : Fin k) (p : Fin k → Perm H)
    (F : FlatPlan ℓ (p m) (fun i : {a : Fin k // a ≠ m} => p i)) : Layout ℓ p where
  main := m
  x i := if h : i ≠ m then F.x ⟨i,h⟩ else F.r
  base i := if h : i ≠ m then baseSlot ℓ (F.skip ⟨i,h⟩) else 0
  first i := if h : i ≠ m then F.skip ⟨i,h⟩ else true
  U := F.U
  color := F.color
  level := F.levels

variable [Fintype H] {m : Fin k} {p : Fin k → Perm H}
    (F : FlatPlan ℓ (p m) (fun i : {a : Fin k // a ≠ m} => p i))

lemma main_eq :
    (liftPlan m p F).x m = F.r ∧ (liftPlan m p F).y m = p m F.r ∧
      (liftPlan m p F).z m = p m (p m F.r) := by
  simp [Layout.z,Layout.y,liftPlan]

variable (hf : ∀ i : {a : Fin k // a ≠ m}, p i (F.x i)=F.y i ∧ p i (F.y i)=F.z i)
include hf

lemma rest_eq (i : Fin k) (h : i ≠ m) :
    (liftPlan m p F).x i = F.x ⟨i,h⟩ ∧ (liftPlan m p F).y i = F.y ⟨i,h⟩ ∧
      (liftPlan m p F).z i = F.z ⟨i,h⟩ := by
  have hx : (liftPlan m p F).x i = F.x ⟨i,h⟩ := by simp [liftPlan,h]
  have hy : (liftPlan m p F).y i = F.y ⟨i,h⟩ := by
    rw [Layout.y,hx]
    exact (hf ⟨i,h⟩).1
  refine ⟨hx,hy,?_⟩
  rw [Layout.z,hy]
  exact (hf ⟨i,h⟩).2

lemma lift_sep (hp : (p m).IsCycleOn Set.univ) (hn : 9 ≤ Fintype.card H) :
    Separate (liftPlan m p F).x (liftPlan m p F).y (liftPlan m p F).z := by
  obtain ⟨mx,my,mz⟩ := F.main_eq
  constructor
  · intro i
    by_cases hi : i=m
    · subst i
      rw [mx,my,mz]
      exact ⟨(Place.lengths hp hn F.r).1.symm,(Place.lengths hp hn F.r).2.1.symm,
        (Place.lengths hp hn (p m F.r)).1.symm⟩
    obtain ⟨ix,iy,iz⟩ := F.rest_eq hf i hi
    rw [ix,iy,iz]
    exact F.sep.distinct _
  intro i l ne a ha
  by_cases hi : i=m
  · subst i
    obtain ⟨lx,ly,lz⟩ := F.rest_eq hf l ne.symm
    rw [mx,my,mz] at ha
    rw [lx,ly,lz]
    have f := F.spare ⟨l,ne.symm⟩ a
    grind only
  obtain ⟨ix,iy,iz⟩ := F.rest_eq hf i hi
  rw [ix,iy,iz] at ha
  by_cases hl : l=m
  · subst l
    rw [mx,my,mz]
    exact F.spare _ a ha
  obtain ⟨lx,ly,lz⟩ := F.rest_eq hf l hl
  rw [lx,ly,lz]
  exact F.sep.apart ⟨i,hi⟩ ⟨l,hl⟩ (fun h => ne (congrArg Subtype.val h)) a ha

lemma lift_spare (hl : 3 ≤ ℓ) (ho : Odd ℓ) (e : H) (he : e ∈ F.U)
    (i : Fin k) (hi : i ≠ m) :
    ¬(liftPlan m p F).through i e (F.color e) ∧
      ¬(liftPlan m p F).through i (p m e) (F.color e) := by
  obtain ⟨ix,iy,iz⟩ := F.rest_eq hf i hi
  have ib : (liftPlan m p F).base i = baseSlot ℓ (F.skip ⟨i,hi⟩) := by simp [liftPlan,hi]
  have if' : (liftPlan m p F).first i = F.skip ⟨i,hi⟩ := by simp [liftPlan,hi]
  obtain ⟨hx,hz⟩ := F.safe e he ⟨i,hi⟩
  have aux (a : H) (ha : a=e ∨ a=p m e) : ¬(liftPlan m p F).through i a (F.color e) := by
    simp only [Layout.through,Layout.Left,Layout.Right,ix,iy,iz,ib,if']
    rintro (⟨⟨h,b⟩,g⟩ | ⟨⟨h,b⟩,g⟩)
    · exact hx (by grind only) ((active_slot hl ho _ _ h).1 b)
    · exact hz (by grind only) ((active_slot hl ho _ _ h).2 b)
  exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩

lemma lift_conn (π : H → Q) (hπ : Function.Surjective π) (f : Q → ℤ)
    (he : ∀ e ∈ F.U, f (π e) = f (π (p m e)))
    (hi : ∀ i, f (π ((liftPlan m p F).x i)) = f (π ((liftPlan m p F).y i)) ∧
      f (π ((liftPlan m p F).y i)) = f (π ((liftPlan m p F).z i))) :
    ∀ a b, f a=f b := by
  have hm := hi m
  obtain ⟨mx,my,mz⟩ := F.main_eq
  rw [mx,my,mz] at hm
  intro a b
  obtain ⟨u,rfl⟩ := hπ a
  obtain ⟨v,rfl⟩ := hπ b
  refine F.connected (fun e => f (π e)) ?_ ?_ u v
  · intro e h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact hm.1
    · exact hm.2
    exact he _ h
  · rintro ⟨i,h⟩
    obtain ⟨ix,iy,iz⟩ := F.rest_eq hf i h
    have h' := hi i
    rw [ix,iy,iz] at h'
    exact h'

end FlatPlan

theorem layout_zero [AddCommGroup H] [Fintype H] [Fintype Q] (π : H → Q)
    (p : Fin k → Perm H) (hk : 2 ≤ k) (hn : 3^k ≤ Fintype.card Q)
    (ho : Odd (Fintype.card Q)) (hl : 3 ≤ ℓ) (hol : Odd ℓ)
    (hπ : Function.Bijective π) (hp : ∀ i,(p i).IsCycleOn Set.univ)
    (hd : ∀ i j, i≠j → ∀ x,p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x) :
    ∃ D : Layout ℓ p, D.Valid 0 π := by
  let m : Fin k := ⟨0,by omega⟩
  let I := {a : Fin k // a ≠ m}
  have ci : Fintype.card I = k-1 := by
    simp [I]
  have ck : Fintype.card I + 1 = k := by omega
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have cq := Fintype.card_of_bijective hπ
  have hpow : 3^(Fintype.card I + 1) ≤ Fintype.card H := by rw [ck,cq]; exact hn
  have h9 : 9 ≤ Fintype.card H := (Nat.pow_le_pow_right (by decide : 0<3) hk).trans
    (hn.trans_eq cq.symm)
  obtain ⟨F,hf⟩ := forward_flat ℓ hl hol (p m) (fun i : I => p i)
    (hp m) (fun i => hp i) (fun i => hd _ _ i.property.symm) hpow
  have count : F.U.length + 2*k + 1 = Fintype.card Q := by
    have len : F.U.length + 2*Fintype.card I + 3 = Fintype.card H := F.len
    omega
  have even : Even F.U.length := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at ho
    omega
  refine ⟨FlatPlan.liftPlan m p F,{
    firstBase := by simp [FlatPlan.liftPlan]
    firstEven := by simp [FlatPlan.liftPlan]
    leave := fun h => (h rfl).elim
    sep := F.lift_sep hf (hp m) h9
    sorted := ?_
    count := count
    conn := F.lift_conn hf π hπ.2
    start := F.at_zero
    stop := F.at_end even
    step := F.by_one
    edge := F.at_edge
    spare := fun e he i hi => F.lift_spare hf hl hol e he i hi
  }⟩
  have ex := F.main_eq.1
  change ((FlatPlan.liftPlan m p F).x m :: p m ((FlatPlan.liftPlan m p F).x m) :: F.U).Pairwise
    (fun u v => place (p m) ((FlatPlan.liftPlan m p F).x m) u <
      place (p m) ((FlatPlan.liftPlan m p F).x m) v)
  rw [ex]
  exact F.sorted

end HamOdd

end

section


namespace HamOdd
open Equiv HamDecomp
variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q] [Fintype H] [Fintype Q]
  {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H} {τ : H} {π : H →+ Q} {D : Layout ℓ p}

omit [AddCommGroup Q] in
lemma Layout.Valid.main_conn {φ : H → Q} (d : D.Valid τ φ)
    (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ) : HorizConn τ p D.mark D.main := by
  intro f keep left right
  let F : H → Vec ℓ := fun a j => f (j,a)
  have h : D.WalkRule F := by
    constructor
    · intro a j hx hy
      apply keep _ hx
      intro v eq hv
      rw [d.lifted hv] at eq
      obtain ⟨r,s⟩ := Prod.mk.inj eq
      have ve : v=(j-1,a) := Prod.ext (eq_sub_iff_add_eq.mpr r) s
      exact hy (ve ▸ hv)
    · intro a j hv
      have u := left (j,a) hv
      have v := right (j,a) hv
      rw [d.lifted hv] at u
      rw [d.lifted_other hv] at v
      exact ⟨u,v⟩
  rintro ⟨j,x⟩ ⟨t,y⟩
  exact (d.uniform_main h hp hl x j).trans (d.uniform_main h hp hl y t).symm

lemma Layout.Valid.finish (d : D.Valid τ π) (G : SimpleGraph (Fin ℓ × H))
    (hl : 3 ≤ ℓ) (ho : Odd ℓ) (hc : 3 ≤ Fintype.card H)
    (hs : Function.Surjective π) (hk : π.ker = AddSubgroup.zmultiples τ)
    (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (hd : ∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x)
    (hg : ∀ x y, G.Adj x y ↔ (y = nextH τ x ∨ x = nextH τ y) ∨
      (x.1 = y.1 ∧ ∃ i, p i x.2 = y.2 ∨ p i y.2 = x.2)) :
    PermDecomp G (k+1) := by
  apply switch τ p G D.mark hl hc hp hd hg (d.legal hp hl) _ (d.vertical hp hl ho hs hk)
  intro i
  by_cases e : i = D.main
  · subst i
    exact d.main_conn hp hl
  exact d.side_conn hp hl ho e

def TwistedPlanExists : Prop :=
  ∀ (H Q : Type) [AddCommGroup H] [Fintype H] [AddCommGroup Q] [Fintype Q]
    (ℓ : ℕ) [NeZero ℓ] (τ : H) (π : H →+ Q) (k : ℕ)
    (p : Fin k → Equiv.Perm H), τ ≠ 0 →
    2 ≤ k → Odd (Fintype.card Q) → 3^k ≤ Fintype.card Q →
    Odd (Fintype.card H) → 3 ≤ ℓ → Odd ℓ →
    Function.Surjective π → π.ker = AddSubgroup.zmultiples τ →
    (∀ i, (p i).IsCycleOn Set.univ) →
    (∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x) →
    (∀ i x, π (p i x) ≠ π x ∧ π (p i x) ≠ π ((p i)⁻¹ x)) →
    ∃ D : Layout ℓ p, D.Valid τ π

lemma merge_of_plan (tw : TwistedPlanExists) : MergeH := by
  intro H Q _ _ _ _ ℓ _ τ π k p G hk ho hn hh hl hl' hs hk' hp hd he hg
  have hq : 3 ≤ Fintype.card Q := by
    have hw : 3^1 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hc := hq.trans (Fintype.card_le_of_surjective _ hs)
  by_cases t : τ=0
  · subst τ
    have hinj : Function.Injective π := by
      rw [← AddMonoidHom.ker_eq_bot_iff,hk']
      simp
    obtain ⟨D,h⟩ := layout_zero π p hk hn ho hl hl' ⟨hinj,hs⟩ hp hd
    exact h.finish G hl hl' hc hs hk' hp hd hg
  obtain ⟨D,h⟩ := tw H Q ℓ τ π k p t hk ho hn hh hl hl' hs hk' hp hd he
  exact h.finish G hl hl' hc hs hk' hp hd hg

end HamOdd

end
