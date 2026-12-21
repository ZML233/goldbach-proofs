import Conjectures.AntimagicGraphs.HighMaxDegreeYilma.Plan
namespace Hub19
open Finset Classical SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {p : V → V}

def restEdges (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V) :=
  G.edgeFinset \ (rest r).image (line p)

def side (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V) (v : V) :=
  (restEdges G r p).filter fun e => v ∈ e

theorem Plan.inj (P : Plan G r p) : Set.InjOn (line p) (rest r) := by
  intro x hx y hy he
  rcases Sym2.eq_iff.mp he with h|h
  · exact h.1
  · exact (P.no_back hx hy h.2 h.1.symm).elim

theorem Plan.sub (P : Plan G r p) : (rest r).image (line p) ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (P.adj _ hx))

theorem Plan.eval (P : Plan G r p) (v : V) (f : Sym2 V → ℕ) (L : V → ℕ)
    (hf : ∀ x ∈ rest r, f (line p x) = L x) :
    (∑ e ∈ G.incidenceFinset v, f e) =
      (∑ e ∈ side G r p v, f e) + ((if v = r then 0 else L v) + ∑ x ∈ kids p r v, L x) := by
  have e : G.incidenceFinset v = G.edgeFinset.filter fun e => v ∈ e := by
    ext w
    rw [mem_incidenceFinset,mem_filter,mem_edgeFinset]
    rfl
  have a : restEdges G r p ∪ (rest r).image (line p) = G.edgeFinset :=
    sdiff_union_of_subset P.sub
  rw [e,sum_filter,←a,sum_union (show Disjoint (restEdges G r p) ((rest r).image (line p)) from Finset.sdiff_disjoint),sum_image P.inj,side,sum_filter]
  congr 1
  calc
    _ = ∑ x ∈ rest r, ((if x = v then L x else 0) + if p x = v then L x else 0) := by
      apply sum_congr rfl
      intro x hx
      have hne := (P.adj x hx).ne
      rw [hf _ hx]
      simp only [line,Sym2.mem_iff]
      split_ifs <;> grind
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',kids,sum_filter]
      by_cases h : v = r <;> simp [h]

theorem Plan.count (P : Plan G r p) (v : V) :
    (side G r p v).card + ((if v = r then 0 else 1) + (kids p r v).card) = G.degree v := by
  simpa using (P.eval v (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)).symm

omit [Fintype V] [DecidableEq V] in
theorem low (D : Finset V) (L : V → ℕ) (hi : Set.InjOn L D) (hl : ∀ v ∈ D, 1 ≤ L v) :
    4*D.card ≤ (∑ v ∈ D, L v) + 6 := by
  let S := D.image L
  have e : 4*S.card ≤ (∑ i ∈ S, i) + 6 := by
    have h : (∑ _ ∈ S, (4 : ℕ)) ≤ ∑ i ∈ S,
        (i + (if i = 1 then 3 else 0) + (if i = 2 then 2 else 0) + if i = 3 then 1 else 0) := by
      apply sum_le_sum
      intro i hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      have := hl v hv
      split_ifs <;> omega
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      sum_ite_eq' S 1 (fun _ => 3),sum_ite_eq' S 2 (fun _ => 2),
      sum_ite_eq' S 3 (fun _ => 1)] at h
    split_ifs at h <;> omega
  simpa only [S,card_image_of_injOn hi,sum_image hi] using e

theorem cap_sum {E : Type} (D : Finset E) (c : E → ℕ) (m : ℕ) (hi : Set.InjOn c D)
    (hc : ∀ i ∈ D, 1 ≤ c i ∧ c i ≤ m) :
    (∑ i ∈ D, c i) ≤ D.card * m ∧ (2 ≤ D.card → (∑ i ∈ D, c i) < D.card * m) := by
  constructor
  · simpa using sum_le_sum (s := D) (fun i hi => (hc i hi).2)
  · intro h2
    have hh : ∃ i ∈ D, c i < m := by
      by_contra! h
      have : D.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hi hx hy
        ((le_antisymm (hc x hx).2 (h x hx)).trans (le_antisymm (h y hy) (hc y hy).2)))
      omega
    simpa using sum_lt_sum (s := D) (fun i hi => (hc i hi).2) hh

theorem Plan.out_eq (P : Plan G r p) (L : V → ℕ) (v : V) (hv : v ∈ rest r) :
    ∑ x ∈ kids p r v, L x = out G r p L v := by
  rw [P.kids_eq (mem_rest.mp hv),sum_filter,out]
  apply sum_congr rfl
  intro x _
  simp [eq_comm]

theorem Plan.hub_gap (P : Plan G r p) (hd : 4 ≤ G.degree r)
    (hc : (off G r).card ≤ 2) {L : V → ℕ} (hl : ∀ x ∈ rest r, 1 ≤ L x ∧ L x ≤ (rest r).card)
    (hi : Set.InjOn L (rest r)) (hb : Bound G r p L) (v : V) (hv : v ∈ rest r) :
    L v + out G r p L v ≤ (∑ x ∈ kids p r r, L x) ∧
      (L v + out G r p L v = ∑ x ∈ kids p r r, L x → (kids p r v).card ≤ 1) := by
  rw [P.hub]
  obtain ⟨a,b⟩ := hb _ hv
  have hsub : G.neighborFinset r ⊆ rest r :=
    fun _ h => mem_rest.mpr ((G.mem_neighborFinset _ _).mp h).ne.symm
  have lo (s : Finset V) (hs : s ⊆ G.neighborFinset r) :=
    low s L (hi.mono (show (s : Set V) ⊆ rest r from fun _ h => hsub (hs h)))
      (fun x h => (hl x (hsub (hs h))).1)
  have e := off_size G r
  have g := (hl v hv).2
  by_cases h : G.Adj r v
  · have hx := (G.mem_neighborFinset _ _).mpr h
    rw [ite_eq_left h] at b
    have ht := lo ((G.neighborFinset r).erase v) (erase_subset _ _)
    rw [card_erase_of_mem hx,card_neighborFinset_eq_degree] at ht
    have := sum_erase_add _ L hx
    omega
  · rw [ite_eq_right h] at b
    have ht := lo (G.neighborFinset r) (Subset.refl _)
    rw [card_neighborFinset_eq_degree] at ht
    omega

theorem small_numbers {α : Type} (A : Finset α) :
    ∃ c : α → ℕ, Set.InjOn c A ∧ ∀ x ∈ A, 1 ≤ c x ∧ c x ≤ A.card := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  refine ⟨fun x => if h : x ∈ A then (e ⟨x,h⟩).val+1 else 0,?_,?_⟩
  · intro x hx y hy h
    have hx' : x ∈ A := hx
    have hy' : y ∈ A := hy
    simp only [dite_eq_left hx',dite_eq_left hy',Nat.add_right_cancel_iff] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  · intro x hx
    dsimp only
    rw [dite_eq_left hx]
    exact ⟨by omega,(e ⟨x,hx⟩).isLt⟩

theorem cover_Icc {α : Type} (s : Finset α) (f : α → ℕ) (hi : Set.InjOn f s)
    (hs : ∀ a ∈ s, 1 ≤ f a ∧ f a ≤ s.card) :
    Set.BijOn f ↑s (Set.Icc 1 s.card) := by
  have he : s.image f = Icc 1 s.card := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact mem_Icc.mpr (hs _ ha)
    · rw [Nat.card_Icc,card_image_of_injOn hi]
      omega
  have h := congrArg (fun t : Finset ℕ => (t : Set ℕ)) he
  rw [coe_image,coe_Icc] at h
  exact ⟨fun a ha => hs a ha,hi,h.ge⟩

theorem Plan.decorate (P : Plan G r p) (c : Sym2 V → ℕ)
    (hi : Set.InjOn c (restEdges G r p))
    (hs : ∀ e ∈ restEdges G r p, 1 ≤ c e ∧ c e ≤ (restEdges G r p).card)
    (L : V → ℕ) (li : Set.InjOn L (rest r)) (ls : ∀ v ∈ rest r, 1 ≤ L v ∧ L v ≤ (rest r).card) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      (∀ e ∈ restEdges G r p, f e = c e) ∧
      (∀ x ∈ rest r, f (line p x) = (restEdges G r p).card + L x) := by
  let m := (restEdges G r p).card
  let g : (rest r) → Sym2 V := fun x => line p x
  have gi : Function.Injective g := fun a b h => Subtype.ext (P.inj a.property b.property h)
  let f := Function.extend g (fun x => m + L x.val) c
  have hf (e) (he : e ∈ restEdges G r p) : f e = c e := by
    exact Function.extend_apply' _ _ e (by
      rintro ⟨x,rfl⟩
      exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨_,x.property,rfl⟩))
  have ht (x) (hx : x ∈ rest r) : f (line p x) = m + L x :=
    gi.extend_apply (fun y => m + L y.val) c ⟨x,hx⟩
  have eq : m + (rest r).card = G.edgeFinset.card := by
    have := card_sdiff_add_card_eq_card P.sub
    rw [card_image_of_injOn P.inj] at this
    exact this
  have spl (e) (he : e ∈ G.edgeFinset) :
      (e ∈ restEdges G r p ∧ f e = c e ∧ 1 ≤ f e ∧ f e ≤ m) ∨
      ∃ x ∈ rest r, line p x = e ∧ f e = m + L x ∧ m < f e ∧ f e ≤ G.edgeFinset.card := by
    by_cases h : e ∈ (rest r).image (line p)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      right
      have := ls _ hx
      exact ⟨x,hx,rfl,ht _ hx,by rw [ht _ hx];omega,by rw [ht _ hx];omega⟩
    · have hh := mem_sdiff.mpr ⟨he,h⟩
      left
      exact ⟨hh,hf _ hh,by rw [hf _ hh];exact hs _ hh⟩
  refine ⟨f,?_,hf,ht⟩
  rw [←coe_edgeFinset]
  apply cover_Icc
  · intro e he d hd h
    rcases spl e he with ⟨a,b,_,u⟩|⟨x,hx,rfl,hf',u,_⟩ <;>
      rcases spl d hd with ⟨a',b',_,u'⟩|⟨y,hy,rfl,hf'',u',_⟩
    · exact hi a a' (b.symm.trans (h.trans b'))
    · omega
    · omega
    · exact congrArg _ (li hx hy (by omega))
  · intro e he
    rcases spl e he with ⟨_,_,a,b⟩|⟨_,_,_,_,a,b⟩ <;> omega

omit [Fintype V] [DecidableEq V] in
theorem lower6 (D : Finset V) (L : V → ℕ) (hi : Set.InjOn L D) (hl : ∀ v ∈ D, 1 ≤ L v) :
    6*D.card ≤ (∑ v ∈ D, L v) + 15 := by
  let S := D.image L
  have h : (∑ _ ∈ S, (6 : ℕ)) ≤ ∑ i ∈ S,
      (i + (if i = 1 then 5 else 0) + (if i = 2 then 4 else 0) + (if i = 3 then 3 else 0)
       + (if i = 4 then 2 else 0) + if i = 5 then 1 else 0) := by
    apply sum_le_sum
    intro i hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have := hl v hv
    split_ifs <;> omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h
  have step (i c : ℕ) : (∑ j ∈ S, if j = i then c else 0) ≤ c := by
    rw [sum_ite_eq' S i (fun _ => c)]
    split <;> omega
  have a := step 1 5
  have b := step 2 4
  have c := step 3 3
  have d := step 4 2
  have e := step 5 1
  have sl : 6*S.card ≤ (∑ i ∈ S, i)+15 := by omega
  simpa only [S,card_image_of_injOn hi,sum_image hi] using sl

theorem Plan.strict_zero (P : Plan G r p) (hd : 4 ≤ G.degree r)
    (hc : (off G r).card ≤ 2) {L : V → ℕ} (hl : ∀ x ∈ rest r, 1 ≤ L x ∧ L x ≤ (rest r).card)
    (hi : Set.InjOn L (rest r)) (hb : Bound G r p L)
    (ord : ∀ x ∈ rest r, ∀ y ∈ rest r, out G r p L x < out G r p L y → L x < L y)
    (v : V) (hv : v ∈ rest r)
    (hu : L v + out G r p L v = ∑ x ∈ kids p r r, L x) : False := by
  have hb' := (hb v hv).2
  have cn := off_size G r
  have hlv := (hl v hv).2
  have hk := (P.hub_gap hd hc hl hi hb v hv).2 hu
  let N := G.neighborFinset r
  have hn : N.card = G.degree r := card_neighborFinset_eq_degree _ _
  have hn' : N ⊆ rest r := fun _ h => mem_rest.mpr ((G.mem_neighborFinset _ _).mp h).ne.symm
  rw [P.hub] at hu
  change L v + out G r p L v = ∑ x ∈ N, L x at hu
  have ln := low N L (hi.mono hn') (fun i h => (hl i (hn' h)).1)
  have ho : 0 < out G r p L v := by omega
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (kids p r v).card = 1 by
    by_contra h
    have he := card_eq_zero.mp (show (kids p r v).card = 0 by omega)
    rw [←P.out_eq L v hv,he,sum_empty] at ho
    omega)
  have h0 : out G r p L v = L z := by rw [← P.out_eq L v hv,hz,sum_singleton]
  obtain ⟨hzz,hp⟩ := mem_filter.mp (show z ∈ kids p r v by rw [hz];simp)
  have nz : z ≠ v := by simpa [hp] using (P.adj z hzz).ne
  have hzr : ¬ G.Adj r z := fun h => mem_rest.mp hv (hp.symm.trans ((P.star z hzz).mpr h))
  have hz' := (hb z hzz).2
  rw [ite_eq_right hzr] at hz'
  have hcs : 0 < (off G r).card := card_pos.mpr ⟨z,mem_off.mpr ⟨mem_rest.mp hzz,hzr⟩⟩
  by_cases g : G.Adj r v
  · have hnv : v ∈ N := (G.mem_neighborFinset _ _).mpr g
    have hms : (N.erase v) ⊆ rest r := (erase_subset _ _).trans hn'
    have he := low _ L (hi.mono hms) (fun x hx => (hl x (hms hx)).1)
    rw [card_erase_of_mem hnv] at he
    have := sum_erase_add _ L hnv
    have a := ord z hzz v hv (by omega)
    omega
  · rw [ite_eq_right g] at hb'
    have nzN : z ∉ N := fun h => hzr ((G.mem_neighborFinset _ _).mp h)
    have nvN : v ∉ insert z N := by simp [Ne.symm nz,show v ∉ N by simpa [N] using g]
    have hs : insert v (insert z N) ⊆ rest r := insert_subset hv (insert_subset hzz hn')
    have dd := lower6 _ L (hi.mono hs) (fun x hx => (hl x (hs hx)).1)
    rw [card_insert_of_notMem nvN,card_insert_of_notMem nzN,
      sum_insert nvN,sum_insert nzN] at dd
    omega

def Magic (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∃ f : (Sym2 V → ℕ), Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)

theorem big (h : G.Connected) (hd : 4 ≤ G.degree r)
    (hdm : ∀ v, G.degree v ≤ G.degree r) (hc : (off G r).card ≤ 2) : Magic G := by
  obtain ⟨p,P⟩ := get_plan h hc
  let m := (restEdges G r p).card
  obtain ⟨c,ci,cs⟩ := small_numbers (restEdges G r p)
  let A := fun v => ∑ e ∈ side G r p v, c e
  let B := fun v => A v + (kids p r v).card * m
  have ac (v) : A v ≤ (side G r p v).card * m ∧
      (2 ≤ (side G r p v).card → A v < (side G r p v).card * m) :=
    cap_sum _ _ _ (ci.mono (filter_subset _ _)) fun e he => cs e (mem_filter.mp he).1
  have pc (v) (hv : v ∈ rest r) :
      (side G r p v).card + (1+(kids p r v).card) = G.degree v := by
    simpa [mem_rest.mp hv] using P.count v
  have hl (x) (hx : x ∈ rest r) (e : G.degree x = 1) : B x = 0 := by
    have := pc x hx
    have h₁ : (side G r p x).card = 0 := by omega
    have h₂ : (kids p r x).card = 0 := by omega
    have hh := (ac x).1
    simp [h₁] at hh
    simp [B,hh,h₂]
  have hp (x) (hx : x ∈ rest r) (e : G.degree x ≤ 2) (he : kids p r x = ∅)
      (y) (_ : y ∈ rest r) (hy : (kids p r y).Nonempty) : B x ≤ B y := by
    have := pc x hx
    have h₁ : (side G r p x).card ≤ 1 := by omega
    have h₂ : 1 ≤ (kids p r y).card := card_pos.mpr hy
    have ha := (ac x).1.trans (Nat.mul_le_mul_right m h₁)
    have hb := Nat.mul_le_mul_right m h₂
    simp [B,he]
    omega
  obtain ⟨L,⟨ls,li,lk,ord⟩,lb⟩ := P.sorted hd B hl hp
  obtain ⟨f,fb,hf,ht⟩ := P.decorate c ci cs L li ls
  let w := fun v => ∑ e ∈ G.incidenceFinset v, f e
  have ev (v) : w v = A v + ((if v = r then 0 else m+L v) +
      ((kids p r v).card * m + ∑ x ∈ kids p r v, L x)) := by
    unfold w
    rw [P.eval v f (fun x => m+L x) ht,sum_add_distrib,sum_const,smul_eq_mul]
    exact congrArg (· + _) (sum_congr rfl fun e he => hf _ (mem_filter.mp he).1)
  have wv (v) (hv : v ∈ rest r) : w v = B v + out G r p L v + L v + m := by
    rw [ev,ite_eq_right (mem_rest.mp hv),P.out_eq L v hv]
    unfold B
    omega
  have wr (v) (hv : v ∈ rest r) : w v < w r := by
    have a := pc v hv
    have b := hdm v
    have ⟨c₁,c₂⟩ := ac v
    have ⟨u,t⟩ := P.hub_gap hd hc ls li lb v hv
    have d := Nat.mul_le_mul_right m (a.le.trans b)
    rw [add_mul,add_mul,one_mul] at d
    have e : (kids p r r).card = G.degree r := by rw [P.hub,card_neighborFinset_eq_degree]
    rw [wv v hv,ev r,e]
    unfold B
    by_cases hf : L v + out G r p L v = ∑ x ∈ kids p r r, L x
    · have := t hf
      by_cases ha : 2 ≤ (side G r p v).card
      · have := c₂ ha
        omega
      · have hl : 0 < m := by
          by_contra! h0
          have mm : m = 0 := by omega
          have hb0 (x : V) : B x = 0 := by
            have hh := (ac x).1
            simp [mm] at hh
            simp [B,mm,hh]
          simp only [hb0,zero_add] at ord
          exact P.strict_zero hd hc ls li lb ord v hv hf
        have hh := Nat.mul_lt_mul_of_pos_right
          (show (side G r p v).card + (1 + (kids p r v).card) < G.degree r by omega) hl
        rw [add_mul,add_mul,one_mul] at hh
        omega
    · omega
  refine ⟨f,fb,?_⟩
  intro x y he
  change w x = w y at he
  by_cases hx : x = r
  · subst x
    exact Classical.byContradiction fun hn => (wr y (mem_rest.mpr (Ne.symm hn))).ne he.symm
  by_cases hy : y = r
  · subst y
    exact ((wr x (mem_rest.mpr hx)).ne he).elim
  rw [wv x (mem_rest.mpr hx),wv y (mem_rest.mpr hy)] at he
  exact lk (mem_rest.mpr hx) (mem_rest.mpr hy) (Nat.add_right_cancel he)

end
end Hub19
