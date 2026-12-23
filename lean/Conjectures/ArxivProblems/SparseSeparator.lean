import Mathlib
import Conjectures.ArxivProblems.ForestCutLinearBound

/- Sparse vertex separators by endpoint capacities and monotone extension.
   Compare Hartel, Rauch and Rautenbach, arXiv:2512.21298v2, Theorem 2,
   and the forest cut problem of Kaneko in Chernyshev, Rauch and
   Rautenbach, arXiv:2409.17724v1, Conjecture 1. A mark component at
   d = 3 may still contain one cycle.

   We reuse the published CarlForestCuts counting and separation helpers.
   Hall's theorem assigns incoming slots. The least fixed point of vote
   puts both surviving colours into the list of parents of every updated interior mark.
   A submodular minimum selects the preassigned vertices. -/

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

variable {a b c d u x y z h p q r t i j k l : V} {C D B P Q : Finset V}

theorem Stable.sub (h : Stable G S) (hs : T ⊆ S) : Stable G T :=
  fun _ _ hx hy => h (hs hx) (hs hy)

namespace Capacity

variable {k m d : ℕ}

noncomputable def links (G : SimpleGraph V) (W : Finset V) : Finset (Finset V) :=
  W.biUnion fun v => (nb G W v).image fun w => ({v,w} : Finset V)

variable {e : Finset V}

theorem mem_links : e ∈ links G W ↔
    ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ e = {x,y} := by
  simp [links]
  grind

theorem link_sub (h : e ∈ links G W) : e ⊆ W := by
  obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_links.mp h
  exact insert_subset hx (singleton_subset_iff.mpr hy)

theorem link_card (h : e ∈ links G W) : e.card = 2 := by
  obtain ⟨x,_,y,_,hxy,rfl⟩ := mem_links.mp h
  simp [hxy.ne]

theorem swap_pair (x y : V) : ({x,y} : Finset V) = {y,x} := by
  ext z
  simp [or_comm]

theorem link_inj (v : V) : Function.Injective fun w => ({v,w} : Finset V) := by
  intro x y h
  change ({v,x} : Finset V) = {v,y} at h
  have hx : x ∈ ({v,y} : Finset V) := h ▸ (by simp : x ∈ ({v,x} : Finset V))
  have hy : y ∈ ({v,x} : Finset V) := h.symm ▸ (by simp : y ∈ ({v,y} : Finset V))
  simp at hx hy
  grind

theorem link_row (G : SimpleGraph V) (hv : v ∈ W) :
    {e ∈ links G W | v ∈ e} = (nb G W v).image fun w => ({v,w} : Finset V) := by
  ext e
  simp only [mem_filter,mem_image,mem_nb,mem_links]
  constructor
  · rintro ⟨⟨x,hx,y,hy,a,rfl⟩,h⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨y,⟨hy,a⟩,rfl⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨x,⟨hx,a.symm⟩,swap_pair ..⟩
  · rintro ⟨w,⟨hw,a⟩,rfl⟩
    exact ⟨⟨_,hv,_,hw,a,rfl⟩,by simp⟩

theorem vol_links (G : SimpleGraph V) (W : Finset V) :
    vol G W = 2 * (links G W).card := by
  calc
    vol G W = ∑ v ∈ W, ∑ e ∈ links G W, if v ∈ e then 1 else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [← card_filter,link_row G hv,card_image_of_injective _ (link_inj v)]
    _ = ∑ _e ∈ links G W, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← card_filter]
      have eq : W.filter (· ∈ e) = e := by
        ext x
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨link_sub he h,h⟩⟩
      rw [eq,link_card he]
    _ = _ := by simp [Nat.mul_comm]

noncomputable def slots (c : V → ℕ) (S : Finset V) : Finset (V × ℕ) :=
  S.biUnion fun v => ({v} : Finset V) ×ˢ range (c v)

@[simp] theorem mem_slots {c : V → ℕ} {p : V × ℕ} :
    p ∈ slots c W ↔ p.1 ∈ W ∧ p.2 < c p.1 := by rcases p with ⟨u,i⟩; simp [slots]

theorem slots_card (c : V → ℕ) (W : Finset V) :
    (slots c W).card = ∑ u ∈ W, c u := by
  unfold slots
  rw [card_biUnion]
  · simp
  intro i _ j _ hij
  rw [Function.onFun]
  exact disjoint_left.mpr (by simp; grind)

theorem give_heads (c : V → ℕ)
    (ok : ∀ Z ⊆ W, vol G Z ≤ 2 * ∑ u ∈ Z, c u) :
    ∃ f : ↥(links G W) → V × ℕ, Function.Injective f ∧
      ∀ e : ↥(links G W), f e ∈ slots c e.val := by
  apply (all_card_le_biUnion_card_iff_exists_injective
    (fun e : ↥(links G W) => slots c e.val)).mp
  intro I
  let Z := I.biUnion (fun e => e.val)
  have hz : Z ⊆ W := by
    intro x hx
    obtain ⟨e,_,h⟩ := mem_biUnion.mp hx
    exact link_sub e.property h
  have hi : I.card ≤ (links G Z).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro e he
    have s : e.val ⊆ Z := fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
    obtain ⟨x,_,y,_,a,h⟩ := mem_links.mp e.property
    rw [h] at s
    exact mem_links.mpr ⟨x,s (by simp),y,s (by simp),a,h⟩
  have h := ok Z hz
  rw [vol_links,← slots_card] at h
  have eq : I.biUnion (fun e => slots c e.val) = slots c Z := by
    ext p
    simp only [mem_biUnion,mem_slots,Z]
    grind
  rw [eq]
  omega

def Covers (G : SimpleGraph V) (W : Finset V) (P : V → Finset V) : Prop :=
  ∀ ⦃v w⦄, v ∈ W → w ∈ W → G.Adj v w → w ∈ P v ∨ v ∈ P w

theorem orient (c : V → ℕ)
    (ok : ∀ Z ⊆ W, vol G Z ≤ 2 * ∑ u ∈ Z, c u) :
    ∃ P : V → Finset V, Covers G W P ∧ ∀ v, (P v).card ≤ c v := by
  obtain ⟨f,inj,hf⟩ := give_heads c ok
  let P (v : V) := W.filter fun w =>
    ∃ h : ({v,w} : Finset V) ∈ links G W, (f ⟨_,h⟩).1 = v
  refine ⟨P,?_,?_⟩
  · intro v w hv hw a
    have l : ({v,w} : Finset V) ∈ links G W :=
      mem_links.mpr ⟨_,hv,_,hw,a,rfl⟩
    have y := (mem_slots.mp (hf ⟨_,l⟩)).1
    rcases mem_insert.mp y with r|r
    · exact Or.inl (mem_filter.mpr ⟨hw,l,r⟩)
    · right
      refine mem_filter.mpr ⟨hv,?_⟩
      rw [swap_pair]
      exact ⟨l,mem_singleton.mp r⟩
  · intro v
    let label (w : V) := if h : ({v,w} : Finset V) ∈ links G W then
      (f ⟨_,h⟩).2 else 0
    rw [← card_range (c v)]
    refine card_le_card_of_injOn label ?_ ?_
    · intro w hw
      obtain ⟨_,h,r⟩ := mem_filter.mp hw
      have a := (mem_slots.mp (hf ⟨_,h⟩)).2
      rw [r] at a
      exact mem_range.mpr (by simpa only [label,dite_eq_left h] using a)
    · intro w hw u hu he
      obtain ⟨_,h,r⟩ := mem_filter.mp hw
      obtain ⟨_,b,s⟩ := mem_filter.mp hu
      simp only [label,dite_eq_left h,dite_eq_left b] at he
      have eq := inj (show f ⟨_,h⟩ = f ⟨_,b⟩ from Prod.ext (r.trans s.symm) he)
      exact link_inj v (congrArg Subtype.val eq)

theorem Covers.bound {P : V → Finset V} (hp : Covers G W P)
    (c : V → ℕ) (hb : ∀ v ∈ W, (P v).card ≤ c v) (hz : Z ⊆ W) :
    vol G Z ≤ 2 * ∑ v ∈ Z, c v := by
  have sub : links G Z ⊆ Z.biUnion (fun v => (P v).image (fun w => ({v,w} : Finset V))) := by
    intro e he
    obtain ⟨x,hx,y,hy,a,rfl⟩ := mem_links.mp he
    rcases hp (hz hx) (hz hy) a with h|h
    · exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,h,rfl⟩⟩
    · exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,h,swap_pair ..⟩⟩
  rw [vol_links]
  exact Nat.mul_le_mul_left 2 ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum fun v hv => card_image_le.trans (hb v (hz hv)))))

def Bounded (G : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  ∀ Z ⊆ S, vol G Z ≤ 2 * (d * Z.card)

theorem Covers.bounded {P : V → Finset V} (hp : Covers G W P)
    (hb : ∀ v ∈ W, (P v).card ≤ d) : Bounded G d W := by
  intro Z hz
  simpa [Nat.mul_comm Z.card] using hp.bound (fun _ => d) hb hz

theorem Bounded.sub (h : Bounded G d W) (hs : S ⊆ W) : Bounded G d S :=
  fun _ hz => h _ (Subset.trans hz hs)

end Capacity

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

variable {a b c d u x y z h p q r t i j k l : V} {C D B P Q : Finset V}

namespace Capacity

variable {k m d : ℕ}

noncomputable def vote (T : Finset V) (c : V → Fin 3) : Fin 3 :=
  if ∃ v ∈ T, c v = 2 then
    if ∃ v ∈ T, c v = 0 then 1 else 2
  else 0

theorem vote_mono (T : Finset V) : Monotone (vote T) := by
  intro c f h
  have b : (∃ v ∈ T, c v = 2) → (∃ v ∈ T, f v = 2) := by
    rintro ⟨v,hv,hc⟩
    exact ⟨v,hv,by have h' : c v ≤ f v := h v; omega⟩
  have a : (∃ v ∈ T, f v = 0) → (∃ v ∈ T, c v = 0) := by
    rintro ⟨v,hv,hf⟩
    exact ⟨v,hv,by have h' : c v ≤ f v := h v; omega⟩
  unfold vote
  split_ifs <;> first | decide | grind

theorem vote_edge {c : V → Fin 3} (hw : w ∈ T) :
    (vote T c = 0 → c w ≠ 2) ∧ (vote T c = 2 → c w ≠ 0) := by
  have a : c w = 0 → ∃ v ∈ T, c v = 0 := fun h => ⟨_,hw,h⟩
  have b : c w = 2 → ∃ v ∈ T, c v = 2 := fun h => ⟨_,hw,h⟩
  unfold vote
  split_ifs <;> grind

theorem vote_saves {c : V → Fin 3} (h : vote T c = 1) :
    (T.filter (fun x => c x = 1)).card + 2 ≤ T.card := by
  unfold vote at h
  split_ifs at h with b a <;> try contradiction
  obtain ⟨x,hx,cx⟩ := a
  obtain ⟨y,hy,cy⟩ := b
  have hne : x ≠ y := by rintro rfl; omega
  have s : insert x (insert y (T.filter fun z => c z = 1)) ⊆ T :=
    insert_subset hx (insert_subset hy (filter_subset ..))
  have l := card_le_card s
  simp [hne,cx,cy] at l
  omega

theorem states (R : Finset V) (P : V → Finset V) (initial : V → Fin 3) :
    ∃ c : V → Fin 3, (∀ v ∈ R, c v = vote (P v) c) ∧ ∀ v ∉ R, c v = initial v := by
  let step : (V → Fin 3) →o (V → Fin 3) :=
    ⟨fun c v => if v ∈ R then vote (P v) c else initial v,by
      intro x y le v
      simp only
      split
      · exact vote_mono _ le
      exact le_rfl⟩
  refine ⟨step.lfp,?_,?_⟩
  · intro v hv
    exact (congrFun step.map_lfp.symm v).trans (ite_eq_left hv)
  · intro v hv
    exact (congrFun step.map_lfp.symm v).trans (ite_eq_right hv)

def active (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ R ∨ y ∈ R)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def cap (R B : Finset V) (d : ℕ) (x : V) : ℕ :=
  if x ∈ R then d else if x ∈ B then 1 else 0

noncomputable def prior (K B : Finset V) (a v : V) : Finset V :=
  if v ∈ B then (K.erase a).erase v else K.erase v

variable {K : Finset V}

theorem prior_cover (ha : a ∉ B) (hv : v ∈ K) (hw : w ∈ K) (hne : v ≠ w) :
    w ∈ prior K B a v ∨ v ∈ prior K B a w := by
  unfold prior
  split_ifs <;> simp only [mem_erase] <;> grind

theorem prior_size (has : a ∈ K) (ha : a ∉ B) (hv : v ∈ K) (out : v ∉ R)
    (size : K.card < d) :
    cap R B d v + (prior K B a v).card ≤ d - 2 := by
  simp only [cap,prior,ite_eq_right out]
  split
  · rename_i h
    have ne : v ≠ a := ne_of_mem_of_not_mem h ha
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hv⟩),card_erase_of_mem has]
    have := card_le_card (insert_subset has (singleton_subset_iff.mpr hv) :
      ({a,v} : Finset V) ⊆ K)
    simp [ne.symm] at this
    omega
  · rw [card_erase_of_mem hv]
    omega

def Compatible (G : SimpleGraph V) (W : Finset V) (c : V → Fin 3) : Prop :=
  ∀ ⦃v w⦄, v ∈ W → w ∈ W → G.Adj v w → c v = 0 → c w ≠ 2

theorem extend {initial : V → Fin 3} {P : V → Finset V}
    (has : a ∈ K) (ha : a ∉ B) (sub : B ⊆ K) (size : K.card < d)
    (hm : ∀ v ∈ W, v ∉ R → (initial v = 1 ↔ v ∈ K))
    (old : Compatible G (W \ R) initial)
    (cover : Covers (active G R) W P) (lim : ∀ v, (P v).card ≤ cap R B d v) :
    ∃ c : V → Fin 3, (∀ v ∉ R, c v = initial v) ∧ Compatible G W c ∧
      Bounded G (d-2) (W.filter fun v => c v = 1) := by
  obtain ⟨c,hc,hi⟩ := states R P initial
  have used : ∀ ⦃v w⦄, v ∈ W → w ∈ P v → c v ≠ 1 → v ∈ R := by
    intro v w hv hw hc'
    by_contra out
    have k : v ∉ K := fun h => hc' ((hi v out).trans ((hm v hv out).mpr h))
    have b : v ∉ B := fun h => k (sub h)
    have i := card_pos.mpr ⟨w,hw⟩
    have l := lim v
    simp only [cap,ite_eq_right out,ite_eq_right b] at l
    omega
  refine ⟨c,hi,?_,?_⟩
  · intro v w hv hw e r l
    by_cases h : v ∈ R ∨ w ∈ R
    · rcases cover hv hw ⟨e,h⟩ with x|x
      · exact (vote_edge (c := c) x).1
          ((hc v (used hv x (by omega))).symm.trans r) l
      · exact (vote_edge (c := c) x).2
          ((hc w (used hw x (by omega))).symm.trans l) r
    push Not at h
    rw [hi v h.1] at r
    rw [hi w h.2] at l
    exact old (mem_sdiff.mpr ⟨hv,h.1⟩) (mem_sdiff.mpr ⟨hw,h.2⟩) e r l
  · let T := W.filter fun v => c v = 1
    let F (v : V) := (P v).filter (fun x => c x = 1) ∪
      (if v ∈ R then ∅ else prior K B a v)
    have ko : ∀ ⦃v⦄, v ∈ T → v ∉ R → v ∈ K := by
      intro v hv out
      obtain ⟨x,y⟩ := mem_filter.mp hv
      exact (hm _ x out).mp ((hi v out).symm.trans y)
    have safe : Covers G T F := by
      intro v w hv hw e
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hw
      by_cases h : v ∈ R ∨ w ∈ R
      · rcases cover h₁ h₃ ⟨e,h⟩ with x|x
        · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨x,h₄⟩))
        · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨x,h₂⟩))
      push Not at h
      rcases prior_cover ha (ko hv h.1) (ko hw h.2) e.ne with x|x
      · exact Or.inl (mem_union_right _ (by simpa only [ite_eq_right h.1] using x))
      · exact Or.inr (mem_union_right _ (by simpa only [ite_eq_right h.2] using x))
    apply safe.bounded
    intro v hv
    have l := lim v
    by_cases h : v ∈ R
    · have z := vote_saves ((hc v h).symm.trans (mem_filter.mp hv).2)
      simp only [F,ite_eq_left h,union_empty]
      simp only [cap,ite_eq_left h] at l
      omega
    · have z := prior_size has ha (ko hv h) h size
      simp only [F,ite_eq_right h]
      exact (card_union_le ..).trans (le_trans (Nat.add_le_add_right
        ((card_filter_le ..).trans l) _) z)

end Capacity

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

variable {a b c d u x y z h p q r t i j k l : V} {C D B P Q : Finset V}

namespace Capacity

variable {k m d : ℕ}

noncomputable def touch (G : SimpleGraph V) (A X : Finset V) : Finset V :=
  A.filter (fun a => ∃ x ∈ X, G.Adj x a)

@[simp] theorem mem_touch :
    v ∈ touch G A X ↔ v ∈ A ∧ ∃ x ∈ X, G.Adj x v := by simp [touch]

theorem touch_sub : touch G A X ⊆ A := filter_subset ..

theorem touch_le (G : SimpleGraph V) (A X : Finset V) :
    (touch G A X).card ≤ arcs G X A := by
  rw [arcs_symm,arcs]
  have s : ∀ a ∈ touch G A X, 1 ≤ (nb G X a).card := by
    intro a ha
    obtain ⟨_,x,hx,e⟩ := mem_touch.mp ha
    exact card_pos.mpr ⟨_,mem_nb.mpr ⟨hx,e.symm⟩⟩
  calc
    _ = ∑ _a ∈ touch G A X, 1 := by simp
    _ ≤ ∑ a ∈ touch G A X, (nb G X a).card := sum_le_sum s
    _ ≤ _ := sum_le_sum_of_subset touch_sub

theorem touch_parts (G : SimpleGraph V) (h : B ⊆ A) (L X : Finset V) :
    (touch G B X).card ≤ (L ∩ B).card + arcs G X (A \ L) := by
  have s : touch G B X ⊆ (L ∩ B) ∪ touch G (A \ L) X := by
    intro x hx
    obtain ⟨b,t⟩ := mem_touch.mp hx
    by_cases l : x ∈ L
    · exact mem_union_left _ (mem_inter.mpr ⟨l,b⟩)
    · exact mem_union_right _ (mem_touch.mpr ⟨mem_sdiff.mpr ⟨h b,l⟩,t⟩)
  exact (card_le_card s).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (touch_le ..) _))

theorem vol_active (G : SimpleGraph V) (hx : X ⊆ R) (hl : Disjoint L R) :
    vol (active G R) (X ∪ L) = vol G X + 2 * arcs G X L := by
  have d := (hl.mono_right hx).symm
  rw [vol_union _ d]
  have eq (x : V) (h : x ∈ X) (S : Finset V) :
      nb (active G R) S x = nb G S x := by
    ext y
    simp [active,hx h]
  have other (x : V) (h : x ∈ L) : nb (active G R) L x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨m,_,k⟩ := mem_nb.mp hy
    exact k.elim (disjoint_left.mp hl h) (disjoint_left.mp hl m)
  have z (S : Finset V) : arcs (active G R) X S = arcs G X S :=
    sum_congr rfl fun x h => congrArg Finset.card (eq x h S)
  have h0 : arcs (active G R) L L = 0 :=
    sum_eq_zero fun x h => by rw [other x h,card_empty]
  rw [vol,z,z,vol,h0,vol,add_zero]

theorem with_bonus (b : B ⊆ A)
    (hs : ∀ Z ⊆ R, charge G A Z ≤ 2 * (d * Z.card + (touch G B Z).card)) :
    ∃ P : V → Finset V, Covers (active G R) (R ∪ A) P ∧
      ∀ v, (P v).card ≤ cap R B d v := by
  apply orient
  intro Y hy
  let X := Y ∩ R
  let L := Y \ R
  have hx : X ⊆ R := inter_subset_right
  have hl : L ⊆ A := fun x u =>
    (mem_union.mp (hy (mem_sdiff.mp u).1)).resolve_left (mem_sdiff.mp u).2
  have dl : Disjoint L R := disjoint_sdiff_self_right.symm
  have eq : X ∪ L = Y := by ext; simp [L,X]
  have cX : ∑ v ∈ X, cap R B d v = d * X.card := by
    calc
      _ = ∑ _v ∈ X, d := sum_congr rfl fun v hv => by simp [cap,hx hv]
      _ = _ := by simp [Nat.mul_comm]
  have cL : ∑ v ∈ L, cap R B d v = (L ∩ B).card := by
    have i : L ∩ B = L.filter (· ∈ B) := by ext; simp
    rw [i,card_filter]
    exact sum_congr rfl fun v hv => by simp [cap,disjoint_left.mp dl hv]
  rw [← eq,vol_active _ hx dl,sum_union (dl.mono_right hx).symm,cX,cL]
  have l := touch_parts G b L X
  have k := hs X hx
  have e := arcs_add' G (disjoint_sdiff_self_right.symm : Disjoint (A \ L) L) X
  rw [sdiff_union_of_subset hl] at e
  unfold charge at k
  omega

noncomputable def cost (G : SimpleGraph V) (A X : Finset V) : ℕ :=
  (links G X).card + arcs G X A

theorem cost_double (G : SimpleGraph V) (A X : Finset V) :
    2 * cost G A X = charge G A X := by
  rw [cost,charge,vol_links]
  omega

theorem cost_union (G : SimpleGraph V) (A : Finset V) (dis : Disjoint X Y) :
    cost G A (X ∪ Y) = cost G A X + cost G A Y + arcs G X Y := by
  have c := charge_union G A dis
  rw [← cost_double,← cost_double,← cost_double] at c
  omega

theorem cost_shift (G : SimpleGraph V) (h : Disjoint X A) (z : Disjoint X Z) :
    cost G A (X ∪ Z) = cost G A X + cost G (X ∪ A) Z := by
  rw [cost_union G A z,arcs_symm G X Z]
  simp only [cost,arcs_add' G h]
  omega

theorem cost_super (G : SimpleGraph V) (A X Y : Finset V) :
    cost G A X + cost G A Y ≤ cost G A (X ∪ Y) + cost G A (X ∩ Y) := by
  have one := cost_union G A
    (show Disjoint X (Y \ X) from disjoint_sdiff_self_right)
  have two := cost_union G A
    (show Disjoint (X ∩ Y) (Y \ X) from disjoint_sdiff_self_right.mono_left inter_subset_left)
  have eq1 : X ∪ (Y \ X) = X ∪ Y := by ext; simp
  have eq2 : X ∩ Y ∪ (Y \ X) = Y := by ext; simp; tauto
  have l : arcs G (X ∩ Y) (Y \ X) ≤ arcs G X (Y \ X) :=
    sum_le_sum_of_subset inter_subset_left
  rw [eq1] at one
  rw [eq2] at two
  omega

theorem touch_union (G : SimpleGraph V) (B X Y : Finset V) :
    touch G B (X ∪ Y) = touch G B X ∪ touch G B Y := by
  ext
  simp only [mem_touch,mem_union]
  grind

theorem touch_in (G : SimpleGraph V) (B X : Finset V) (h : X ⊆ Y) :
    touch G B X ⊆ touch G B Y := by
  intro v hv
  obtain ⟨a,x,l,e⟩ := mem_touch.mp hv
  exact mem_touch.mpr ⟨a,x,h l,e⟩

theorem touch_submodular (G : SimpleGraph V) (B X Y : Finset V) :
    (touch G B (X ∪ Y)).card + (touch G B (X ∩ Y)).card ≤
      (touch G B X).card + (touch G B Y).card := by
  rw [touch_union,← card_union_add_card_inter (touch G B X) (touch G B Y)]
  exact Nat.add_le_add_left (card_le_card (subset_inter
    (touch_in G B _ inter_subset_left) (touch_in G B _ inter_subset_right))) _

noncomputable def loss (G : SimpleGraph V) (d : ℕ) (A B X : Finset V) : ℤ :=
  ↑(d * X.card) + ↑(touch G B X).card - ↑(cost G A X)

theorem loss_submodular (G : SimpleGraph V) (d : ℕ) (A B X Y : Finset V) :
    loss G d A B (X ∪ Y) + loss G d A B (X ∩ Y) ≤
      loss G d A B X + loss G d A B Y := by
  have c := cost_super G A X Y
  have t := touch_submodular G B X Y
  have a := congrArg (fun n => d * n) (card_union_add_card_inter X Y)
  simp only [Nat.mul_add] at a
  unfold loss
  omega

theorem loss_compare (h : Disjoint X A) (z : Disjoint X Z)
    (le : loss G d A B X ≤ loss G d A B (X ∪ Z)) :
    charge G (X ∪ A) Z ≤ 2 * (d * Z.card + (touch G B Z).card) := by
  unfold loss at le
  rw [card_union_of_disjoint z,Nat.mul_add,touch_union,cost_shift G h z] at le
  have u := card_union_le (touch G B X) (touch G B Z)
  rw [← cost_double]
  omega

theorem least_min (f : Finset V → ℤ)
    (modu : ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y) (hq : q ∈ R) :
    ∃ X ⊆ R, q ∈ X ∧ (∀ Y ⊆ R, q ∈ Y → f X ≤ f Y) ∧
      (∀ Y ⊆ R, q ∈ Y → f Y ≤ f X → X ⊆ Y) := by
  let F := R.powerset.filter (fun X => q ∈ X)
  have mem {L : Finset V} : L ∈ F ↔ L ⊆ R ∧ q ∈ L := by simp [F]
  obtain ⟨T,ht,lo⟩ := exists_min_image F f ⟨R,mem.mpr ⟨Subset.rfl,hq⟩⟩
  obtain ⟨X,hx,size⟩ := exists_min_image (F.filter fun X => f X = f T) Finset.card
    ⟨_,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨inF,e⟩ := mem_filter.mp hx
  obtain ⟨s,b⟩ := mem.mp inF
  refine ⟨X,s,b,fun Y l a => e.le.trans (lo Y (mem.mpr ⟨l,a⟩)),?_⟩
  intro Y l a le
  have g := lo _ (mem.mpr ⟨union_subset s l,mem_union_left _ b⟩)
  have t : X ∩ Y ∈ F := mem.mpr ⟨Subset.trans inter_subset_left s,mem_inter.mpr ⟨b,a⟩⟩
  have u := lo _ t
  have z := modu X Y
  have eq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left
    (size _ (mem_filter.mpr ⟨t,by omega⟩))
  exact (show X ⊆ X ∩ Y from eq.ge).trans inter_subset_right

end Capacity

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

variable {a b c d u x y z h p q r t i j k l : V} {C D B P Q : Finset V}

namespace Capacity

variable {k m d : ℕ}

variable {K : Finset V}

def Feasible (G : SimpleGraph V) (d : ℕ) (R A : Finset V) (q : V) (B : Finset V) :
    Prop :=
  B ⊆ A \ nb G A q ∧ ∀ X ⊆ R, q ∈ X → (B.card : ℤ) + 1 ≤ loss G d A B X

theorem Feasible.size (fe : Feasible G d R A q B) (hq : q ∈ R) :
    (nb G A q ∪ B).card < d := by
  have h := fe.2 {q} (singleton_subset_iff.mpr hq) (by simp)
  have e : touch G B {q} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨b,x,hx,t⟩ := mem_touch.mp ha
    obtain rfl := mem_singleton.mp hx
    exact (mem_sdiff.mp (fe.1 b)).2 (mem_nb.mpr ⟨(mem_sdiff.mp (fe.1 b)).1,t⟩)
  have p : vol G {q} = 0 := by simp [vol,arcs,nb]
  have l := cost_double G A {q}
  rw [charge,p,arcs_single] at l
  rw [loss,e,card_empty,card_singleton,mul_one] at h
  have k := card_union_le (nb G A q) B
  omega

theorem loss_more (na : a ∉ B) (X : Finset V) :
    loss G d A (insert a B) X =
      loss G d A B X + if ∃ x ∈ X, G.Adj x a then 1 else 0 := by
  unfold loss
  by_cases h : ∃ x ∈ X, G.Adj x a
  · have e : touch G (insert a B) X = insert a (touch G B X) := by
      ext
      simp only [mem_touch,mem_insert]
      grind
    rw [e,card_insert_of_notMem (fun t => na (touch_sub t)),ite_eq_left h]
    omega
  · have e : touch G (insert a B) X = touch G B X := by
      ext
      simp only [mem_touch,mem_insert]
      grind
    rw [e,ite_eq_right h,add_zero]

theorem select (hq : q ∈ R) (ha : a ∈ nb G A q)
    (strict : ∀ X ⊆ R, X.Nonempty → charge G A X < 2 * (d * X.card)) :
    ∃ X ⊆ R, q ∈ X ∧ ∃ K B, a ∈ K ∧ a ∉ B ∧ B ⊆ K ∧ K ⊆ A ∧
      K.card < d ∧ touch G A X ⊆ K ∧
      ∀ Y ⊆ R, q ∈ Y → loss G d A B X ≤ loss G d A B Y := by
  let F := A.powerset.filter (Feasible G d R A q)
  have mem {B : Finset V} : B ∈ F ↔ Feasible G d R A q B := by
    unfold F
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun f => ⟨Subset.trans f.1 sdiff_subset,f⟩⟩
  have ne : F.Nonempty := by
    refine ⟨∅,mem.mpr ⟨empty_subset _,?_⟩⟩
    intro X hx h
    have i := strict X hx ⟨q,h⟩
    have j := cost_double G A X
    rw [loss,card_empty]
    omega
  obtain ⟨B,hb,mx⟩ := exists_max_image F Finset.card ne
  have f := mem.mp hb
  obtain ⟨X,s,b,lo,mi⟩ := least_min _ (loss_submodular G d A B) hq
  refine ⟨X,s,b,_,B,mem_union_left _ ha,fun h => (mem_sdiff.mp (f.1 h)).2 ha,
    subset_union_right,union_subset nb_sub (Subset.trans f.1 sdiff_subset),
    f.size hq,?_,lo⟩
  intro u h
  by_contra miss
  obtain ⟨hu,x,hx,e⟩ := mem_touch.mp h
  have no : u ∉ B := fun h => miss (mem_union_right _ h)
  have new : Feasible G d R A q (insert u B) := by
    refine ⟨insert_subset (mem_sdiff.mpr ⟨hu,fun h => miss (mem_union_left _ h)⟩) f.1,?_⟩
    intro Y hy hyq
    rw [card_insert_of_notMem no,loss_more no Y]
    have lower := f.2 X s b
    by_cases l : loss G d A B Y ≤ loss G d A B X
    · have small := mi Y hy hyq l
      rw [ite_eq_left (show ∃ z ∈ Y, G.Adj z u from ⟨x,small hx,e⟩)]
      have := lo Y hy hyq
      omega
    · split <;> omega
  have bad := mx _ (mem.mpr new)
  rw [card_insert_of_notMem no] at bad
  omega

def Witness (G : SimpleGraph V) (d : ℕ) (R A : Finset V) : Prop :=
  ∃ Y ⊆ R, Y.Nonempty ∧ (touch G A Y).card < d ∧ Bounded G (d-2) (bd G (R ∪ A) Y)

theorem witness_of_colours {c : V → Fin 3} (h : Disjoint R A)
    (hq : q ∈ R) (red : c q = 0) (blue : ∀ x ∈ A, c x ≠ 0)
    (mark : ∀ x ∈ A, c x = 1 → x ∈ K) (size : K.card < d)
    (pairs : Compatible G (R ∪ A) c)
    (bdm : Bounded G (d-2) ((R ∪ A).filter fun v => c v = 1)) :
    Witness G d R A := by
  let Y := R.filter fun v => c v = 0
  have middle : bd G (R ∪ A) Y ⊆ (R ∪ A).filter fun v => c v = 1 := by
    intro v hv
    obtain ⟨hw,out,x,hx,e⟩ := mem_bd.mp hv
    obtain ⟨hr,a⟩ := mem_filter.mp hx
    have b := pairs (mem_union_left _ hr) hw e a
    have r : c v ≠ 0 := by
      intro k
      exact (mem_union.mp hw).elim (fun l => out (mem_filter.mpr ⟨l,k⟩))
        (fun l => blue v l k)
    exact mem_filter.mpr ⟨hw,by omega⟩
  refine ⟨Y,filter_subset ..,⟨q,mem_filter.mpr ⟨hq,red⟩⟩,
    lt_of_le_of_lt (card_le_card ?_) size,bdm.sub middle⟩
  intro v hv
  obtain ⟨va,t⟩ := mem_touch.mp hv
  have o : v ∉ Y := fun m => disjoint_left.mp h (mem_filter.mp m).1 va
  exact mark v va (mem_filter.mp (middle (mem_bd.mpr ⟨mem_union_right _ va,o,t⟩))).2

theorem from_selection (dis : Disjoint R A) (sx : X ⊆ R) (hn : q ∈ X)
    (ak : a ∈ K) (ab : a ∉ B) (sub : B ⊆ K) (ka : K ⊆ A) (size : K.card < d)
    (meet : touch G A X ⊆ K)
    (lo : ∀ Y ⊆ R, q ∈ Y → loss G d A B X ≤ loss G d A B Y) :
    Witness G d R A := by
  have da := dis.mono_left sx
  let initial (v : V) : Fin 3 := if v ∈ A then (if v ∈ K then 1 else 2) else 0
  have f : ∀ Z ⊆ R \ X, charge G (X ∪ A) Z ≤ 2 * (d * Z.card + (touch G B Z).card) := by
    intro Z hz
    exact loss_compare da (disjoint_sdiff_self_right.mono_right hz)
      (lo _ (union_subset sx (Subset.trans hz sdiff_subset)) (mem_union_left _ hn))
  obtain ⟨P,cov,lim⟩ := with_bonus (show B ⊆ X ∪ A from
    Subset.trans (Subset.trans sub ka) subset_union_right) f
  rw [← union_assoc,sdiff_union_of_subset sx] at cov
  have hm (v : V) (_ : v ∈ R ∪ A) (_ : v ∉ R \ X) :
      initial v = 1 ↔ v ∈ K := by
    by_cases h : v ∈ A
    · simp [initial,h]
    · simp [initial,h,mt (@ka v) h]
  have old : Compatible G ((R ∪ A) \ (R \ X)) initial := by
    intro v w hv hw e rv bw
    have rv' : v ∉ A := by intro h; simp [initial,h] at rv; split at rv <;> contradiction
    have bw' : w ∈ A := by by_contra h; simp [initial,h] at bw
    have x : v ∈ X := by
      simp only [mem_sdiff,mem_union] at hv
      tauto
    have l := meet (mem_touch.mpr ⟨bw',v,x,e⟩)
    simp [initial,bw',l] at bw
  obtain ⟨c,init,cp,bd⟩ := extend ak ab sub size hm old cov lim
  have fix (v : V) (h : v ∈ A) := init v (fun t =>
    disjoint_left.mp dis (mem_sdiff.mp t).1 h)
  refine witness_of_colours dis (sx hn) ?_ ?_ ?_ size cp bd
  · rw [init _ (fun t => (mem_sdiff.mp t).2 hn)]
    exact ite_eq_right (disjoint_left.mp da hn)
  · intro x hx
    rw [fix x hx]
    simp [initial,hx]
    split <;> decide
  · intro x hx
    rw [fix x hx]
    simp [initial,hx]

theorem Witness.back (s : X ⊆ R) (h : Witness G d (R \ X) (X ∪ A)) :
    Witness G d R A := by
  obtain ⟨Y,hy,hn,cap,b⟩ := h
  rw [← union_assoc,sdiff_union_of_subset s] at b
  have m : touch G A Y ⊆ touch G (X ∪ A) Y := by
    intro v hv
    obtain ⟨a,e⟩ := mem_touch.mp hv
    exact mem_touch.mpr ⟨mem_union_right _ a,e⟩
  exact ⟨Y,Subset.trans hy sdiff_subset,hn,lt_of_le_of_lt (card_le_card m) cap,b⟩

theorem relative (dis : Disjoint R A)
    (few : charge G A R < 2 * (d * R.card)) : Witness G d R A := by
  induction R using Finset.strongInductionOn generalizing A with
  | _ R ih =>
    by_cases h : ∀ X ⊆ R, X.Nonempty → charge G A X < 2 * (d * X.card)
    · by_cases c : ∃ q ∈ R, (nb G A q).Nonempty
      · obtain ⟨q,hq,a,ha⟩ := c
        obtain ⟨X,s,b,K,B,ak,ab,l,g,sz,t,u⟩ := select hq ha h
        exact from_selection dis s b ak ab l g sz t u
      have z : touch G A R = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨ha,v,hv,e⟩ := mem_touch.mp hx
        exact c ⟨v,hv,x,mem_nb.mpr ⟨ha,e⟩⟩
      have s : bd G (R ∪ A) R ⊆ touch G A R := by
        intro x hx
        obtain ⟨b,n,t⟩ := mem_bd.mp hx
        exact mem_touch.mpr ⟨(mem_union.mp b).resolve_left n,t⟩
      have dp : 0 < d * R.card := by omega
      have hn := Nat.pos_of_mul_pos_left dp
      refine ⟨R,Subset.rfl,card_pos.mp hn,by rw [z,card_empty]; exact Nat.pos_of_mul_pos_right dp,?_⟩
      intro Z hz
      rw [z] at s
      rw [subset_empty.mp (Subset.trans hz s)]
      simp [vol,arcs]
    push Not at h
    obtain ⟨X,s,⟨v,hv⟩,hi⟩ := h
    have ss : R \ X ⊂ R := ⟨sdiff_subset,fun l => (mem_sdiff.mp (l (s hv))).2 hv⟩
    have adj : Disjoint (R \ X) (X ∪ A) :=
      disjoint_union_right.mpr ⟨disjoint_sdiff_self_right.symm,dis.mono_left sdiff_subset⟩
    apply Witness.back s
    apply ih _ ss adj
    have i := cost_shift G (dis.mono_left s) (disjoint_sdiff_self_right : Disjoint X (R \ X))
    rw [union_sdiff_of_subset s] at i
    have j := congrArg (fun t => d * t) (card_sdiff_add_card_eq_card s)
    simp only [Nat.mul_add] at j
    rw [← cost_double] at hi few ⊢
    omega

end Capacity

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

variable {a b c d u x y z h p q r t i j k l : V} {C D B P Q : Finset V}

namespace Capacity

variable {k m d : ℕ}

def Resists (G : SimpleGraph V) (d : ℕ) (W : Finset V) : Prop :=
  ∀ S ⊆ W, Bounded G (d-2) S → Safe G W S

theorem Resists.core (res : Resists G d W) (sub : A ⊆ W) (large : d ≤ A.card) :
    vol G A + 2 * (d * (W.card - A.card)) ≤ vol G W := by
  have c : 2 * (d * (W \ A).card) ≤ charge G A (W \ A) := by
    by_contra! bad
    obtain ⟨Y,sy,hn,sm,b⟩ := relative
      (disjoint_sdiff_self_right.symm : Disjoint (W \ A) A) bad
    rw [sdiff_union_of_subset sub] at b
    obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card (sm.trans_le large)
    have o : v ∉ Y := fun h => (mem_sdiff.mp (sy h)).2 hv
    have p : v ∉ bd G W Y := fun h => n (mem_touch.mpr ⟨hv,(mem_bd.mp h).2.2⟩)
    exact not_safe_bd (Subset.trans sy sdiff_subset) hn (sub hv) o p (res _ bd_sub b)
  have e := vol_union G (disjoint_sdiff_self_right.symm : Disjoint (W \ A) A)
  rw [sdiff_union_of_subset sub] at e
  rw [charge,card_sdiff_of_subset sub] at c
  omega

theorem Resists.link (res : Resists G d W) (hv : v ∈ W)
    (low : (nb G W v).card + 1 < W.card) : ¬ Bounded G (d-2) (nb G W v) := by
  intro b
  have h : (insert v (nb G W v)).card < W.card := by
    rwa [card_insert_of_notMem no_loop]
  obtain ⟨w,hw,no⟩ := exists_mem_notMem_of_card_lt_card h
  have bad := not_safe_bd (G := G) (singleton_subset_iff.mpr hv) (singleton_nonempty v) hw
  rw [bd_single] at bad
  exact bad (fun e => no (mem_insert.mpr (Or.inl (mem_singleton.mp e))))
    (fun e => no (mem_insert_of_mem e)) (res _ nb_sub b)

theorem pivot (small : vol G W + d * (d+1) < 2 * (d * W.card)) :
    ∃ v ∈ W, (nb G W v).card < 2*d ∧ (nb G W v).card + 1 < W.card := by
  by_contra! bad
  let k := min (2*d) (W.card-1)
  have l : k * W.card ≤ vol G W := by
    calc
      _ = ∑ _v ∈ W, k := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => show k ≤ (nb G W v).card by
        have h := bad v hv
        unfold k
        omega
  by_cases h : 2*d ≤ W.card-1
  · unfold k at l
    rw [min_eq_left h,mul_assoc] at l
    omega
  unfold k at l
  rw [min_eq_right (le_of_not_ge h)] at l
  have t : (W.card-1) * W.card + W.card = W.card * W.card := by
    cases W.card <;> simp [Nat.succ_mul, Nat.mul_succ]
  rcases le_or_gt W.card d with u|u
  · nlinarith [Nat.mul_le_mul_left W.card u,Nat.mul_le_mul_right d u]
  · nlinarith [Nat.mul_le_mul (show d ≤ W.card from by omega) (show d+1 ≤ W.card from u),
      Nat.mul_le_mul_left (W.card-d) (show d+1 ≤ W.card from u),
      Nat.sub_mul W.card d W.card,Nat.sub_mul W.card d (d+1)]

theorem order_of_dense (hd : 2 ≤ d) (large : 2 * ((d-2) * Z.card) < vol G Z) :
    2*d ≤ Z.card + 2 := by
  by_contra! bad
  have u : vol G Z ≤ ∑ _x ∈ Z, 2*(d-2) := by
    refine sum_le_sum fun v hv => ?_
    have s : nb G Z v ⊆ Z.erase v := by
      rw [← nb_erase_self]
      exact nb_sub
    have t := card_le_card s
    rw [card_erase_of_mem hv] at t
    omega
  simp only [sum_const,smul_eq_mul] at u
  nlinarith

theorem Resists.estimate (res : Resists G d W) (hd : 2 ≤ d)
    (hv : v ∈ W) (nv : (nb G W v).card + 1 < W.card) :
    ∃ z : ℕ, 2*d ≤ z+2 ∧ z ≤ (nb G W v).card ∧
      2 * (d * W.card) ≤ vol G W + 2*(z+d-1) := by
  have h := res.link hv nv
  unfold Bounded at h
  push Not at h
  obtain ⟨Z,sz,many⟩ := h
  have l := order_of_dense hd many
  have sub := insert_subset hv (Subset.trans sz nb_sub)
  have no : v ∉ Z := fun t => no_loop (sz t)
  have eq : nb G Z v = Z := Subset.antisymm nb_sub fun _ t =>
    mem_nb.mpr ⟨t,(mem_nb.mp (sz t)).2⟩
  have key := res.core sub (by rw [card_insert_of_notMem no]; omega)
  rw [vol_insert G no,eq] at key
  have now := Nat.sub_add_cancel (card_le_card sub)
  have sum := congrArg (fun n => d*n) now
  simp only [Nat.mul_add,card_insert_of_notMem no,mul_one] at sum
  rw [card_insert_of_notMem no] at key
  have parity := vol_links G Z
  have factor := Nat.sub_mul d 2 Z.card
  refine ⟨Z.card,l,card_le_card sz,?_⟩
  omega

theorem Resists.bound (res : Resists G d W) (hd : 2 ≤ d) :
    2 * (d * W.card) ≤ vol G W + d * (d+1) := by
  by_contra! small
  obtain ⟨v,hv,l,nv⟩ := pivot small
  obtain ⟨z,_,t,h⟩ := res.estimate hd hv nv
  by_cases big : 4 ≤ d
  · have h₁ : 2 * (z+d-1) ≤ 6*d - 4 := by omega
    have h₂ : 6*d ≤ d * (d+1) + 4 := by nlinarith [Nat.mul_le_mul_left d big]
    omega
  have hn := res.link hv nv
  have he : ¬ Stable G (nb G W v) := by
    intro st
    apply hn
    intro Z sz
    rw [(st.sub sz).vol_eq]
    omega
  unfold Stable at he
  push Not at he
  obtain ⟨x,y,hx,hy,a⟩ := he
  let Q : Finset V := {x,y}
  have qn : Q.card = 2 := by simp [Q,a.ne]
  have pair : Q ⊆ nb G W v := insert_subset hx (singleton_subset_iff.mpr hy)
  have sub : Q ⊆ W := Subset.trans pair nb_sub
  have edge : vol G Q = 2 := by
    have e : nb G {y} x = {y} := by simp [nb,a]
    unfold Q
    rw [vol_insert G (by simp [a.ne]),e]
    simp [vol,arcs,nb]
  rcases show d = 2 ∨ d = 3 from by omega with rfl|rfl
  · have r := res.core sub (by omega)
    rw [edge,qn] at r
    omega
  have u : v ∉ Q := fun h' => no_loop (pair h')
  have eq : nb G Q v = Q := Subset.antisymm nb_sub fun _ i =>
    mem_nb.mpr ⟨i,(mem_nb.mp (pair i)).2⟩
  have r := res.core (insert_subset hv sub) (by rw [card_insert_of_notMem u,qn])
  rw [vol_insert G u,eq,edge,card_insert_of_notMem u,qn] at r
  omega

theorem vol_induced (G : SimpleGraph V) (W : Finset V) :
    vol G W = 2 * (G.induce (W : Set V)).edgeSet.ncard := by
  have eq := vol_univ (G.induce (W : Set V))
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at eq
  rw [← eq]
  unfold vol arcs
  rw [← Finset.sum_attach W]
  refine sum_congr ?_ fun v _ => ?_
  · exact (Finset.univ_eq_attach W).symm
  · symm
    refine card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      exact mem_nb.mpr ⟨w.property,SimpleGraph.induce_adj.mp (mem_nb.mp hw).2⟩
    · intro u hu w hw he
      exact Subtype.ext he
    · intro w hw
      exact ⟨⟨w,(mem_nb.mp hw).1⟩,
        mem_nb.mpr ⟨mem_univ _,SimpleGraph.induce_adj.mpr (mem_nb.mp hw).2⟩,rfl⟩

end Capacity

open Capacity

theorem sparse_cut (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hd : 2 ≤ d)
    (he : 2 * G.edgeFinset.card + d*(d+1) < 2*(d*n)) :
    ∃ S : Set (Fin n), ¬ (G.induce Sᶜ).Preconnected ∧
      ∀ T : Set (Fin n), T ⊆ S → (G.induce T).edgeSet.ncard ≤ (d-2)*T.ncard := by
  by_contra bad
  have res : Resists G d univ := by
    intro S _ hb
    apply safe_univ
    by_contra hc
    apply bad
    refine ⟨S,hc,fun T sub => ?_⟩
    have le := hb T.toFinset (fun _ h => sub (Set.mem_toFinset.mp h))
    rw [vol_induced,Set.coe_toFinset,← Set.ncard_coe_finset,Set.coe_toFinset] at le
    omega
  have le := res.bound hd
  rw [vol_univ,card_univ,Fintype.card_fin] at le
  omega

end CarlForestCuts

theorem Conjectures.ArxivProblems.SparseSeparator : (by
  classical
  exact
    ∀ d n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      2 ≤ d → 2 * G.edgeFinset.card + d * (d + 1) < 2 * (d * n) →
      ∃ S : Set (Fin n), ¬ (G.induce Sᶜ).Preconnected ∧
        ∀ T : Set (Fin n), T ⊆ S → (G.induce T).edgeSet.ncard ≤ (d - 2) * T.ncard) := by
  exact CarlForestCuts.sparse_cut
