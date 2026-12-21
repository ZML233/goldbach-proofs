import Mathlib

namespace HpzGirth
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def Proper (A : Finset β) (f : β → Bool) : Prop :=
  ∀ b ∈ A, ∀ c ∈ A, b ≠ c → f b ≠ f c

def Colorable (A : α → Finset β) (T : Finset α) : Prop :=
  ∃ f : β → Bool, ∀ i ∈ T, Proper (A i) f

structure Pairs (A : α → Finset β) (P : β → Finset α) : Prop where
  two : ∀ i, (A i).card = 2
  inc : ∀ i b, b ∈ A i → i ∈ P b
  size : ∀ i b, b ∈ A i → (P b).card = 2

structure Minimal (A : α → Finset β) (T : Finset α) : Prop where
  no : ¬ Colorable A T
  erase : ∀ i ∈ T, Colorable A (T.erase i)

lemma proper_pair {x y : β} (h : x ≠ y) (f : β → Bool) :
    Proper {x,y} f ↔ f x ≠ f y := by
  simp only [Proper,mem_insert,mem_singleton]
  grind only

variable {A : α → Finset β} {P : β → Finset α} {T : Finset α}

lemma Minimal.flip (h : Minimal A T) (hp : Pairs A P) (i : α) (hi : i ∈ T)
    (b : β) (hb : b ∈ A i) :
    ∃ j ∈ T, j ≠ i ∧ b ∈ A j := by
  obtain ⟨f,hf⟩ := h.erase i hi
  by_contra! hno
  have hbad : ¬ Proper (A i) f := fun hh =>
    h.no ⟨f,fun j hj => by
      by_cases e : j = i
      · rwa [e]
      · exact hf j (mem_erase.mpr ⟨e,hj⟩)⟩
  let g := fun x => if x=b then !(f b) else f x
  refine h.no ⟨g,?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (hp.two i)
    rw [he,proper_pair hxy] at hbad ⊢
    rw [he] at hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl <;> simp [g,hxy,hxy.symm] <;> grind only
  · have hn := hno j hj e
    intro x hx y hy hxy
    have ne : x ≠ b := by rintro rfl; exact hn hx
    have ne' : y ≠ b := by rintro rfl; exact hn hy
    simpa [g,ne,ne'] using hf j (mem_erase.mpr ⟨e,hj⟩) x hx y hy hxy

lemma Minimal.parents (h : Minimal A T) (hp : Pairs A P) (b : β) (hb : b ∈ T.biUnion A) :
    P b = T.filter (fun i => b ∈ A i) ∧ (P b).card = 2 := by
  obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hb
  obtain ⟨j,hj,hji,hbj⟩ := h.flip hp i hi b hbi
  have hs : {i,j} ⊆ T.filter (fun i => b ∈ A i) := by simp [insert_subset_iff,hi,hj,hbi,hbj]
  have ht : T.filter (fun i => b ∈ A i) ⊆ P b :=
    fun k hk => hp.inc k b (mem_filter.mp hk).2
  have he := hp.size i b hbi
  exact ⟨(eq_of_subset_of_card_le ht (by simpa [he,hji.symm] using card_le_card hs)).symm,he⟩

lemma Minimal.swap (h : Minimal A T) (hp : Pairs A P) (w : α → β → ℕ) :
    (∑ i ∈ T, ∑ b ∈ A i, w i b) = ∑ b ∈ T.biUnion A, ∑ i ∈ P b, w i b := by
  have aux (i : α) (hi : i ∈ T) :
      ∑ b ∈ A i, w i b = ∑ b ∈ T.biUnion A, if b ∈ A i then w i b else 0 := by
    rw [←sum_filter]
    have he : (T.biUnion A).filter (fun b => b ∈ A i) = A i := by
      ext b
      rw [mem_filter]
      exact ⟨fun hb => hb.2,fun hb => ⟨mem_biUnion.mpr ⟨i,hi,hb⟩,hb⟩⟩
    rw [he]
  rw [sum_congr rfl aux,sum_comm]
  refine sum_congr rfl ?_
  intro b hb
  rw [(h.parents hp b hb).1,sum_filter]

lemma Minimal.card (h : Minimal A T) (hp : Pairs A P) : (T.biUnion A).card = T.card := by
  have e := h.swap hp (fun _ _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,hp.two] at e
  rw [sum_congr (s₂ := T.biUnion A) (g := fun _ => 2) rfl
    (fun b hb => (h.parents hp b hb).2),sum_const,smul_eq_mul] at e
  omega

lemma proper_count {U : Finset β} (hu : U.card = 2) (f : β → Bool) :
    Proper U f ↔ (∑ b ∈ U, if f b then 1 else 0 : ℕ) = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hu
  rw [proper_pair hxy,sum_pair hxy]
  cases hx : f x <;> cases hy : f y <;> simp

omit [DecidableEq β] in
lemma Minimal.nonempty (h : Minimal A T) : T.Nonempty := by
  by_contra e
  rw [not_nonempty_iff_eq_empty] at e
  exact h.no ⟨fun _ => false,by simp [e]⟩

lemma Minimal.odd (h : Minimal A T) (hp : Pairs A P) :
    ∀ n : ℕ, T.card ≠ 2*n := by
  obtain ⟨i,hi⟩ := h.nonempty
  obtain ⟨f,hf⟩ := h.erase i hi
  let w := fun b => if f b then 1 else (0:ℕ)
  have hc (j : α) (hj : j ∈ T.erase i) : ∑ b ∈ A j, w b = 1 :=
    (proper_count (hp.two j) f).mp (hf j hj)
  have hbad : ∑ b ∈ A i, w b ≠ 1 := by
    intro he
    refine h.no ⟨f,fun j hj => ?_⟩
    by_cases e : j = i
    · subst j
      exact (proper_count (hp.two i) f).mpr he
    exact hf j (mem_erase.mpr ⟨e,hj⟩)
  have hle : ∑ b ∈ A i, w b ≤ 2 := by
    calc
      _ ≤ ∑ _b ∈ A i, 1 := sum_le_sum fun b _ => by unfold w; split <;> simp
      _ = 2 := by simp [hp.two]
  have he := h.swap hp (fun _ b => w b)
  have hr (b : β) (hb : b ∈ T.biUnion A) : (∑ _i ∈ P b, w b) = 2*w b := by
    rw [sum_const,smul_eq_mul,(h.parents hp b hb).2]
  rw [←add_sum_erase _ _ hi,sum_congr rfl hc,sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem hi,sum_congr rfl hr,←mul_sum] at he
  have hpos := card_pos.mpr h.nonempty
  intro n
  omega

lemma Minimal.bound (h : Minimal A T) (hp : Pairs A P) (g : ℕ)
    (hcolor : ∀ R : Finset α, R.card < g → ∃ f : α → Bool,
      ∀ b ∈ R.biUnion A, P b ⊆ R → Proper (P b) f) : g ≤ (T.biUnion A).card := by
  rw [h.card hp]
  by_contra! ht
  obtain ⟨f,hf⟩ := hcolor T ht
  let w := fun i => if f i then 1 else (0:ℕ)
  have he := h.swap hp (fun i _ => w i)
  have hr (b : β) (hb : b ∈ T.biUnion A) : (∑ i ∈ P b, w i) = 1 := by
    refine (proper_count (h.parents hp b hb).2 f).mp (hf b hb ?_)
    rw [(h.parents hp b hb).1]
    exact filter_subset _ _
  rw [sum_congr rfl hr,sum_const,smul_eq_mul,mul_one,h.card hp] at he
  simp only [sum_const,smul_eq_mul,hp.two,←mul_sum] at he
  exact h.odd hp _ he.symm

def Hits (A : α → Finset β) (T : Finset α) (S : Finset β) :=
  ∀ i ∈ T, ∃ b ∈ A i, b ∈ S

omit [DecidableEq α] in
lemma split_round (hp : Pairs A P) (g : ℕ) (c : β → ℝ)
    (f : β → Bool) (K : Finset β) (hk : K ⊆ T.biUnion A)
    (hf : ∀ i ∈ T, Proper (A i) f ∨ ∃ b ∈ A i, b ∈ K)
    (hkcost : (g : ℝ) * (∑ b ∈ K, c b) ≤ ∑ b ∈ T.biUnion A, c b) :
    ∃ S ⊆ T.biUnion A, Hits A T S ∧
      2 * (g : ℝ) * (∑ b ∈ S, c b) ≤ ((g : ℝ)+1) * ∑ b ∈ T.biUnion A, c b := by
  let B := T.biUnion A
  let V := fun a => K ∪ B.filter (fun b => f b = a)
  have sub (a : Bool) : V a ⊆ B := union_subset hk (filter_subset _ _)
  have all (a : Bool) : Hits A T (V a) := by
    intro i hi
    rcases hf i hi with h|⟨b,hb,hbk⟩
    · obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (hp.two i)
      rw [he,proper_pair hxy] at h
      have hh : f x = a ∨ f y = a := by cases a <;> grind only
      have ne : ∃ b ∈ A i, f b = a := by simpa [he] using hh
      obtain ⟨b,hb,hb'⟩ := ne
      exact ⟨b,hb,mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hb⟩,hb'⟩)⟩
    · exact ⟨b,hb,mem_union_left _ hbk⟩
  have hu : V true ∪ V false = B := by
    apply Subset.antisymm (union_subset (sub true) (sub false))
    intro b hb
    cases e : f b <;> simp [V,hb,e]
  have hi : V true ∩ V false = K := by
    ext b
    simp only [V,mem_inter,mem_union,mem_filter]
    grind only
  have hs := sum_union_inter (s₁:=V true) (s₂:=V false) (f:=c)
  rw [hu,hi] at hs
  rcases le_total (∑ b ∈ V true, c b) (∑ b ∈ V false, c b) with he|he
  · refine ⟨_,sub true,all true,?_⟩
    change _ ≤ ((g:ℝ)+1) * ∑ b ∈ B, c b
    change _ ≤ ∑ b ∈ B, c b at hkcost
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) g)]
  · refine ⟨_,sub false,all false,?_⟩
    change _ ≤ ((g:ℝ)+1) * ∑ b ∈ B, c b
    change _ ≤ ∑ b ∈ B, c b at hkcost
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) g)]

lemma rounding (hp : Pairs A P) (g : ℕ) (hg : 3 ≤ g) (c : β → ℝ)
    (hc : ∀ i b, b ∈ A i → 0 ≤ c b)
    (hcolor : ∀ R : Finset α, R.card < g → ∃ f : α → Bool,
      ∀ b ∈ R.biUnion A, P b ⊆ R → Proper (P b) f) (T : Finset α) :
    ∃ S ⊆ T.biUnion A, Hits A T S ∧
      2 * (g : ℝ) * (∑ b ∈ S, c b) ≤ ((g : ℝ)+1) * ∑ b ∈ T.biUnion A, c b := by
  classical
  have nn (R : Finset α) (b : β) (hb : b ∈ R.biUnion A) : 0 ≤ c b := by
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
    exact hc i b hb
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : Colorable A T
    · obtain ⟨f,hf⟩ := he
      refine split_round hp g c f ∅ (empty_subset _) (fun i hi => Or.inl (hf i hi)) ?_
      simpa using sum_nonneg (nn T)
    obtain ⟨U,hU,hmin⟩ := exists_min_image (T.powerset.filter fun R => ¬Colorable A R)
      Finset.card ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,he⟩⟩
    obtain ⟨hut,hbad⟩ := mem_filter.mp hU
    have sub := mem_powerset.mp hut
    have hm : Minimal A U := by
      refine ⟨hbad,?_⟩
      intro i hi
      by_contra hn
      have hh := hmin (U.erase i) (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset i U).trans sub),hn⟩)
      exact (card_erase_lt_of_mem hi).not_ge hh
    have hbound := hm.bound hp g hcolor
    obtain ⟨b,hb,hcheap⟩ := exists_min_image (U.biUnion A) c (card_pos.mp (by omega))
    obtain ⟨j,hj,hbj⟩ := mem_biUnion.mp hb
    obtain ⟨f,hf⟩ := hm.erase j hj
    have hh (i : α) (hi : i ∈ U) : Proper (A i) f ∨ ∃ b' ∈ A i, b' ∈ ({b} : Finset β) := by
      by_cases e : i = j
      · subst i
        exact Or.inr ⟨b,hbj,mem_singleton_self _⟩
      exact Or.inl (hf _ (mem_erase.mpr ⟨e,hi⟩))
    have hbc : (g:ℝ) * (∑ x ∈ ({b} : Finset β), c x) ≤ ∑ x ∈ U.biUnion A, c x := by
      rw [sum_singleton]
      have lep : (g:ℝ) ≤ (U.biUnion A).card := by exact_mod_cast hbound
      refine le_trans (mul_le_mul_of_nonneg_right lep (hc j b hbj)) ?_
      simpa using sum_le_sum hcheap
    obtain ⟨S,hS,hcov,hcost⟩ := split_round hp g c f {b}
      (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨j,hj,hbj⟩)) hh hbc
    have hlt : T \ U ⊂ T := ⟨sdiff_subset,fun ht => (mem_sdiff.mp (ht (sub hj))).2 hj⟩
    obtain ⟨S',hS',hc',hcost'⟩ := ih _ hlt
    have dis : Disjoint (U.biUnion A) ((T \ U).biUnion A) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx'
      have hi' := hp.inc i x hxi
      rw [(hm.parents hp x hx).1] at hi'
      exact (mem_sdiff.mp hi).2 (mem_filter.mp hi').1
    have hu : U.biUnion A ∪ (T \ U).biUnion A = T.biUnion A := by
      rw [←union_biUnion,union_sdiff_of_subset sub]
    refine ⟨S ∪ S',hu ▸ union_subset_union hS hS',?_,?_⟩
    · intro i hi
      by_cases hin : i ∈ U
      · obtain ⟨x,hx,hxs⟩ := hcov i hin
        exact ⟨x,hx,mem_union_left _ hxs⟩
      obtain ⟨x,hx,hxs⟩ := hc' i (mem_sdiff.mpr ⟨hi,hin⟩)
      exact ⟨x,hx,mem_union_right _ hxs⟩
    rw [sum_union (dis.mono hS hS'),←hu,sum_union dis]
    linarith only [hcost,hcost']

end HpzGirth

open Finset HpzGirth in
theorem hpzGirth :
  ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = 2) →
      let cover := fun S : Finset (Finset (Fin n)) => S ⊆ E ∧ ∀ i : Fin n, ∃ e ∈ S, i ∈ e
      ∀ (g : ℕ), 3 ≤ g →
        (∀ T : Finset (Fin n), T.card < g → ∃ f : Fin n → Bool,
          ∀ e ∈ E, e ⊆ T → ∀ i ∈ e, ∀ j ∈ e, i ≠ j → f i ≠ f j) →
        ∀ (c : Finset (Fin n) → ℝ) (a : Finset (Fin n) → ℕ),
          (∀ e ∈ E, 0 ≤ c e ∧ a e ≤ 2) →
          (∀ i : Fin n, 2 ≤ ∑ e ∈ E.filter (fun e => i ∈ e), a e) →
          ∃ S, cover S ∧ 2 * (g : ℝ) * (∑ e ∈ S, c e) ≤
            ((g : ℝ)+1) * ∑ e ∈ E, c e * (a e : ℝ) := by
  intro n E hE cover g hg hcol c a hc ha
  let Ticket := Σ _ : Finset (Fin n), ℕ
  let tickets := E.sigma (fun e => range (a e))
  let candidates := fun i : Fin n => (E.filter fun e => i ∈ e).sigma (fun e => range (a e))
  have he (i : Fin n) : 2 ≤ (candidates i).card := by
    simpa only [candidates,card_sigma,card_range] using ha i
  choose A hsub hcard using fun i => exists_subset_card_eq (he i)
  let P : Ticket → Finset (Fin n) := Sigma.fst
  have spec (i : Fin n) (b : Ticket) (hb : b ∈ A i) :
      (P b ∈ E ∧ i ∈ P b) ∧ b.2 ∈ range (a (P b)) := by
    have h := mem_sigma.mp (hsub i hb)
    exact ⟨mem_filter.mp h.1,h.2⟩
  have hp : Pairs A P := ⟨hcard,fun i b hb => (spec i b hb).1.2,
    fun i b hb => hE _ (spec i b hb).1.1⟩
  have hcolor (R : Finset (Fin n)) (hr : R.card < g) :
      ∃ f : Fin n → Bool, ∀ b ∈ R.biUnion A, P b ⊆ R → Proper (P b) f := by
    obtain ⟨f,hf⟩ := hcol R hr
    refine ⟨f,?_⟩
    intro b hb h
    obtain ⟨i,_,hbi⟩ := mem_biUnion.mp hb
    exact hf _ (spec i b hbi).1.1 h
  have hall : univ.biUnion A ⊆ tickets := by
    intro b hb
    obtain ⟨i,_,hbi⟩ := mem_biUnion.mp hb
    exact mem_sigma.mpr ⟨(spec i b hbi).1.1,(spec i b hbi).2⟩
  have hn (i : Fin n) (b : Ticket) (hb : b ∈ A i) : 0 ≤ c (P b) :=
    (hc _ (spec i b hb).1.1).1
  obtain ⟨S,hS,hits,hcost⟩ := rounding hp g hg (fun b => c (P b)) hn hcolor univ
  have hsubset : S.image P ⊆ E := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact (mem_sigma.mp (hall (hS hb))).1
  refine ⟨S.image P,⟨hsubset,?_⟩,?_⟩
  · intro i
    obtain ⟨b,hb,hbs⟩ := hits i (mem_univ i)
    exact ⟨P b,mem_image_of_mem P hbs,(spec i b hb).1.2⟩
  have hl : (∑ e ∈ S.image P, c e) ≤ ∑ b ∈ S, c (P b) :=
    sum_image_le_of_nonneg (fun e he => (hc _ (hsubset he)).1)
  have hr : (∑ b ∈ univ.biUnion A, c (P b)) ≤ ∑ e ∈ E, c e * (a e : ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun b => c (P b)) hall
      (fun b hb _ => (hc _ (mem_sigma.mp hb).1).1)) ?_
    unfold tickets P
    rw [sum_sigma]
    exact le_of_eq (sum_congr rfl (fun e _ => by simp [mul_comm]))
  exact le_trans (mul_le_mul_of_nonneg_left hl (by positivity))
    (hcost.trans (mul_le_mul_of_nonneg_left hr (by positivity)))

theorem Conjectures.Goldbach.Hpz85vGirth : (
by
  classical
  exact
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = 2) →
      let cover := fun S : Finset (Finset (Fin n)) => S ⊆ E ∧ ∀ i : Fin n, ∃ e ∈ S, i ∈ e
      ∀ (g : ℕ), 3 ≤ g →
        (∀ T : Finset (Fin n), T.card < g → ∃ f : Fin n → Bool,
          ∀ e ∈ E, e ⊆ T → ∀ i ∈ e, ∀ j ∈ e, i ≠ j → f i ≠ f j) →
        ∀ (c : Finset (Fin n) → ℝ) (a : Finset (Fin n) → ℕ),
          (∀ e ∈ E, 0 ≤ c e ∧ a e ≤ 2) →
          (∀ i : Fin n, 2 ≤ ∑ e ∈ E.filter (fun e => i ∈ e), a e) →
          ∃ S, cover S ∧ 2 * (g : ℝ) * (∑ e ∈ S, c e) ≤
            ((g : ℝ)+1) * ∑ e ∈ E, c e * (a e : ℝ)
) :=
  hpzGirth
