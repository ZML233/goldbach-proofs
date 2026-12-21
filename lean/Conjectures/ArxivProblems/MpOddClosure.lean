import Mathlib
namespace OddMP
open Finset
open scoped Classical
variable {n : ℕ}
abbrev Dig (n : ℕ) := Finset (Fin n × Fin n)
def valid (V : Finset (Fin n)) (D : Dig n) : Prop :=
  (∀ e ∈ D, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) ∧
  (∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2)
def col (D : Dig n) : Prop := ∃ c : Fin n → Bool, ∀ e ∈ D, c e.1 ≠ c e.2
def join (D : Dig n) := Relation.ReflTransGen (fun i j => (i,j) ∈ D ∨ (j,i) ∈ D)
def conn (V : Finset (Fin n)) (D : Dig n) : Prop := ∀ i ∈ V, ∀ j ∈ V, join D i j
def reaches (D : Dig n) := Relation.ReflTransGen (fun i j => (i,j) ∈ D)
noncomputable def len (D : Dig n) (s : Fin n) := (univ.filter (reaches D s)).card
noncomputable def paths (D : Dig n) : Dig n := univ.filter (fun p =>
  (∀ i, (i,p.1) ∉ D) ∧ (∀ j, (p.2,j) ∉ D) ∧
    reaches D p.1 p.2 ∧ 3 ≤ len D p.1 ∧ Odd (len D p.1))
noncomputable def wt (B : Fin n → Fin n → ℝ) (D : Dig n) := ∏ e ∈ D, B e.1 e.2
noncomputable def cl (B : Fin n → Fin n → ℝ) (D : Dig n) :=
  ∏ p ∈ paths D, (1 + B p.2 p.1 / (len D p.1 : ℝ))
noncomputable def fam (V : Finset (Fin n)) : Finset (Dig n) := univ.filter (valid V)
noncomputable def cfam (V : Finset (Fin n)) : Finset (Dig n) := (fam V).filter (conn V)
end OddMP

namespace OddMP
open Finset Relation
open scoped Classical
variable {n : ℕ} {V : Finset (Fin n)} {D : Dig n} {s t u v : Fin n}

private lemma g_fst (hv : valid V D) : Set.InjOn Prod.fst (D : Set (Fin n × Fin n)) := by
  intro e he f hf h
  exact by_contra fun hn => (hv.2 e he f hf hn).1 h

private lemma g_snd (hv : valid V D) : Set.InjOn Prod.snd (D : Set (Fin n × Fin n)) := by
  intro e he f hf h
  exact by_contra fun hn => (hv.2 e he f hf hn).2 h

private lemma g_reach (hv : valid V D) (hc : conn V D) (hs : ∀ i, (i,s) ∉ D)
    (hsV : s ∈ V) (htV : t ∈ V) : reaches D s t := by
  have h := hc s hsV t htV
  clear htV
  induction h with
  | refl => exact .refl
  | @tail u v _ e ih =>
    rcases e with e | e
    · exact ih.tail e
    · rcases ReflTransGen.cases_tail ih with rfl | ⟨w, hw, he⟩
      · exact (hs v e).elim
      · have : w = v := congrArg Prod.fst (g_snd hv he e rfl)
        exact this ▸ hw

private lemma g_noback (hv : valid V D) (hs : ∀ i, (i,s) ∉ D)
    (h : reaches D s u) : ∀ v, (u,v) ∈ D → ¬ reaches D v u := by
  induction h with
  | refl =>
    intro v e h
    rcases ReflTransGen.cases_tail h with rfl | ⟨w, _, he⟩
    · exact hs _ e
    · exact hs w he
  | @tail w u _ e ih =>
    intro v f h
    apply ih u e
    rcases ReflTransGen.cases_tail h with rfl | ⟨z, hz, he⟩
    · exact ((hv.1 _ f).2.2 rfl).elim
    · have : z = w := congrArg Prod.fst (g_snd hv he e rfl)
      exact ReflTransGen.head f (this ▸ hz)

private lemma g_len_step (hv : valid V D) (hs : ∀ i, (i,s) ∉ D)
    (h : reaches D s u) (e : (u,v) ∈ D) : len D u = len D v + 1 := by
  have eq : univ.filter (reaches D u) = insert u (univ.filter (reaches D v)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hw
      rcases ReflTransGen.cases_head hw with h' | ⟨z, he, hz⟩
      · exact Or.inl h'.symm
      · have : z = v := congrArg Prod.snd (g_fst hv he e rfl)
        exact Or.inr (this ▸ hz)
    · rintro (rfl | hw)
      · exact .refl
      · exact ReflTransGen.head e hw
  unfold len
  rw [eq, card_insert_of_notMem (fun hm => g_noback hv hs h v e (mem_filter.mp hm).2)]

private lemma g_sink_len (ht : ∀ i, (t,i) ∉ D) : len D t = 1 := by
  have h : univ.filter (reaches D t) = {t} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact Relation.reflTransGen_iff_eq (r := fun a b => (a,b) ∈ D) (a := t) ht
  rw [len, h, card_singleton]

private lemma g_len (hv : valid V D) (hc : conn V D) (hs : ∀ i, (i,s) ∉ D)
    (hsV : s ∈ V) : len D s = V.card := by
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h => ?_, g_reach hv hc hs hsV⟩
  rcases ReflTransGen.cases_tail h with rfl | ⟨_, _, e⟩
  · exact hsV
  · exact (hv.1 _ e).2.1

private lemma g_color (hv : valid V D) (hc : conn V D) (hs : ∀ i, (i,s) ∉ D) (hsV : s ∈ V) :
    ∀ e ∈ D, decide (Odd (len D e.1)) ≠ decide (Odd (len D e.2)) := by
  rintro ⟨u,v⟩ e
  have h := g_reach hv hc hs hsV (hv.1 _ e).1
  change decide (Odd (len D u)) ≠ decide (Odd (len D v))
  rw [g_len_step hv hs h e]
  by_cases ho : Odd (len D v)
  · rw [decide_eq_true ho, decide_eq_false (mt Nat.odd_add_one.mp (not_not.mpr ho))]
    decide
  · rw [decide_eq_false ho, decide_eq_true (Nat.odd_add_one.mpr ho)]
    decide

private lemma g_has_sink (hv : valid V D) (hs : ∀ i, (i,s) ∉ D) :
    ∃ t, reaches D s t ∧ ∀ i, (t,i) ∉ D := by
  let A := univ.filter (reaches D s)
  have ha : s ∈ A := mem_filter.mpr ⟨mem_univ _, .refl⟩
  obtain ⟨u, hu, hmin⟩ := exists_min_image A (len D) ⟨s, ha⟩
  have h := (mem_filter.mp hu).2
  refine ⟨u, h, fun v e => ?_⟩
  have hm := hmin v (mem_filter.mpr ⟨mem_univ _, h.tail e⟩)
  have := g_len_step hv hs h e
  omega

private lemma g_join (h : reaches D s t) : join D s t ∧ join D t s := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ e ih => exact ⟨ih.1.tail (.inl e), ReflTransGen.head (.inr e) ih.2⟩

private lemma g_erase_conn (hc : conn V D) {e : Fin n × Fin n}
    (h : reaches (D.erase e) e.2 e.1) : conn V (D.erase e) := by
  intro i hi j hj
  have h₁ := hc i hi j hj
  clear hj
  induction h₁ with
  | refl => exact .refl
  | @tail u v _ f ih =>
    apply ih.trans
    rcases f with f | f
    · by_cases he : (u,v) = e
      · subst e
        exact (g_join h).2
      · exact .single (.inl (mem_erase.mpr ⟨he, f⟩))
    · by_cases he : (v,u) = e
      · subst e
        exact (g_join h).1
      · exact .single (.inr (mem_erase.mpr ⟨he, f⟩))

private lemma g_endpoint (hv : valid V D) (ht : ∀ i, (t,i) ∉ D)
    (h : reaches D s t) (hl : 3 ≤ len D s) : s ∈ V ∧ t ∈ V ∧ s ≠ t := by
  have hne : s ≠ t := by
    rintro rfl
    rw [g_sink_len ht] at hl
    omega
  exact ⟨by
    obtain ⟨_, e, _⟩ := (ReflTransGen.cases_head h).resolve_left hne
    exact (hv.1 _ e).1, by
    obtain ⟨_, _, e⟩ := (ReflTransGen.cases_tail h).resolve_left (Ne.symm hne)
    exact (hv.1 _ e).2.1, hne⟩

private lemma g_cmp (h : reaches D s t) (c d : Fin n → Bool)
    (hc : ∀ e ∈ D, c e.1 ≠ c e.2) (hd : ∀ e ∈ D, d e.1 ≠ d e.2) :
    c s = c t ↔ d s = d t := by
  have bar : ∀ x y z : Bool, y ≠ z → (x = z ↔ ¬ x = y) := by decide
  induction h with
  | refl => simp
  | @tail u v _ e ih =>
    exact (bar (c s) (c u) (c v) (hc _ e)).trans
      ((not_congr ih).trans (bar (d s) (d u) (d v) (hd _ e)).symm)

theorem path_fresh {p : Fin n × Fin n} (hp : p ∈ paths D) : p.swap ∉ D :=
  (mem_filter.mp hp).2.1 p.2

private lemma g_unique (hv : valid V D) (hc : conn V D)
    {p q : Fin n × Fin n} (hp : p ∈ paths D) (hq : q ∈ paths D) : p = q := by
  obtain ⟨hs, ht, h, hl, _⟩ := (mem_filter.mp hp).2
  obtain ⟨hs', ht', h', hl', _⟩ := (mem_filter.mp hq).2
  have hV := g_endpoint hv ht h hl
  have hV' := g_endpoint hv ht' h' hl'
  have eq : p.1 = q.1 := by
    rcases ReflTransGen.cases_tail (g_reach hv hc hs hV.1 hV'.1) with he | ⟨w, _, e⟩
    · exact he.symm
    · exact (hs' w e).elim
  apply Prod.ext eq
  have hq' : reaches D p.1 q.2 := eq.symm ▸ h'
  have hu : Relator.RightUnique (fun i j => (i,j) ∈ D) :=
    fun _ _ _ e f => congrArg Prod.snd (g_fst hv e f rfl)
  rcases ReflTransGen.total_of_right_unique hu h hq' with ha | ha
  · rcases ReflTransGen.cases_head ha with he | ⟨w, e, _⟩
    · exact he
    · exact (ht w e).elim
  · rcases ReflTransGen.cases_head ha with he | ⟨w, e, _⟩
    · exact he.symm
    · exact (ht' w e).elim

theorem path_info (hv : valid V D) (hc : conn V D) {p : Fin n × Fin n}
    (hp : p ∈ paths D) :
    paths D = {p} ∧ len D p.1 = V.card ∧ valid V (insert p.swap D) ∧
    conn V (insert p.swap D) ∧ ¬ col (insert p.swap D) := by
  obtain ⟨hs, ht, h, hl, ho⟩ := (mem_filter.mp hp).2
  obtain ⟨hsV, htV, hne⟩ := g_endpoint hv ht h hl
  refine ⟨?_, g_len hv hc hs hsV, ?_, ?_, ?_⟩
  · ext q
    rw [mem_singleton]
    exact ⟨fun hq => g_unique hv hc hq hp, fun he => he.symm ▸ hp⟩
  · have hnew : ∀ f ∈ D, p.2 ≠ f.1 ∧ p.1 ≠ f.2 := by
      rintro ⟨u,v⟩ hf
      change p.2 ≠ u ∧ p.1 ≠ v
      exact ⟨fun he => ht v (he.symm ▸ hf), fun he => hs u (he.symm ▸ hf)⟩
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨htV, hsV, hne.symm⟩
      · exact hv.1 _ he
    · intro e he f hf hne'
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
      · contradiction
      · exact hnew _ hf
      · exact ⟨(hnew _ he).1.symm, (hnew _ he).2.symm⟩
      · exact hv.2 _ he _ hf hne'
  · intro i hi j hj
    exact ReflTransGen.mono (r := fun i j => (i,j) ∈ D ∨ (j,i) ∈ D)
      (fun _ _ e => e.imp mem_insert_of_mem mem_insert_of_mem)
      i j (hc i hi j hj)
  · rintro ⟨c, hcol⟩
    have hD : ∀ e ∈ D, c e.1 ≠ c e.2 := fun _ he => hcol _ (mem_insert_of_mem he)
    have he := g_cmp h c (fun u => decide (Odd (len D u))) hD (g_color hv hc hs hsV)
    apply hcol _ (mem_insert_self p.swap D)
    exact (he.mpr (by rw [g_sink_len ht, decide_eq_true ho]; decide)).symm

theorem bad_info (hv : valid V D) (hc : conn V D) (hb : ¬ col D) :
    D.card = V.card ∧ ∀ e ∈ D, conn V (D.erase e) ∧ col (D.erase e) ∧
    e.swap ∈ paths (D.erase e) := by
  have hin : D.image Prod.snd = V := by
    ext i
    constructor
    · intro hi
      obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      exact (hv.1 _ he).2.1
    · intro hi
      by_contra h
      have hs : ∀ j, (j,i) ∉ D := fun j e => h (mem_image.mpr ⟨(j,i), e, rfl⟩)
      exact hb ⟨fun i => decide (Odd (len D i)), g_color hv hc hs hi⟩
  have hcard : D.card = V.card := by rw [← hin, card_image_of_injOn (g_snd hv)]
  have hout : D.image Prod.fst = V := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      exact (hv.1 _ he).1
    · rw [card_image_of_injOn (g_fst hv), hcard]
  refine ⟨hcard, ?_⟩
  rintro ⟨t,s⟩ e
  let E := D.erase (t,s)
  have hv' : valid V E :=
    ⟨fun _ ha => hv.1 _ (mem_of_mem_erase ha),
     fun _ ha _ hb' => hv.2 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb')⟩
  have hs : ∀ i, (i,s) ∉ E := by
    intro i hi
    exact (mem_erase.mp hi).1 (g_snd hv (mem_of_mem_erase hi) e rfl)
  have ht : ∀ i, (t,i) ∉ E := by
    intro i hi
    exact (mem_erase.mp hi).1 (g_fst hv (mem_of_mem_erase hi) e rfl)
  obtain ⟨htV, hsV, hne⟩ := hv.1 _ e
  have h : reaches E s t := by
    obtain ⟨u, hu, hu'⟩ := g_has_sink hv' hs
    have huV : u ∈ V := by
      rcases ReflTransGen.cases_tail hu with rfl | ⟨_, _, f⟩
      · exact hsV
      · exact (hv'.1 _ f).2.1
    rw [← hout] at huV
    obtain ⟨⟨u,v⟩, f, rfl⟩ := mem_image.mp huV
    have eq : (u,v) = (t,s) := by
      by_contra hne'
      exact hu' v (mem_erase.mpr ⟨hne', f⟩)
    have huT : u = t := congrArg Prod.fst eq
    subst u
    exact hu
  have hc' : conn V E := g_erase_conn hc (e := (t,s)) h
  let c := fun i => decide (Odd (len E i))
  have hcE : ∀ f ∈ E, c f.1 ≠ c f.2 := g_color hv' hc' hs hsV
  have heq : c t = c s := by
    by_contra hne'
    apply hb
    refine ⟨c, fun f hf => ?_⟩
    by_cases he : f = (t,s)
    · subst f
      exact hne'
    · exact hcE _ (mem_erase.mpr ⟨he, hf⟩)
  have ho : Odd (len E s) := by
    apply of_decide_eq_true
    change c s = true
    rw [← heq]
    simp [c, g_sink_len ht]
  have hle : 2 ≤ len E s := by
    rw [g_len hv' hc' hs hsV]
    have sub : ({t,s} : Finset (Fin n)) ⊆ V := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact htV
      · rw [mem_singleton] at hi
        subst i
        exact hsV
    simpa [show t ≠ s from hne] using card_le_card sub
  have hl : 3 ≤ len E s := by
    obtain ⟨k, hk⟩ := ho
    omega
  exact ⟨hc', ⟨c, hcE⟩, mem_filter.mpr ⟨mem_univ _, hs, ht, h, hl, ho⟩⟩

end OddMP

namespace OddMP
open Finset
open scoped Classical
variable {n : ℕ} {V : Finset (Fin n)} {D : Dig n}

set_option maxHeartbeats 1000000 in
theorem connected_sum {n : ℕ} (B : Fin n → Fin n → ℝ) (V : Finset (Fin n)) :
    (∑ D ∈ cfam V, wt B D) = ∑ D ∈ (cfam V).filter col, wt B D * cl B D := by
  let good := (cfam V).filter col
  let bad := (cfam V).filter (fun D => ¬col D)
  have hg (D : Dig n) (h : D ∈ good) : valid V D ∧ conn V D ∧ col D := by
    simpa only [good, cfam, fam, mem_filter, mem_univ, true_and, and_assoc] using h
  have hb (D : Dig n) (h : D ∈ bad) : valid V D ∧ conn V D ∧ ¬ col D := by
    simpa only [bad, cfam, fam, mem_filter, mem_univ, true_and, and_assoc] using h
  have hgood : (∑ D ∈ good, wt B D * cl B D) =
      (∑ D ∈ good, wt B D) + ∑ D ∈ good, ∑ p ∈ paths D, wt B (insert p.swap D) / V.card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun D hD => ?_
    obtain ⟨hv,hc,_⟩ := hg D hD
    rcases (paths D).eq_empty_or_nonempty with he | ⟨p,hp⟩
    · simp [cl, he]
    obtain ⟨h1,h2,_⟩ := path_info hv hc hp
    unfold cl wt
    rw [h1, prod_singleton, sum_singleton, prod_insert (path_fresh hp), h2]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hbad : (∑ D ∈ bad, wt B D) = ∑ D ∈ bad, ∑ _e ∈ D, wt B D / V.card := by
    refine sum_congr rfl fun D hD => ?_
    obtain ⟨hv,hc,hn⟩ := hb D hD
    have hnz : D ≠ ∅ := by
      rintro rfl
      exact hn ⟨fun _ => false, by simp⟩
    have hcard := (bad_info hv hc hn).1
    have hne : (V.card : ℝ) ≠ 0 := by
      rw [← hcard]
      exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hnz)
    rw [sum_const, nsmul_eq_mul, hcard]
    field_simp
  rw [← sum_filter_add_sum_filter_not (cfam V) col (wt B), hgood, hbad]
  congr 1
  rw [sum_sigma' bad (fun D => D) (fun D _ => wt B D / V.card),
      sum_sigma' good paths (fun D p => wt B (insert p.swap D) / V.card)]
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2.swap⟩)
      (fun y _ => ⟨insert y.2.swap y.1, y.2.swap⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D,e⟩ hx
    obtain ⟨hd, he⟩ := mem_sigma.mp hx
    obtain ⟨hv,hc,hn⟩ := hb D hd
    obtain ⟨hc',hg',hp⟩ := (bad_info hv hc hn).2 e he
    have hv' : valid V (D.erase e) :=
      ⟨fun a ha => hv.1 a (mem_of_mem_erase ha),
       fun a ha b hb' => hv.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb')⟩
    exact mem_sigma.mpr ⟨by simp [good, cfam, fam, hv', hc', hg'], hp⟩
  · rintro ⟨D,p⟩ hx
    obtain ⟨hd, hp⟩ := mem_sigma.mp hx
    obtain ⟨hv,hc,_⟩ := hg D hd
    obtain ⟨_,_,hv',hc',hn⟩ := path_info hv hc hp
    exact mem_sigma.mpr ⟨by simp [bad, cfam, fam, hv', hc', hn], mem_insert_self _ _⟩
  · rintro ⟨D,e⟩ hx
    have he : e ∈ D := (mem_sigma.mp hx).2
    simp [insert_erase he]
  · rintro ⟨D,p⟩ hx
    have hp : p ∈ paths D := (mem_sigma.mp hx).2
    simp [erase_insert (path_fresh hp)]
  · rintro ⟨D,e⟩ hx
    have he : e ∈ D := (mem_sigma.mp hx).2
    simp [insert_erase he]

end OddMP

namespace OddMP
open Finset
open scoped Classical
variable {n : ℕ} {V W : Finset (Fin n)} {D E : Dig n}

private theorem cl_start {p : Fin n × Fin n} (hv : valid V D)
    (hp : p ∈ paths D) : p.1 ∈ V := by
  by_contra hs
  have hsub : (univ.filter (reaches D p.1)) ⊆ {p.1} := by
    intro t ht
    apply mem_singleton.mpr
    have h := (mem_filter.mp ht).2
    clear ht
    unfold reaches at h
    induction h with
    | refl => rfl
    | tail _ he ih =>
      exact (hs (ih ▸ (hv.1 _ he).1)).elim
  have hle : len D p.1 ≤ 1 := by simpa [len] using card_le_card hsub
  have hge := (mem_filter.mp hp).2.2.2.2.1
  omega

private theorem cl_restrict (hv : valid V D) (hw : valid W E) (hd : Disjoint V W)
    (p : Fin n × Fin n) (hs : p.1 ∉ W) :
    len (D ∪ E) p.1 = len D p.1 ∧ (p ∈ paths (D ∪ E) ↔ p ∈ paths D) := by
  have hres (t : Fin n) (h : reaches (D ∪ E) p.1 t) : reaches D p.1 t ∧ t ∉ W := by
    unfold reaches at *
    induction h with
    | refl => exact ⟨.refl, hs⟩
    | tail _ he ih =>
      rcases mem_union.mp he with h | h
      · exact ⟨ih.1.tail h, disjoint_left.mp hd (hv.1 _ h).2.1⟩
      · exact (ih.2 (hw.1 _ h).1).elim
  have heq : reaches (D ∪ E) p.1 = reaches D p.1 := by
    funext t
    apply propext
    refine ⟨fun h => (hres t h).1, ?_⟩
    intro h
    unfold reaches at h ⊢
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail (mem_union.mpr (.inl he))
  have hl : len (D ∪ E) p.1 = len D p.1 := by unfold len; rw [heq]
  refine ⟨hl, ?_⟩
  simp only [paths, mem_filter, mem_univ, true_and, hl, heq]
  constructor
  · rintro ⟨hi,ho,hr⟩
    exact ⟨fun i h => hi i (mem_union.mpr (.inl h)), fun j h => ho j (mem_union.mpr (.inl h)), hr⟩
  · rintro ⟨hi,ho,hr,hrest⟩
    have ht := (hres p.2 (heq.symm ▸ hr)).2
    exact ⟨fun i h => (mem_union.mp h).elim (hi i) (fun e => hs (hw.1 _ e).2.1),
      fun j h => (mem_union.mp h).elim (ho j) (fun e => ht (hw.1 _ e).1), hr, hrest⟩

theorem cl_union {n : ℕ} {V W : Finset (Fin n)} {D E : Dig n} (B : Fin n → Fin n → ℝ)
    (hv : valid V D) (hw : valid W E) (hd : Disjoint V W) :
    cl B (D ∪ E) = cl B D * cl B E := by
  have left (p) (hp : p ∈ paths D) := cl_restrict hv hw hd p (disjoint_left.mp hd (cl_start hv hp))
  have right (p) (hp : p ∈ paths E) := cl_restrict hw hv hd.symm p (disjoint_left.mp hd.symm (cl_start hw hp))
  have hpaths : paths (D ∪ E) = paths D ∪ paths E := by
    ext p
    rw [mem_union]
    constructor
    · intro hp
      by_cases hs : p.1 ∈ W
      · rw [union_comm] at hp
        exact .inr ((cl_restrict hw hv hd.symm p (disjoint_left.mp hd.symm hs)).2.mp hp)
      · exact .inl ((cl_restrict hv hw hd p hs).2.mp hp)
    · rintro (hp | hp)
      · exact (left p hp).2.mpr hp
      · rw [union_comm]
        exact (right p hp).2.mpr hp
  have hdis : Disjoint (paths D) (paths E) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp hd (cl_start hv h) (cl_start hw k)
  unfold cl
  rw [hpaths, prod_union hdis]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    rw [(left p hp).1]
  · refine prod_congr rfl fun p hp => ?_
    rw [union_comm, (right p hp).1]

end OddMP

namespace OddMP
open Finset
open scoped Classical
variable {n : ℕ} {V W U : Finset (Fin n)} {D E : Dig n} {i j : Fin n}
noncomputable def sect (D : Dig n) (W : Finset (Fin n)) := D.filter (fun e => e.1 ∈ W)
noncomputable def part (V : Finset (Fin n)) (D : Dig n) (i : Fin n) := V.filter (join D i)

lemma cpSymm (h : join D i j) : join D j i := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head e.symm ih

lemma cpValidU (hv : valid W D) (hu : valid U E) (hd : Disjoint W U) :
    valid (W ∪ U) (D ∪ E) := by
  constructor
  · intro e he
    rcases mem_union.mp he with h|h
    · exact ⟨mem_union_left _ (hv.1 e h).1, mem_union_left _ (hv.1 e h).2.1, (hv.1 e h).2.2⟩
    · exact ⟨mem_union_right _ (hu.1 e h).1, mem_union_right _ (hu.1 e h).2.1, (hu.1 e h).2.2⟩
  · intro e he f hf hne
    rcases mem_union.mp he with h|h <;> rcases mem_union.mp hf with g|g
    · exact hv.2 e h f g hne
    · exact ⟨fun z => disjoint_left.mp hd (hv.1 e h).1 (z.symm ▸ (hu.1 f g).1),
          fun z => disjoint_left.mp hd (hv.1 e h).2.1 (z.symm ▸ (hu.1 f g).2.1)⟩
    · exact ⟨fun z => disjoint_left.mp hd (hv.1 f g).1 (z ▸ (hu.1 e h).1),
          fun z => disjoint_left.mp hd (hv.1 f g).2.1 (z ▸ (hu.1 e h).2.1)⟩
    · exact hu.2 e h f g hne

lemma cpRest (hv : valid V D) (hw : ∀ e ∈ D, e.1 ∈ W ↔ e.2 ∈ W) :
    valid W (sect D W) ∧ valid (V \ W) (sect D (V \ W)) ∧
    sect D W ∪ sect D (V \ W) = D := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    exact ⟨h,(hw e he).mp h,(hv.1 e he).2.2⟩
  · exact fun e he f hf => hv.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    exact ⟨h,mem_sdiff.mpr ⟨(hv.1 e he).2.1,mt (hw e he).mpr (mem_sdiff.mp h).2⟩,(hv.1 e he).2.2⟩
  · exact fun e he f hf => hv.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  · ext e
    simp only [sect, mem_union, mem_filter, mem_sdiff]
    by_cases he : e ∈ D
    · simp [he,(hv.1 e he).1]
      exact em _
    · simp [he]

lemma cpSectU (hv : valid W D) (hu : valid U E) (hd : Disjoint W U) :
    sect (D ∪ E) W = D := by
  ext e
  simp only [sect, mem_filter, mem_union]
  exact ⟨fun ⟨h, hw⟩ => h.resolve_right (fun he => disjoint_left.mp hd hw (hu.1 e he).1),
    fun h => ⟨.inl h, (hv.1 e h).1⟩⟩

lemma cpPartU (hv : valid W D) (hu : valid U E) (hd : Disjoint W U)
    (hs : W ⊆ V) (hi : i ∈ W) (hc : conn W D) : part V (D ∪ E) i = W := by
  ext j
  rw [part,mem_filter]
  constructor
  · intro hh
    have h := hh.2
    clear hh
    induction h with
    | refl => exact hi
    | tail h edge ih =>
      rcases edge with e|e
      · rcases mem_union.mp e with e|e
        · exact (hv.1 _ e).2.1
        · exact False.elim (disjoint_left.mp hd ih (hu.1 _ e).1)
      · rcases mem_union.mp e with e|e
        · exact (hv.1 _ e).1
        · exact False.elim (disjoint_left.mp hd ih (hu.1 _ e).2.1)
  · intro hj
    refine ⟨hs hj, ?_⟩
    have h := hc i hi j hj
    clear hj
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih (Or.imp (mem_union_left _) (mem_union_left _) e)

lemma cpPartSub (hv : valid V D) (hi : i ∈ V) (h : join D i j) :
    join (sect D (part V D i)) i j ∧ j ∈ V := by
  induction h with
  | refl => exact ⟨.refl,hi⟩
  | @tail a b h edge ih =>
    rcases edge with e|e
    · exact ⟨.tail ih.1 (.inl (mem_filter.mpr ⟨e,mem_filter.mpr ⟨ih.2,h⟩⟩)),(hv.1 _ e).2.1⟩
    · have hb := (hv.1 _ e).1
      exact ⟨.tail ih.1 (.inr (mem_filter.mpr ⟨e,mem_filter.mpr ⟨hb,.tail h (.inr e)⟩⟩)),hb⟩

lemma cpSplit (hv : valid V D) (hi : i ∈ V) :
    let A := part V D i
    (A ⊆ V ∧ i ∈ A) ∧ (valid A (sect D A) ∧ conn A (sect D A)) ∧
    valid (V \ A) (sect D (V \ A)) ∧ sect D A ∪ sect D (V \ A) = D := by
  intro A
  have hw : ∀ e ∈ D, e.1 ∈ A ↔ e.2 ∈ A := by
    intro e he
    simp only [A,part,mem_filter,(hv.1 e he).1,(hv.1 e he).2.1,true_and]
    exact ⟨fun h => h.tail (.inl he),fun h => h.tail (.inr he)⟩
  obtain ⟨h1,h2,h3⟩ := cpRest hv hw
  refine ⟨⟨filter_subset _ _,mem_filter.mpr ⟨hi,.refl⟩⟩,⟨h1,?_⟩,h2,h3⟩
  intro a ha b hb
  exact (cpSymm (cpPartSub hv hi (mem_filter.mp ha).2).1).trans (cpPartSub hv hi (mem_filter.mp hb).2).1

def multiplicativeOn (f : Dig n → ℝ) : Prop :=
  ∀ {V W : Finset (Fin n)} {D E : Dig n}, valid V D → valid W E → Disjoint V W →
    f (D ∪ E) = f D * f E

lemma split_fam (f : Dig n → ℝ) (hf : multiplicativeOn f) (hi : i ∈ V) :
    (∑ D ∈ fam V, f D) =
      ∑ W ∈ V.powerset.filter (fun A => i ∈ A), (∑ D ∈ cfam W, f D) * ∑ E ∈ fam (V \ W), f E := by
  simp_rw [sum_mul_sum]
  let s := V.powerset.filter (fun A => i ∈ A)
  let t := fun W => cfam W ×ˢ fam (V \ W)
  let g := fun (_ : Finset (Fin n)) (p : Dig n × Dig n) => f p.1 * f p.2
  have ha := sum_sigma' s t g
  simp only [t,g,sum_product] at ha
  rw [ha]
  let F := fun D : Dig n => (⟨part V D i,sect D (part V D i),sect D (V \ part V D i)⟩ :
    Σ _ : Finset (Fin n), Dig n × Dig n)
  have memF : ∀ D ∈ fam V, F D ∈ s.sigma t := by
    intro D h
    have hv := (mem_filter.mp h).2
    obtain ⟨⟨hW,hiW⟩,⟨hA,hc⟩,hB,_⟩ := cpSplit hv hi
    simp only [F,s,t,mem_sigma,mem_filter,mem_powerset,mem_product,cfam,fam,mem_univ,true_and]
    exact ⟨⟨hW,hiW⟩,⟨hA,hc⟩,hB⟩
  refine sum_bij' (fun D _ => F D) (fun x _ => x.2.1 ∪ x.2.2) memF ?_ ?_ ?_ ?_
  · rintro ⟨W,D,E⟩ hx
    simp only [s,mem_sigma,mem_filter,mem_powerset,mem_product,cfam,fam,mem_univ,true_and] at hx ⊢
    have hu := cpValidU hx.2.1.1 hx.2.2 disjoint_sdiff
    rwa [union_sdiff_of_subset hx.1.1] at hu
  · intro D h
    exact (cpSplit (mem_filter.mp h).2 hi).2.2.2
  · rintro ⟨W,D,E⟩ hx
    simp only [s,mem_sigma,mem_filter,mem_powerset,mem_product,cfam,fam,mem_univ,true_and] at hx
    obtain ⟨⟨hs,hiW⟩,⟨hv,hc⟩,hu⟩ := hx
    have h₁ := cpPartU hv hu disjoint_sdiff hs hiW hc
    have h₂ := cpSectU hv hu disjoint_sdiff
    have h₃ := cpSectU hu hv disjoint_sdiff.symm
    rw [union_comm] at h₃
    simp only [F,h₁,h₂,h₃]
  · intro D h
    obtain ⟨_,⟨hv,_⟩,hu,hde⟩ := cpSplit (mem_filter.mp h).2 hi
    exact (congrArg f hde).symm.trans (hf hv hu disjoint_sdiff)

theorem sum_from_connected (f g : Dig n → ℝ) (hf : multiplicativeOn f) (hg : multiplicativeOn g)
    (h : ∀ W, (∑ D ∈ cfam W, f D) = ∑ D ∈ cfam W, g D) (V : Finset (Fin n)) :
    (∑ D ∈ fam V, f D) = ∑ D ∈ fam V, g D := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · subst V
      have hb : cfam (∅ : Finset (Fin n)) = fam ∅ := by
        exact filter_true_of_mem (fun _ _ => by simp [conn])
      rw [← hb]
      exact h _
    · rw [split_fam f hf hi, split_fam g hg hi]
      apply sum_congr rfl
      intro W hW
      obtain ⟨hs,hw⟩ := mem_filter.mp hW
      rw [h W,ih _ (sdiff_ssubset (mem_powerset.mp hs) ⟨i,hw⟩)]
end OddMP

namespace OddMP
open Finset
open scoped Classical
variable {n : ℕ}

private lemma glue_col {V W : Finset (Fin n)} {D E : Dig n}
    (hv : valid V D) (hw : valid W E) (hd : Disjoint V W) :
    col (D ∪ E) ↔ col D ∧ col E := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨⟨c, fun e he => h e (mem_union_left _ he)⟩,
      ⟨c, fun e he => h e (mem_union_right _ he)⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd'⟩⟩
    refine ⟨fun i => if i ∈ V then c i else d i, ?_⟩
    intro e he
    rcases mem_union.mp he with h | h
    · simpa only [ite_eq_left (hv.1 _ h).1, ite_eq_left (hv.1 _ h).2.1] using hc e h
    · have no {i} (hi : i ∈ W) : i ∉ V := disjoint_left.mp hd.symm hi
      simpa only [ite_eq_right (no (hw.1 _ h).1), ite_eq_right (no (hw.1 _ h).2.1)] using hd' e h

private lemma glue_wt (B : Fin n → Fin n → ℝ) : multiplicativeOn (wt B) := by
  intro V W D E hv hw hd
  exact prod_union (disjoint_left.mpr (fun e he he' =>
    disjoint_left.mp hd (hv.1 e he).1 (hw.1 e he').1))

private lemma glue_all (B : Fin n → Fin n → ℝ) (V : Finset (Fin n)) :
    (∑ D ∈ fam V, wt B D) = ∑ D ∈ (fam V).filter col, wt B D * cl B D := by
  let g := fun D : Dig n => if col D then wt B D * cl B D else 0
  have hg : multiplicativeOn g := by
    intro U W D E hv hw hd
    unfold g
    rw [glue_col hv hw hd, glue_wt B hv hw hd, cl_union B hv hw hd]
    by_cases h : col D <;> by_cases h' : col E <;> simp [h, h']
    ring
  have he (W : Finset (Fin n)) : (∑ D ∈ cfam W, wt B D) = ∑ D ∈ cfam W, g D := by
    rw [connected_sum, sum_filter]
  rw [sum_filter]
  exact sum_from_connected (wt B) g (glue_wt B) hg he V

theorem second :
∀ (N : ℕ) (B : Fin N → Fin N → ℝ),
(∀ i j, B i j = B j i ∧ 0 ≤ B i j) → (∀ i, B i i = 0) →
letI := Classical.propDecidable
let arcs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1 ≠ e.2)
let weight := fun D : Finset (Fin N × Fin N) => ∏ e ∈ D, B e.1 e.2
let edges := arcs.filter (fun e => e.1 < e.2)
let matching := fun M : Finset (Fin N × Fin N) =>
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
let Z := ∑ M ∈ edges.powerset.filter matching, weight M
let partialPerm := fun D : Finset (Fin N × Fin N) =>
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2
let family := arcs.powerset.filter partialPerm
let good := family.filter (fun D => ∃ c : Fin N → Bool, ∀ e ∈ D, c e.1 ≠ c e.2)
let closure := fun D : Finset (Fin N × Fin N) =>
  let reach := Relation.ReflTransGen (fun i j => (i, j) ∈ D)
  let size := fun s => (Finset.univ.filter (reach s)).card
  let paths := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p =>
    (∀ i, (i, p.1) ∉ D) ∧ (∀ j, (p.2, j) ∉ D) ∧
    reach p.1 p.2 ∧ 3 ≤ size p.1 ∧ Odd (size p.1))
  ∏ p ∈ paths, (1 + B p.2 p.1 / (size p.1 : ℝ))
(∑ D ∈ family, weight D) = ∑ D ∈ good, weight D * closure D := by
  intro N B _ _ arcs weight edges matching Z partialPerm family good closure
  let _ := Classical.propDecidable
  have hf : family = fam univ := by
    ext D
    simp only [family, fam, mem_filter, mem_powerset, mem_univ, true_and]
    unfold valid
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h e he
      exact ⟨mem_univ _, mem_univ _, (mem_filter.mp (h he)).2⟩
    · intro h e he
      exact mem_filter.mpr ⟨mem_univ _, (h e he).2.2⟩
  have hg : good = (fam univ).filter col := by
    rw [← hf]
    unfold good col
    congr
  have hcl : closure = cl B := by
    funext D
    dsimp only [closure, cl, paths, len, reaches]
    congr
  rw [hf, hg, hcl]
  exact glue_all B univ

end OddMP

namespace MpDouble

open Finset Equiv.Perm

noncomputable section

private lemma colorPerm {α : Type} [Finite α] [Encodable α]
    (f g : Equiv.Perm α) (ff : ∀ x, f (f x) = x) (gg : ∀ x, g (g x) = x)
    (hf : ∀ x, f x ≠ x) (hg : ∀ x, g x ≠ x) :
    ∃ c : α → Bool, ∀ x, c x ≠ c (f x) ∧ c x ≠ c (g x) := by
  classical
  let p := f*g
  have sep (n : ℕ) (x : α) : (p^n) x ≠ f x ∧ (p^n) x ≠ g x := by
    induction n generalizing x with
    | zero => simpa using And.intro (hf x).symm (hg x).symm
    | succ n ih =>
      constructor
      · rw [pow_succ', mul_apply]
        change f (g ((p^n) x)) ≠ f x
        intro e
        apply (ih x).2
        rw [← gg ((p^n) x), f.injective e]
      · rw [pow_succ, mul_apply]
        change (p^n) (f (g x)) ≠ g x
        simpa only [ff] using (ih (f (g x))).1
  have ex (s : α → Prop) (hs : ∃ a, s a) : ∃ a, s a := hs
  let rep := fun x => Classical.choose (ex (p.SameCycle x) ⟨x, .rfl⟩)
  have spec (x) : p.SameCycle x (rep x) := Classical.choose_spec (ex (p.SameCycle x) ⟨x,.rfl⟩)
  have eq (x y) (e : p.SameCycle x y) : rep x = rep y := by
    have h : p.SameCycle x = p.SameCycle y :=
      funext fun z => propext ⟨e.symm.trans, e.trans⟩
    unfold rep
    congr 1
  let r := fun x => Encodable.encode (rep x)
  refine ⟨fun x => decide (r x < r (f x)), ?_⟩
  intro x
  have ne : r x ≠ r (f x) := by
    intro e
    have e' : rep x = rep (f x) := Encodable.encode_injective e
    obtain ⟨n,hn⟩ := ((spec x).trans (e' ▸ (spec (f x)).symm : p.SameCycle (rep x) (f x))).exists_nat_pow_eq
    exact (sep n x).1 hn
  have e1 : r (f x) = r (g x) := by
    apply congrArg Encodable.encode
    apply eq
    have h : p (g x) = f x := by simp [p,gg]
    rw [← h]
    exact sameCycle_apply_left.mpr .rfl
  have e2 : r (f (g x)) = r x := by
    apply congrArg Encodable.encode
    apply eq
    change p.SameCycle (p x) x
    exact sameCycle_apply_left.mpr .rfl
  dsimp only
  rw [ff,e2,← e1]
  rcases lt_or_gt_of_ne ne with h|h <;> simp [h,not_lt.mpr h.le]

variable {N : ℕ}

private abbrev Edge (N : ℕ) := Fin N × Fin N
private abbrev Graph (N : ℕ) := Finset (Edge N)

private def Matching (M : Graph N) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
private def Ordered (M : Graph N) : Prop := ∀ e ∈ M, e.1 < e.2
private def Adj (M : Graph N) (a b : Fin N) := (a,b) ∈ M ∨ (b,a) ∈ M

private lemma invol (M : Graph N) (hM : Matching M) (ho : Ordered M) :
    ∃ f : Equiv.Perm (Fin N × Bool), (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
      (∀ e ∈ M, f (e.1,false) = (e.2,false)) := by
  classical
  have uniq {a b d : Fin N} (h : Adj M a b) (k : Adj M a d) : b = d := by
    unfold Adj at h k
    unfold Matching at hM
    grind
  have neq {a b : Fin N} (h : Adj M a b) : b ≠ a := by
    rcases h with h|h
    · exact (ho _ h).ne'
    · exact (ho _ h).ne
  let f := fun x : Fin N × Bool =>
    if h : ∃ y, Adj M x.1 y then (Classical.choose h, x.2) else (x.1,!x.2)
  have val (a b : Fin N) (i : Bool) (h : Adj M a b) : f (a,i) = (b,i) := by
    have e : ∃ y, Adj M a y := ⟨b,h⟩
    simp only [f,dite_eq_left e,uniq (Classical.choose_spec e) h]
  have hf (x) : f (f x) = x ∧ f x ≠ x := by
    obtain ⟨a,i⟩ := x
    by_cases h : ∃ b, Adj M a b
    · obtain ⟨b,h⟩ := h
      rw [val a b i h,val b a i (Or.symm h)]
      simp [neq h]
    · simp [f,h]
  exact ⟨⟨f,f,fun x => (hf x).1,fun x => (hf x).1⟩,
    fun x => (hf x).1,fun x => (hf x).2,fun e h => val _ _ _ (.inl h)⟩

private def Colors (D : Graph N) (c : Fin N → Bool) : Prop := ∀ e ∈ D, c e.1 ≠ c e.2

private lemma colors_pair {M L : Graph N} (hM : Matching M) (ho : Ordered M)
    (hL : Matching L) (hp : Ordered L) : ∃ c, Colors (M ∪ L) c := by
  obtain ⟨f,ff,hf,h1⟩ := invol M hM ho
  obtain ⟨g,gg,hg,h2⟩ := invol L hL hp
  obtain ⟨c,hc⟩ := colorPerm f g ff gg hf hg
  refine ⟨fun x => c (x,false), fun e h => ?_⟩
  dsimp only
  rcases mem_union.mp h with h|h
  · rw [← h1 e h]
    exact (hc _).1
  · rw [← h2 e h]
    exact (hc _).2

private def PP (D : Graph N) : Prop :=
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

private def Orient (u : Edge N → Edge N) : Prop := ∀ e, u e = e ∨ u e = e.swap

private def sortE (e : Edge N) := if e.1 < e.2 then e else e.swap
private def dir (c : Fin N → Bool) (b : Bool) (e : Edge N) :=
  if c e.1 = b then e else e.swap

private lemma sOr : Orient (sortE (N := N)) := by
  intro e
  unfold sortE
  split <;> simp

private lemma dOr (c : Fin N → Bool) (b : Bool) : Orient (dir c b) := by
  intro e
  unfold dir
  split <;> simp

private lemma match_map {M : Graph N} {u : Edge N → Edge N}
    (h : Matching M) (hu : Orient u) : Matching (M.image u) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨h1,h2,h3,h4⟩ := h a ha b hb (fun e => ne (congrArg u e))
  rcases hu a with e|e <;> rcases hu b with f|f <;> simp [e,f,h1,h2,h3,h4]

private lemma colors_map {M : Graph N} {u : Edge N → Edge N}
    (hu : Orient u) (c : Fin N → Bool) : Colors (M.image u) c ↔ Colors M c := by
  unfold Colors
  rw [forall_mem_image]
  apply forall_congr'
  intro e
  rcases hu e with h|h
  · rw [h]
  · simp [h,ne_comm]

private lemma colors_union (M L : Graph N) (c : Fin N → Bool) :
    Colors (M ∪ L) c ↔ Colors M c ∧ Colors L c := by
  unfold Colors
  exact forall_mem_union

private def chooseC (P : (Fin N → Bool) → Prop) : Fin N → Bool := by
  classical
  exact if e : ∃ c, P c then Classical.choose e else fun _ => false

private def canon (D : Graph N) := chooseC (Colors D)

private lemma canon_ok {D : Graph N} (h : ∃ c, Colors D c) : Colors D (canon D) := by
  unfold canon chooseC
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private def joinD (M L : Graph N) : Graph N :=
  let c := canon (M ∪ L)
  M.image (dir c false) ∪ L.image (dir c true)

private lemma canon_join (M L : Graph N) : canon (joinD M L) = canon (M ∪ L) := by
  apply congrArg chooseC
  funext c
  apply propext
  simp only [joinD,colors_union,colors_map (dOr _ _)]

private def part (D : Graph N) (c : Fin N → Bool) (b : Bool) :=
  D.filter fun e => c e.1 = b

private def splitD (D : Graph N) (b : Bool) := (part D (canon D) b).image sortE

private lemma part_union (D : Graph N) (c : Fin N → Bool) :
    part D c false ∪ part D c true = D := by
  ext e
  cases h : c e.1 <;> simp [part,h]

private lemma canon_split (D : Graph N) :
    canon (splitD D false ∪ splitD D true) = canon D := by
  apply congrArg chooseC
  funext c
  apply propext
  simp only [splitD, colors_union, colors_map sOr]
  rw [← colors_union, part_union]

private lemma split_match {D : Graph N} (hp : PP D) (hc : ∃ c, Colors D c) (b : Bool) :
    Matching (splitD D b) ∧ Ordered (splitD D b) := by
  have h := canon_ok hc
  constructor
  · apply match_map _ sOr
    intro e he f hf ne
    obtain ⟨he,ce⟩ := mem_filter.mp he
    obtain ⟨hf,cf⟩ := mem_filter.mp hf
    obtain ⟨h1,h2⟩ := hp e he f hf ne
    have h3 := h e he
    have h4 := h f hf
    exact ⟨h1,by grind,by grind,h2⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have hn : e.1 ≠ e.2 := fun heq => h e (mem_filter.mp he).1 (congrArg _ heq)
    unfold sortE
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt ‹_›) hn.symm

private lemma split_recover (D : Graph N) (hc : ∃ c, Colors D c) :
    joinD (splitD D false) (splitD D true) = D := by
  have he (b : Bool) : (splitD D b).image (dir (canon D) b) = part D (canon D) b := by
    unfold splitD
    rw [image_image]
    refine image_congr (g := id) ?_ |>.trans image_id
    intro e h
    obtain ⟨he,ce⟩ := mem_filter.mp h
    have cf := canon_ok hc e he
    change dir (canon D) b (sortE e) = e
    unfold sortE
    split <;> simp [dir,ce,show canon D e.2 ≠ b by grind]
  simp only [joinD,canon_split,he,part_union]

private lemma dir_colors {M : Graph N} {c : Fin N → Bool} (h : Colors M c) (b : Bool)
    (x : Edge N) (hx : x ∈ M.image (dir c b)) : c x.1 = b ∧ c x.2 ≠ b := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  have ne := h e he
  unfold dir
  cases a : c e.1 <;> cases d : c e.2 <;> cases b <;> simp [a,d] at ne ⊢

private lemma split_join {M L : Graph N} (ho : Ordered M) (hp : Ordered L)
    (hc : ∃ c, Colors (M ∪ L) c) :
    splitD (joinD M L) false = M ∧ splitD (joinD M L) true = L := by
  let c := canon (M ∪ L)
  obtain ⟨h1,h2⟩ := (colors_union M L c).mp (canon_ok hc)
  have back (T : Graph N) (hT : Ordered T) (b : Bool) :
      (T.image (dir c b)).image sortE = T := by
    rw [image_image]
    refine image_congr (g := id) ?_ |>.trans image_id
    intro e he
    have h := hT e he
    change sortE (dir c b e) = e
    rcases dOr c b e with hx|hx <;> simp [hx,sortE,h,not_lt.mpr h.le]
  have pf : part (joinD M L) c false = M.image (dir c false) := by
    ext e
    simp only [part,joinD,mem_filter,mem_union]
    have ha := dir_colors h1 false e
    have hb := dir_colors h2 true e
    exact ⟨fun ⟨he,eq⟩ => he.resolve_right fun hh => (by decide : false ≠ true) (eq.symm.trans (hb hh).1), fun he => ⟨Or.inl he,(ha he).1⟩⟩
  have pt : part (joinD M L) c true = L.image (dir c true) := by
    ext e
    simp only [part,joinD,mem_filter,mem_union]
    have ha := dir_colors h1 false e
    have hb := dir_colors h2 true e
    exact ⟨fun ⟨he,eq⟩ => he.resolve_left fun hh => (by decide : true ≠ false) (eq.symm.trans (ha hh).1), fun he => ⟨Or.inr he,(hb he).1⟩⟩
  unfold splitD
  rw [canon_join,pf,pt,back M ho,back L hp]
  simp

private lemma join_good {M L : Graph N} (hM : Matching M) (hL : Matching L)
    (hc : ∃ c, Colors (M ∪ L) c) :
    PP (joinD M L) ∧ ∃ c, Colors (joinD M L) c := by
  let c := canon (M ∪ L)
  obtain ⟨h1,h2⟩ := (colors_union M L c).mp (canon_ok hc)
  constructor
  · intro e he f hf ne
    rcases mem_union.mp he with h|h <;> rcases mem_union.mp hf with k|k
    · have hh := match_map hM (dOr c false) e h f k ne
      exact ⟨hh.1,hh.2.2.2⟩
    · have ha := dir_colors h1 false e h
      have hb := dir_colors h2 true f k
      simp only [Bool.not_eq_false,Bool.not_eq_true] at ha hb
      grind only
    · have ha := dir_colors h2 true e h
      have hb := dir_colors h1 false f k
      simp only [Bool.not_eq_false,Bool.not_eq_true] at ha hb
      grind only
    · have hh := match_map hL (dOr c true) e h f k ne
      exact ⟨hh.1,hh.2.2.2⟩
  · exact ⟨c,(colors_union _ _ c).mpr ⟨(colors_map (dOr c false) c).mpr h1,
      (colors_map (dOr c true) c).mpr h2⟩⟩

private def wt (B : Fin N → Fin N → ℝ) (D : Graph N) : ℝ := ∏ e ∈ D, B e.1 e.2

private lemma weight_join (B : Fin N → Fin N → ℝ) (hB : ∀ i j, B i j = B j i)
    {M L : Graph N} (ho : Ordered M) (hp : Ordered L)
    (hc : ∃ c, Colors (M ∪ L) c) :
    wt B (joinD M L) = wt B M * wt B L := by
  let c := canon (M ∪ L)
  obtain ⟨h1,h2⟩ := (colors_union M L c).mp (canon_ok hc)
  have dis : Disjoint (M.image (dir c false)) (L.image (dir c true)) := by
    apply disjoint_left.mpr
    intro e he hf
    have h := dir_colors h1 false e he
    have k := dir_colors h2 true e hf
    exact (by decide : false ≠ true) (h.1.symm.trans k.1)
  have w (T : Graph N) (hT : Ordered T) (b : Bool) :
      wt B (T.image (dir c b)) = wt B T := by
    have back (e) (he : e ∈ T) : sortE (dir c b e) = e := by
      have h := hT e he
      rcases dOr c b e with hx|hx <;> simp [hx,sortE,h,not_lt.mpr h.le]
    have inj : Set.InjOn (dir c b) ↑T := fun e he f hf eq =>
      (back e he).symm.trans ((congrArg sortE eq).trans (back f hf))
    unfold wt
    rw [prod_image inj]
    refine prod_congr rfl fun e _ => ?_
    rcases dOr c b e with hx|hx
    · rw [hx]
    · rw [hx]
      exact hB _ _
  exact (prod_union (f := fun e : Edge N => B e.1 e.2) dis).trans (congrArg₂ (· * ·) (w M ho false) (w L hp true))

theorem main :
∀ (N : ℕ) (B : Fin N → Fin N → ℝ),
(∀ i j, B i j = B j i ∧ 0 ≤ B i j) → (∀ i, B i i = 0) →
letI := Classical.propDecidable
let arcs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1 ≠ e.2)
let weight := fun D : Finset (Fin N × Fin N) => ∏ e ∈ D, B e.1 e.2
let edges := arcs.filter (fun e => e.1 < e.2)
let matching := fun M : Finset (Fin N × Fin N) =>
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
let Z := ∑ M ∈ edges.powerset.filter matching, weight M
let partialPerm := fun D : Finset (Fin N × Fin N) =>
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2
let family := arcs.powerset.filter partialPerm
let good := family.filter (fun D => ∃ c : Fin N → Bool, ∀ e ∈ D, c e.1 ≠ c e.2)
(∑ D ∈ good, weight D) = Z ^ 2 := by
  intro N B hB _ arcs weight edges matching Z partialPerm family good
  letI := Classical.propDecidable
  let mats := edges.powerset.filter matching
  have charM (M : Graph N) : M ∈ mats ↔ Matching M ∧ Ordered M := by
    unfold mats
    rw [mem_filter,mem_powerset]
    constructor
    · exact fun ⟨s,h⟩ => ⟨h,fun e he => (mem_filter.mp (s he)).2⟩
    · exact fun ⟨h,o⟩ => ⟨fun e he => mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(o e he).ne⟩,o e he⟩,h⟩
  have charD (D : Graph N) : D ∈ good ↔ PP D ∧ ∃ c, Colors D c := by
    unfold good family
    rw [mem_filter,mem_filter,mem_powerset]
    constructor
    · exact fun ⟨⟨_,h⟩,hc⟩ => ⟨h,hc⟩
    · rintro ⟨h,⟨c,hc⟩⟩
      exact ⟨⟨fun e he => mem_filter.mpr ⟨mem_univ _,fun eq => hc e he (congrArg c eq)⟩,h⟩,c,hc⟩
  change (∑ D ∈ good, wt B D) = (∑ M ∈ mats, wt B M)^2
  rw [sq, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun p _ => joinD p.1 p.2) (fun D _ => (splitD D false,splitD D true))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨hm,ho⟩ := (charM _).mp h1
    obtain ⟨hl,hp⟩ := (charM _).mp h2
    exact (charD _).mpr (join_good hm hl (colors_pair hm ho hl hp))
  · intro D hD
    obtain ⟨h,hc⟩ := (charD _).mp hD
    exact mem_product.mpr ⟨(charM _).mpr (split_match h hc false),
      (charM _).mpr (split_match h hc true)⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨hm,ho⟩ := (charM _).mp h1
    obtain ⟨hl,hp⟩ := (charM _).mp h2
    have hr := split_join ho hp (colors_pair hm ho hl hp)
    exact Prod.ext hr.1 hr.2
  · intro D hD
    exact split_recover D ((charD _).mp hD).2
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨hm,ho⟩ := (charM _).mp h1
    obtain ⟨hl,hp⟩ := (charM _).mp h2
    exact (weight_join B (fun i j => (hB i j).1) ho hp (colors_pair hm ho hl hp)).symm

end
end MpDouble

theorem Conjectures.ArxivProblems.MpOddClosure :
∀ (N : ℕ) (B : Fin N → Fin N → ℝ),
(∀ i j, B i j = B j i ∧ 0 ≤ B i j) → (∀ i, B i i = 0) →
letI := Classical.propDecidable
let arcs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1 ≠ e.2)
let weight := fun D : Finset (Fin N × Fin N) => ∏ e ∈ D, B e.1 e.2
let edges := arcs.filter (fun e => e.1 < e.2)
let matching := fun M : Finset (Fin N × Fin N) =>
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
let Z := ∑ M ∈ edges.powerset.filter matching, weight M
let partialPerm := fun D : Finset (Fin N × Fin N) =>
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2
let family := arcs.powerset.filter partialPerm
let good := family.filter (fun D => ∃ c : Fin N → Bool, ∀ e ∈ D, c e.1 ≠ c e.2)
let closure := fun D : Finset (Fin N × Fin N) =>
  let reach := Relation.ReflTransGen (fun i j => (i, j) ∈ D)
  let size := fun s => (Finset.univ.filter (reach s)).card
  let paths := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p =>
    (∀ i, (i, p.1) ∉ D) ∧ (∀ j, (p.2, j) ∉ D) ∧
    reach p.1 p.2 ∧ 3 ≤ size p.1 ∧ Odd (size p.1))
  ∏ p ∈ paths, (1 + B p.2 p.1 / (size p.1 : ℝ))
(∑ D ∈ good, weight D) = Z ^ 2 ∧
  (∑ D ∈ family, weight D) = ∑ D ∈ good, weight D * closure D := by
  intro N B hB hd
  exact ⟨MpDouble.main N B hB hd, OddMP.second N B hB hd⟩
