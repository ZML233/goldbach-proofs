import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Geometry

open Finset
namespace TriadBound.Arrangement
variable (s : Arrangement)

-- Each of the first 28 columns forbids its two adjacent parent pairs everywhere else.
lemma forbid_a {x t : ℕ} (hx : x < 171) (ht : t < 28) (ne : x ≠ t)
    (h : (s.v x).has t) (ha : (s.v x).has (s.a t)) : False := by
  have hr := s.res t ht
  have h1 : ¬ (s.v x).has (s.c t) :=
    Word.noOther (s.fits hx) h hr.2.2.1 hr.2.2.2.1
  have h2 : ¬ (s.v x).has (s.e t) := by
    intro he
    have he' := Word.only_left (s.fits hx) (show step t (s.a t) from hr.1) h ha he
    unfold step at he'
    omega
  have neq : x ≠ 56+t := by
    intro e
    apply h1
    rw [e,s.third t ht]
    exact Or.inr (Or.inr rfl)
  have sep := s.sep t x (56+t) (by omega) hx (by omega) ne.symm (by omega) neq
  rw [s.first t ht,s.third t ht] at sep
  apply sep (s.a t,1)
  · rintro ⟨g,k⟩ hv
    simp only [Word.sees] at hv
    rcases hv with u|⟨rfl,hk⟩|⟨rfl,hk⟩
    · exact Or.inr (Or.inl (Or.inr (Or.inl u)))
    · rcases hk with rfl|rfl <;> exact Or.inl (Word.parent h)
    · rcases hk with rfl|rfl
      · exact Or.inl (Word.parent ha)
      · exact Or.inr (Or.inr rfl)
  · rintro ⟨g,k⟩ hv hw
    have seen := Word.proj hv
    change (s.v x).has g at seen
    have cg : g ≠ s.c t := fun e => h1 (e ▸ seen)
    have eg : g ≠ s.e t := fun e => h2 (e ▸ seen)
    simp only [Word.sees] at hw ⊢
    grind

lemma forbid_b {x t : ℕ} (hx : x < 171) (ht : t < 28) (ne : x ≠ t)
    (h : (s.v x).has t) (hb : (s.v x).has (s.b t)) : False := by
  have hr := s.res t ht
  have h1 : ¬ (s.v x).has (s.c t) :=
    Word.noOther (s.fits hx) h hr.2.2.1 hr.2.2.2.1
  have h2 : ¬ (s.v x).has (s.d t) := by
    intro hd
    have hd' := Word.only_left (s.fits hx) (show step (s.b t) t by unfold step; omega) hb h hd
    unfold step at hd'
    omega
  have neq : x ≠ 28+t := by
    intro e
    apply h1
    rw [e,s.second t ht]
    exact Or.inl rfl
  have sep := s.sep t x (28+t) (by omega) hx (by omega) ne.symm (by omega) neq
  rw [s.first t ht,s.second t ht] at sep
  apply sep (s.b t,2)
  · rintro ⟨g,k⟩ hv
    simp only [Word.sees] at hv
    rcases hv with ⟨rfl,hk⟩|⟨rfl,hk⟩|u
    · rcases hk with rfl|rfl
      · exact Or.inl (Word.parent hb)
      · exact Or.inr (Or.inr rfl)
    · rcases hk with rfl|rfl <;> exact Or.inl (Word.parent h)
    · exact Or.inr (Or.inl (Or.inr (Or.inl u)))
  · rintro ⟨g,k⟩ hv hw
    have seen := Word.proj hv
    change (s.v x).has g at seen
    have cg : g ≠ s.c t := fun e => h1 (e ▸ seen)
    have dg : g ≠ s.d t := fun e => h2 (e ▸ seen)
    simp only [Word.sees] at hw ⊢
    grind

def edge (p q : ℕ) := p < 28 ∧ q < 28 ∧ step p q ∧ s.a p ≠ q ∧ s.b q ≠ p

lemma edges {x : ℕ} (hx : 28 ≤ x) (ht : x < 171) :
    s.edge (s.v x).l (s.v x).m ∧ s.edge (s.v x).m (s.v x).r := by
  obtain ⟨hl,hm,hr,sl,sr⟩ := s.fits ht
  have l : (s.v x).has (s.v x).l := Or.inl rfl
  have m : (s.v x).has (s.v x).m := Or.inr (Or.inl rfl)
  have r : (s.v x).has (s.v x).r := Or.inr (Or.inr rfl)
  exact ⟨⟨hl,hm,sl,fun h => s.forbid_a ht hl (by omega) l (h.symm ▸ m),
    fun h => s.forbid_b ht hm (by omega) m (h.symm ▸ l)⟩,
    ⟨hm,hr,sr,fun h => s.forbid_a ht hm (by omega) m (h.symm ▸ r),
    fun h => s.forbid_b ht hr (by omega) r (h.symm ▸ m)⟩⟩

lemma no_backtrack (t : ℕ) (ht : t < 28) : s.b (s.a t) ≠ t := by
  intro bad
  have ha := s.pa.lt ht
  have eq := (s.res t ht).1
  apply s.forbid_a (x := s.a t) (by omega) ht (by omega)
  · rw [s.first (s.a t) ha, bad]
    exact Or.inl rfl
  · rw [s.first (s.a t) ha]
    exact Or.inr (Or.inl rfl)

instance (p q : ℕ) : Decidable (s.edge p q) := by unfold edge step; infer_instance

def nexts (p : ℕ) := (range 28).filter (s.edge p)
def prevs (q : ℕ) := (range 28).filter fun p => s.edge p q

lemma nexts_card (p : ℕ) (hp : p < 28) : (s.nexts p).card ≤ 2 := by
  obtain ⟨b,hb,be⟩ := s.pb.exists_val hp
  have ne : s.a p ≠ b := fun eq => s.no_backtrack p hp (eq.symm ▸ be)
  let T := (range 28).filter fun q => q % 7 = (p+1) % 7
  have count : T.card = 4 := by
    have h : ∀ i ∈ range 7, ((range 28).filter fun q => q % 7 = i).card = 4 := by decide +kernel
    exact h _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have sub : ({s.a p,b} : Finset ℕ) ⊆ T := by
    have hbr := (s.res b hb).2.1
    rw [be] at hbr
    simp only [T,insert_subset_iff,singleton_subset_iff,mem_filter,mem_range]
    exact ⟨⟨s.pa.lt hp,(s.res p hp).1⟩,hb,by omega⟩
  have lim : s.nexts p ⊆ T \ {s.a p,b} := by
    intro q hq
    obtain ⟨_,_,hq',hstep,h1,h2⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hq',hstep⟩, ?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨h1.symm,fun qeq => h2 (qeq.symm ▸ be)⟩
  refine (card_le_card lim).trans ?_
  rw [card_sdiff_of_subset sub,count]
  simp [ne]

lemma prevs_card (q : ℕ) (hq : q < 28) : (s.prevs q).card ≤ 2 := by
  obtain ⟨a,ha,ae⟩ := s.pa.exists_val hq
  have ne : s.b q ≠ a := by simpa only [ae] using s.no_backtrack a ha
  let T := (range 28).filter fun p => p % 7 = (q+6) % 7
  have count : T.card = 4 := by
    have h : ∀ i ∈ range 7, ((range 28).filter fun p => p % 7 = i).card = 4 := by decide +kernel
    exact h _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have sub : ({s.b q,a} : Finset ℕ) ⊆ T := by
    have har := (s.res a ha).1
    rw [ae] at har
    simp only [T,insert_subset_iff,singleton_subset_iff,mem_filter,mem_range]
    exact ⟨⟨s.pb.lt hq,(s.res q hq).2.1⟩,ha,by omega⟩
  have lim : s.prevs q ⊆ T \ {s.b q,a} := by
    intro p hp
    obtain ⟨_,hp',_,hstep,h1,h2⟩ := mem_filter.mp hp
    unfold step at hstep
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hp',by omega⟩, ?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨h2.symm,fun peq => h1 (peq.symm ▸ ae)⟩
  refine (card_le_card lim).trans ?_
  rw [card_sdiff_of_subset sub,count]
  simp [ne]

end TriadBound.Arrangement
