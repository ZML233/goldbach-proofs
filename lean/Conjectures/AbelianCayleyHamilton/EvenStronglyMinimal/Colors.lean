import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Shrink

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Colors
open Classical

/- A walk alternating between levels one and zero may make isolated
   excursions to minus one and two. We separate pairs of specified
   positions by a distance of one or two. -/

def near (m i j : ℕ) := i+1=j ∨ j+1=i ∨ (i+1=m ∧ j=0) ∨ (j+1=m ∧ i=0)
def spread (m : ℕ) (F : ℕ → Prop) := ∀ i j, F i → F j → ¬near m i j
def same (i j : ℕ) := i % 2 = j % 2
def splitAt (F : ℕ → Prop) (i j : ℕ) := ¬(F i ∧ F j) ∧ (same i j → F i ∨ F j)

variable {m a b c d : ℕ}
lemma near.symm {i j} (h : near m i j) : near m j i := by unfold near at *; tauto
lemma far {i} (hm : 5 ≤ m) : ¬ near m i i := by unfold near; omega

lemma single (hm : 5 ≤ m) (x : ℕ) : spread m (fun q => q=x) := by
  rintro i j rfl rfl
  exact far hm

lemma two_pairs (hm : 5 ≤ m) (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m)
    (x : a≠b) (y : c≠d) :
    ∃ F : ℕ → Prop, spread m F ∧ splitAt F a b ∧ splitAt F c d := by
  by_cases share : a=c ∨ a=d ∨ b=c ∨ b=d
  · obtain ⟨z,u,v⟩ : ∃ z, (a=z ∨ b=z) ∧ (c=z ∨ d=z) := by
      rcases share with e|e|e|e
      · exact ⟨a,.inl rfl,.inl e.symm⟩
      · exact ⟨a,.inl rfl,.inr e.symm⟩
      · exact ⟨b,.inr rfl,.inl e.symm⟩
      · exact ⟨b,.inr rfl,.inr e.symm⟩
    exact ⟨_,single hm z,by unfold splitAt; grind only,by unfold splitAt; grind only⟩
  obtain ⟨u,v,hu,hv,no⟩ : ∃ u v, (u=a ∨ u=b) ∧ (v=c ∨ v=d) ∧ ¬ near m u v := by
    by_contra! all
    have ac := all a c (.inl rfl) (.inl rfl)
    have ad := all a d (.inl rfl) (.inr rfl)
    have bc := all b c (.inr rfl) (.inl rfl)
    have bd := all b d (.inr rfl) (.inr rfl)
    unfold near at ac ad bc bd
    omega
  let F (q : ℕ) := q=u ∨ q=v
  refine ⟨F,?_,by unfold splitAt F; grind only,by unfold splitAt F; grind only⟩
  rintro i j (rfl|rfl) (rfl|rfl)
  · exact far hm
  · exact no
  · exact fun h => no h.symm
  exact far hm

lemma few (hm : 5 ≤ m) (R : ℕ → ℕ → Prop)
    (ok : ∀ i j, R i j → i < m ∧ j < m ∧ i≠j)
    (lim : ∀ i j p q u v, R i j → R p q → R u v →
      (i=p ∧ j=q) ∨ (i=u ∧ j=v) ∨ (p=u ∧ q=v)) :
    ∃ F, spread m F ∧ ∀ i j, R i j → splitAt F i j := by
  by_cases emp : ∃ a b, R a b
  · obtain ⟨a,b,h⟩ := emp
    obtain ⟨ha,hb,ne⟩ := ok _ _ h
    by_cases snd : ∃ c d, R c d ∧ ¬(a=c ∧ b=d)
    · obtain ⟨c,d,g,neq⟩ := snd
      obtain ⟨hc,hd,n⟩ := ok _ _ g
      obtain ⟨F,s,f,t⟩ := two_pairs hm ha hb hc hd ne n
      refine ⟨F,s,?_⟩
      intro i j z
      rcases lim a b c d i j h g z with bad|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (neq bad).elim
      · exact f
      · exact t
    refine ⟨_,single hm a,?_⟩
    intro i j z
    obtain ⟨rfl,rfl⟩ := not_not.mp (fun no => snd ⟨i,j,z,no⟩)
    simp [splitAt,Ne.symm ne]
  exact ⟨fun _ => False,fun _ _ h => h.elim,fun i j h => (emp ⟨i,j,h⟩).elim⟩

noncomputable def height (F : ℕ → Prop) (k : ℕ) : ℤ :=
  if Even k then (if F k then -1 else 1) else (if F k then 2 else 0)

lemma step {F} (h : spread m F) (i : ℕ) :
    height F (i+1) = height F i + 1 ∨ height F i = height F (i+1)+1 := by
  have n : F i → ¬ F (i+1) := fun a b => h i _ a b (.inl rfl)
  unfold height
  simp only [Nat.even_add_one]
  split_ifs <;> first | tauto | norm_num

lemma dist {F i j} (h : splitAt F i j) :
    height F i - height F j = 1 ∨ height F i - height F j = -1 ∨
    height F i - height F j = 2 ∨ height F i - height F j = -2 := by
  unfold splitAt same at h
  unfold height
  simp only [Nat.even_iff]
  obtain ⟨p,q⟩ := h
  split_ifs <;> norm_num <;> grind

lemma lap {F} (h : spread m F) (k : ℕ) (len : m=k+1) (ev : Even m) :
    height F 0 = height F k+1 ∨ height F k = height F 0+1 := by
  have n : F k → ¬F 0 := fun a b => h k 0 a b (.inr (.inr (.inl ⟨len.symm,rfl⟩)))
  have o : ¬Even k := by rwa [len,Nat.even_add_one] at ev
  simp only [height,o,Even.zero,ite_true,ite_false]
  split_ifs <;> first | tauto | norm_num

noncomputable def point (wrap : Prop) (n j : ℕ) := if wrap ∧ j+1=n then 0 else j
noncomputable def slots (wrap : Prop) (n : ℕ) := if wrap then n-1 else n+2

lemma lt {wrap : Prop} {n j} (hn : 2 ≤ n) (hj : j < n) : point wrap n j < slots wrap n := by
  by_cases p : wrap <;> simp [point,slots,p] <;> (try split_ifs) <;> omega

noncomputable def walk (wrap : Prop) (n : ℕ) (F : ℕ → Prop) (j : ℕ) : ℤ :=
  height F (point wrap n j)

lemma walk_step {wrap : Prop} {n j} {F} (s : spread (slots wrap n) F)
    (even : wrap → Odd n) (h : j+1 < n) :
    walk wrap n F (j+1) = walk wrap n F j + 1 ∨ walk wrap n F j = walk wrap n F (j+1)+1 := by
  unfold walk point
  rw [if_neg (show ¬ (wrap ∧ j+1=n) from fun u => (ne_of_lt h) u.2)]
  split
  next z =>
    have hv := even z.1
    rw [Nat.odd_iff] at hv
    rw [slots,if_pos z.1] at s
    exact lap s j (by omega) (by rw [Nat.even_iff]; omega)
  exact step s _

lemma walk_last {n j} (hn : 2 ≤ n) (e : j+1=n) (F) :
    walk True n F 0 = walk True n F j := by
  simp [walk,point,e]

end Colors

end EvenLift
