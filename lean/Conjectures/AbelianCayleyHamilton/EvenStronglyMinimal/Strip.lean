import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Spare

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

/- Alternate on the two interfaces of a triple. An optional extra
   interface is used once, at an arbitrary position of the run.
   Deleting its position recovers the order on the triple. -/

def stamp (h : ℕ) (j : ℕ) : ℕ := if j < h then j else j+1
def rankAt (h : ℕ) (j : ℕ) : ℕ := if j < h then j else j-1

lemma stamp_ne (h j) : stamp h j ≠ h := by unfold stamp; split <;> omega
lemma stamp_mono (h) : StrictMono (stamp h) := by
  intro i j lt
  unfold stamp
  split_ifs <;> omega

lemma rank_stamp (h j) : rankAt h (stamp h j) = j := by
  unfold rankAt stamp
  split_ifs <;> omega

structure Strip (w : ℕ) where
  s : Fin w
  len : ℕ
  cut : ℕ
  two : 2 ≤ len
  even : Even len
  inRange : cut ≤ len
  more : Bool
  fits : len + more.toNat < w
  endCut : more = false → cut = len
  parity : ℕ

namespace Strip
variable {w : ℕ} [NeZero w] (T : Strip w)
def n := T.len + T.more.toNat
def level (k : ℕ) : Fin w := T.s + k
def atRank (j : ℕ) := T.level (stamp T.cut j)
def tip := T.level T.cut
def armAt (b : Bool) (j : ℕ) : Prop := (j % 2 = T.parity % 2 ↔ b = false)
def side (b : Bool) (x : Fin w) : Prop :=
  ∃ j, j < T.len ∧ T.armAt b j ∧ T.atRank j = x
def tail (x : Fin w) : Prop := T.more = true ∧ T.tip = x
def mid (x : Fin w) : Prop := T.side false x ∨ T.side true x
def busy (x : Fin w) : Prop := T.mid x ∨ T.tail x

omit [NeZero w] in
lemma bound : T.n < w := T.fits
omit [NeZero w] in
lemma length : T.len ≤ T.n := Nat.le_add_right _ _
omit [NeZero w] in
lemma long : 2 ≤ T.n := T.two.trans T.length

lemma index {k} (h : k < T.n) : (T.level k - T.s).val = k := by
  rw [level,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (h.trans T.bound)]

lemma level_step (k) : T.level (k+1) = T.level k + 1 := by
  simp [level,add_assoc]

omit [NeZero w] in
lemma rank_lt {j} (hj : j < T.len) : stamp T.cut j < T.n := by
  have c := T.endCut
  unfold n stamp
  cases h : T.more <;> simp [h] at * <;> split <;> omega

omit [NeZero w] in
lemma tip_lt (h : T.more=true) : T.cut < T.n := by
  have := T.inRange
  simp [n,h,this]

lemma tip_out {x} (h : T.tail x) : ¬T.mid x := by
  obtain ⟨hm,rfl⟩ := h
  have eq (b) (hb : T.side b T.tip) : False := by
    obtain ⟨j,hj,_,e⟩ := hb
    have he := congrArg (fun x => (x-T.s).val) e
    simp only [atRank,tip,T.index (T.rank_lt hj),T.index (T.tip_lt hm)] at he
    exact stamp_ne _ _ he
  exact fun h => h.elim (eq false) (eq true)

lemma diff {i j} (hi : i < T.len) (hj : j < T.len) (e : T.atRank i = T.atRank j) : i=j := by
  have he := congrArg (fun x => (x-T.s).val) e
  simp only [atRank,T.index (T.rank_lt hi),T.index (T.rank_lt hj)] at he
  exact (stamp_mono _).injective he

lemma arms_disjoint {j} (h : T.side false j) (k : T.side true j) : False := by
  obtain ⟨u,hu,pu,rfl⟩ := h
  obtain ⟨v,hv,pv,e⟩ := k
  obtain rfl := T.diff hv hu e
  simp [armAt] at pu pv
  omega

lemma live (b) : ∃ x, T.side b x := by
  have hl := T.two
  have : ∃ j, j < T.len ∧ T.armAt b j := by
    by_cases h : T.armAt b 0
    · exact ⟨0,by omega,h⟩
    refine ⟨1,by omega,?_⟩
    cases b <;> simp [armAt] at h ⊢ <;> omega
  obtain ⟨j,hj,pj⟩ := this
  exact ⟨_,j,hj,pj,rfl⟩

lemma level_busy {k} (hk : k < T.n) : T.busy (T.level k) := by
  have c := T.inRange
  have h := T.endCut
  by_cases eq : k=T.cut
  · subst k
    right
    exact ⟨by by_contra he; simp [n,show T.more = false by simpa using he,h (by simpa using he)] at hk,rfl⟩
  left
  let j := rankAt T.cut k
  have hj : j < T.len := by
    unfold n at hk
    unfold j rankAt
    cases hb : T.more <;> simp [hb] at hk h <;> split <;> omega
  have e : T.atRank j = T.level k := by
    unfold atRank j
    congr 1
    unfold stamp rankAt
    split_ifs <;> omega
  by_cases u : j % 2 = T.parity % 2
  · exact Or.inl ⟨j,hj,by simp [armAt,u],e⟩
  exact Or.inr ⟨j,hj,by simp [armAt,u],e⟩

lemma busy_level {x} (h : T.busy x) : ∃ k : Fin T.n, T.level k.val = x := by
  rcases h with (⟨j,hj,_,e⟩|⟨j,hj,_,e⟩)|⟨m,e⟩
  · exact ⟨⟨_,T.rank_lt hj⟩,e⟩
  · exact ⟨⟨_,T.rank_lt hj⟩,e⟩
  · exact ⟨⟨_,T.tip_lt m⟩,e⟩

lemma sparse (b x) (h : T.side b x) : ¬ T.side b (x+1) := by
  obtain ⟨i,hi,pi,rfl⟩ := h
  rintro ⟨j,hj,pj,e⟩
  have he := congrArg (fun x => (x-T.s).val) e
  have hs := act_shift T.bound (s:=T.s) (j:=T.atRank i)
     (by unfold active atRank; rw [T.index (T.rank_lt hi)]; exact T.rank_lt hi)
  change (T.atRank j - T.s).val = (T.atRank i + 1 - T.s).val at he
  rw [hs,atRank,atRank,T.index (T.rank_lt hi),T.index (T.rank_lt hj)] at he
  have pp := pi.trans pj.symm
  unfold stamp at he
  split_ifs at he <;> omega

omit [NeZero w] in
lemma next_arm {b j} (h : T.armAt b j) : T.armAt (!b) (j+1) := by
  cases b <;> simp [armAt] at h ⊢ <;> omega

omit [NeZero w] in
lemma prev_arm {b j} (h : T.armAt b (j+1)) : T.armAt (!b) j := by
  cases b <;> simp [armAt] at h ⊢ <;> omega

omit [NeZero w] in
lemma ends {b i j} (hi : i < T.len) (hj : j < T.len)
    (pi : T.armAt b i) (pj : T.armAt b j)
    (ni : ¬(0 < i ∧ i+1<T.len)) (nj : ¬(0 < j ∧ j+1<T.len)) : i = j := by
  have h := T.even
  rw [Nat.even_iff] at h
  have e := pi.trans pj.symm
  omega

lemma neighbors {j} (hj : j+1 < T.len) :
    T.atRank (j+1) = T.atRank j + 1 ∨
      T.tail (T.atRank j + 1) ∧ T.atRank (j+1) = T.atRank j + 1 + 1 := by
  have e := T.endCut
  by_cases d : j+1=T.cut
  · right
    have m : T.more = true := by by_contra hn; rw [e (by simpa using hn)] at d; omega
    simp [tail,m,atRank,tip,stamp,←d,T.level_step]
  left
  have h : stamp T.cut (j+1) = stamp T.cut j+1 := by unfold stamp; split_ifs <;> omega
  rw [atRank,atRank,h,T.level_step]
end Strip

end EvenLift
