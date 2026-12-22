import Mathlib
/- Extend our reverse transcript proof for TmFullDataProbeOptimum to
restricted prefixes, as in our TmMaskedProbePrefixCapacity. The unknown
blank costs at most six words across the three terminal tags. Bits past the current head position are counted as
arbitrary padding. Only free positions consume both outward read slots. -/
namespace WalkProbe
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Mach (k : ℕ) := Fin k → Option (Move k) × Option (Move k)
variable {k : ℕ} {M : Mach k}
def read (M : Mach k) (c : Z k) := if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1
def step (M : Mach k) (c : Z k) : Option (Z k) :=
  (read M c).map fun (w,d,q) => (q,c.2.1 + (if d then 1 else -1), fun i => if i = c.2.1 then w else c.2.2 i)
def Run (M : Mach k) (z : ℕ → Z k) (n : ℕ) :=
  ∀ t < n, step M (z t) = some (z (t+1))

lemma move {a b : Z k} (h : step M a = some b) :
    ∃ w d, read M a = some (w,d,b.1) ∧ b.2.1 = a.2.1 + (if d then 1 else -1) ∧
      b.2.2 = fun i => if i = a.2.1 then w else a.2.2 i := by
  obtain ⟨⟨w,d,q⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨w,d,e,rfl,rfl⟩

lemma hit {T : Bool → ℕ} {z : Bool → ℕ → Z k} {r : ℤ}
    (ha : ∀ b, Run M (z b) (T b)) (hs : ∀ b, step M (z b (T b)) = none)
    (q : (z false 0).1 = (z true 0).1) (x : (z false 0).2.1 = (z true 0).2.1)
    (y : ∀ i, i ≠ r → (z false 0).2.2 i = (z true 0).2.2 i)
    (ne : (z false (T false)).1 ≠ (z true (T true)).1) :
    ∃ t ≤ T false, (z false t).2.1 = r := by
  by_contra! hn
  have syn (t : ℕ) (lt : t ≤ T false) (rt : t ≤ T true) :
      (z false t).1 = (z true t).1 ∧ (z false t).2.1 = (z true t).2.1 ∧
      (∀ i, i ≠ r → (z false t).2.2 i = (z true t).2.2 i) ∧
      read M (z false t) = read M (z true t) := by
    induction t with
    | zero =>
      refine ⟨q,x,y,?_⟩
      unfold read
      rw [y _ (hn 0 lt),x,q]
    | succ t ih =>
      obtain ⟨_,e,f,g⟩ := ih (by omega) (by omega)
      obtain ⟨w,d,a,b,c⟩ := move (ha false t lt)
      obtain ⟨w',d',a',b',c'⟩ := move (ha true t rt)
      rw [a,a'] at g
      obtain ⟨rfl,rfl,s⟩ := Prod.mk.inj (Option.some.inj g) |>.imp_right Prod.mk.inj
      have l := b.trans ((congrArg (· + (if d then 1 else -1 : ℤ)) e).trans b'.symm)
      have u (i) (p : i ≠ r) : (z false (t+1)).2.2 i = (z true (t+1)).2.2 i := by
        simp only [c,c',e,f _ p]
      refine ⟨s,l,u,?_⟩
      unfold read
      rw [u _ (hn _ lt),l,s]
  rcases lt_trichotomy (T false) (T true) with h|h|h
  · have p := (syn _ le_rfl h.le).2.2.2
    rw [(move (ha true _ h)).choose_spec.choose_spec.1] at p
    have := hs false
    simp [step,p] at this
  · exact ne ((syn _ le_rfl h.le).1.trans (congrArg (fun i => (z true i).1) h))
  · have p := (syn _ h.le le_rfl).2.2.2.symm
    rw [(move (ha false _ h)).choose_spec.choose_spec.1] at p
    have := hs true
    simp [step,p] at this

lemma slope {z : ℕ → Z k} {n} (h : Run M z n) {a b : ℕ} (l : a ≤ b) (r : b ≤ n) :
    (z a).2.1 - (b-a : ℤ) ≤ (z b).2.1 ∧ (z b).2.1 ≤ (z a).2.1 + (b-a : ℤ) := by
  induction b, l using Nat.le_induction with
  | base => simp
  | succ b l ih =>
    have := ih (by omega)
    obtain ⟨_,d,_,p,_⟩ := move (h b r)
    split at p <;> omega

abbrev Tape := ℤ → Bool
structure Full (r : ℕ) {k : ℕ} (M : Mach k) (q : Fin k) (a : Bool → Fin k)
    (z : Tape → ℕ → Z k) where
  inj : Function.Injective a
  allow : Tape → Prop
  zero : allow (fun _ => false)
  toggle : ∀ f, allow f → allow (fun i => if i = r then !(f r) else f i)
  runs : ∀ f, allow f → Run M (z f) (2*r)
  ends : ∀ f, allow f → step M (z f (2*r)) = none
  ini : ∀ f, allow f → z f 0 = (q,0,f)
  fin : ∀ f, allow f → z f (2*r) = (a (f r),0,f)
namespace Full
variable {r : ℕ} {q : Fin k} {a : Bool → Fin k} {z : Tape → ℕ → Z k}
variable (H : Full r M q a z)
include H

lemma dx (f : Tape) (hf : H.allow f) (t : ℕ) (ht : t ≤ 2*r) :
    (z f t).2.1 = if t ≤ r then (t:ℤ) else 2*r-(t:ℤ) := by
  let g (i : ℤ) := if i = r then !(f r) else f i
  let v (b : Bool) := if b then g else f
  have hv (b) : H.allow (v b) := by cases b;exact hf;exact H.toggle f hf
  have a' := hit (r:=(r:ℤ)) (T:=fun _ => 2*r) (z:=fun b => z (v b))
    (fun b => H.runs _ (hv b)) (fun b => H.ends _ (hv b)) (by simp [H.ini _ (hv _)]) (by simp [H.ini _ (hv _)])
    (by intro i e;rw [H.ini _ (hv _),H.ini _ (hv _)];simp [v,g,e]) (by
      rw [H.fin _ (hv _),H.fin _ (hv _)]
      intro eq
      have := H.inj eq
      cases u : f r <;> simp [v,g,u] at this)
  change ∃ u ≤ 2*r, (z f u).2.1 = r at a'
  obtain ⟨u,l,p⟩ := a'
  have b := slope (H.runs f hf) (Nat.zero_le u) l
  have d := slope (H.runs f hf) l le_rfl
  have s := slope (H.runs f hf) (Nat.zero_le t) ht
  have v := slope (H.runs f hf) ht le_rfl
  rw [H.ini f hf] at b s
  rw [H.fin f hf] at d v
  dsimp only at b d s v
  split
  · have := slope (H.runs f hf) (show t ≤ u by omega) l;omega
  · have := slope (H.runs f hf) (show u ≤ t by omega) ht;omega

lemma front (f : Tape) (hf : H.allow f) (i : ℕ) (hi : i ≤ r) :
    (z f i).2.2 (z f i).2.1 = f i := by
  rw [H.dx _ hf _ (by omega),if_pos hi]
  suffices ∀ t ≤ i, (z f t).2.2 i = f i from this i le_rfl
  intro t h
  induction t with
  | zero => simp [H.ini f hf]
  | succ t ih =>
    obtain ⟨_,_,_,_,e⟩ := move (H.runs f hf t (by omega))
    simp only [e,H.dx f hf t (by omega),if_pos (show t ≤ r by omega),if_neg (show (i:ℤ) ≠ t by omega),ih (by omega)]

lemma outward (i : ℕ) (hi : i < r) (b : Bool)
    (hf : H.allow (fun x => if x=i then b else false)) :
    ∃ w s, (if b then (M (z (fun _ => false) i).1).2 else (M (z (fun _ => false) i).1).1)
      = some (w,true,s) := by
  let f (x : ℤ) := if x = i then b else false
  let g : Tape := fun _ => false
  have hg : H.allow g := H.zero
  change H.allow f at hf
  have eq (j) (l : j ≤ i) : (z f j).1 = (z g j).1 := by
    induction j with
    | zero => simp [H.ini f hf,H.ini g hg]
    | succ j ih =>
      obtain ⟨_,_,u,_⟩ := move (H.runs f hf j (by omega))
      obtain ⟨_,_,v,_⟩ := move (H.runs g hg j (by omega))
      have w : read M (z f j) = read M (z g j) := by
        unfold read;rw [H.front _ hf _ (by omega),H.front _ hg _ (by omega),ih (by omega)]
        simp [f,g,show j ≠ i by omega]
      rw [u,v] at w
      exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj w)).2).2
  obtain ⟨w,d,s,v,_⟩ := move (H.runs f hf i (by omega))
  rw [H.dx _ hf _ (by omega),H.dx _ hf _ (by omega),if_pos (show i+1 ≤ r by omega),if_pos hi.le] at v
  have hd : d = true := by split at v <;> first | assumption | omega
  refine ⟨w,(z f (i+1)).1,?_⟩
  unfold read at s
  rw [H.front _ hf _ hi.le,eq _ le_rfl,hd] at s
  simpa [f,g] using s

end Full
end WalkProbe

namespace WalkProbe.Full
variable {k r : ℕ} {M : Mach k} {q : Fin k} {a : Bool → Fin k} {z : Tape → ℕ → Z k}
def atBack {k : ℕ} (r : ℕ) (z : Tape → ℕ → Z k) (f : Tape) (j : ℕ) := z f (2*r-j)
def bit (x : Z k) := x.2.2 x.2.1
variable (H : Full r M q a z)
include H
lemma next (f : Tape) (hf : H.allow f) (j : ℕ) (l : j < r) :
    read M (atBack r z f (j+1)) = some (f (j+1:ℕ),false,(atBack r z f j).1) := by
  let t := 2*r-(j+1)
  have b : r ≤ t := by unfold t; omega
  have c : t+1 = 2*r-j := by unfold t; omega
  have x (i : ℕ) (p : r ≤ i) (m : i ≤ 2*r) : (z f i).2.1 = 2*r-(i:ℤ) := by
    rw [H.dx _ hf _ m]; split <;> omega
  obtain ⟨w,d,u,v,e⟩ := move (H.runs f hf t (by omega))
  have h : d = false := by
    rw [x _ (by omega) (by omega),x _ b (by omega)] at v
    cases d
    · rfl
    simp at v;omega
  have y (i : ℕ) (p : t+1 ≤ i) (m : i ≤ 2*r) : (z f i).2.2 (j+1:ℕ) = w := by
    induction i,p using Nat.le_induction with
    | base =>
      simp only [e,x _ b (by omega),if_pos (show ((j+1:ℕ):ℤ) = 2*r-(t:ℤ) by unfold t;omega)]
    | succ i p ih =>
      obtain ⟨_,_,_,_,m'⟩ := move (H.runs f hf i m)
      simp only [m',x i (by omega) (by omega),if_neg (show ((j+1:ℕ):ℤ) ≠ 2*r-(i:ℤ) by unfold t at *;omega),ih (by omega)]
  have e' := y _ (by omega) le_rfl
  rw [H.fin f hf] at e'
  change f (j+1:ℕ) = w at e'
  rw [e',←h,atBack,atBack,←c]
  exact u

lemma stop (f : Tape) (hf : H.allow f) : read M (atBack r z f 0) = none := by
  simpa [step,atBack] using H.ends f hf

lemma back (f g : Tape) (hf : H.allow f) (hg : H.allow g) (j l : ℕ) (hj : j ≤ r) (hl : l ≤ r)
    (c : (atBack r z f j).1 = (atBack r z g l).1)
    (d : ∀ i ≤ j, i ≤ l → bit (atBack r z f (j-i)) = bit (atBack r z g (l-i))) :
    j = l ∧ f r = g r ∧ ∀ t ≤ j, f t = g t := by
  induction j generalizing l with
  | zero =>
    have e := d 0 le_rfl (by omega)
    simp only [Nat.sub_zero,bit] at e
    cases l with
    | zero =>
      simp only [atBack,Nat.sub_zero,H.fin f hf,H.fin g hg] at e c
      exact ⟨rfl,H.inj c,by intro t ht;rw [show t = 0 by omega];simpa using e⟩
    | succ l =>
      have u := H.stop f hf
      unfold read at u
      rw [c,e] at u
      exact absurd (H.next g hg l hl) (by unfold read;rw [u];simp)
  | succ j ih =>
    have u := H.next f hf j hj
    have e := d 0 (by omega) (by omega)
    simp only [Nat.sub_zero,bit] at e
    unfold read at u
    rw [c,e] at u
    cases l with
    | zero =>
      have v := H.stop g hg
      unfold read at v
      rw [u] at v;contradiction
    | succ l =>
      have v := H.next g hg l hl
      unfold read at v
      rw [u] at v
      obtain ⟨ew,_,ec⟩ := Prod.mk.inj (Option.some.inj v) |>.imp_right Prod.mk.inj
      obtain ⟨rfl,h1,h2⟩ := ih l (by omega) (by omega) ec (by
        intro i hi ui; simpa using d (i+1) (by omega) (by omega))
      refine ⟨rfl,h1,?_⟩
      intro t ht
      rcases eq_or_lt_of_le ht with rfl|l
      · exact ew
      exact h2 _ (by omega)

end WalkProbe.Full


namespace WalkProbe.Full
variable {k r : ℕ} {M : Mach k} {q : Fin k} {a : Bool → Fin k} {z : Tape → ℕ → Z k}
variable (H : Full r M q a z)
include H

lemma separate (i : ℕ) (hi : i < r) (ok : ∀ b : Bool, H.allow (fun x => if x=i then b else false)) (f : Tape) (hf : H.allow f) (j : ℕ) (l : j ≤ r) :
    (z (fun _ => false) i).1 ≠ (atBack r z f j).1 := by
  intro eq
  obtain ⟨w,s,h⟩ := H.outward i hi (bit (atBack r z f j)) (ok _)
  rw [eq] at h
  change read M (atBack r z f j) = some (w,true,s) at h
  cases j with
  | zero => rw [H.stop _ hf] at h;contradiction
  | succ j => simp [H.next f hf j l] at h

lemma distinct : Function.Injective (fun i : Fin r => (z (fun _ => false) i.val).1) := by
  let f : Tape := fun _ => false
  have hf : H.allow f := H.zero
  have ne (i j : ℕ) (h : i < j) (l : j ≤ r) (eq : (z f i).1 = (z f j).1) : False := by
    have shift (t : ℕ) (u : j+t ≤ r) : (z f (i+t)).1 = (z f (j+t)).1 := by
      induction t with
      | zero => exact eq
      | succ t ih =>
        have g : read M (z f (i+t)) = read M (z f (j+t)) := by
          unfold read
          rw [H.front _ hf _ (by omega),H.front _ hf _ (by omega),ih (by omega)]
        obtain ⟨_,_,p,_⟩ := move (H.runs f hf (i+t) (by omega))
        obtain ⟨_,_,q,_⟩ := move (H.runs f hf (j+t) (by omega))
        rw [p,q] at g
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj g)).2).2
    have e := shift (r-j) (by omega)
    rw [show j+(r-j)=r by omega] at e
    have h : i+(r-j)<r := by omega
    obtain ⟨_,d,a,p,_⟩ := move (H.runs f hf _ (show i+(r-j) < 2*r by omega))
    obtain ⟨_,b,c,q,_⟩ := move (H.runs f hf _ (show r < 2*r by omega))
    have m : read M (z f (i+(r-j))) = read M (z f r) := by
      unfold read
      rw [e,H.front _ hf _ h.le,H.front _ hf _ le_rfl]
    rw [a,c] at m
    have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj m)).2).1
    rw [H.dx _ hf _ (by omega),H.dx _ hf _ (by omega)] at p q
    subst b
    split_ifs at p q <;> omega
  intro i j h
  rcases lt_trichotomy i.val j.val with e|e|e
  · exact (ne _ _ e j.isLt.le h).elim
  · exact Fin.ext e
  · exact (ne _ _ e i.isLt.le h.symm).elim

end WalkProbe.Full

namespace WalkProbe.Full
variable {k r : ℕ} {M : Mach k} {q : Fin k} {a : Bool → Fin k} {z : Tape → ℕ → Z k}
variable (H : Full r M q a z)


abbrev Tag (r : ℕ) := Option (Fin r × Bool)
abbrev Word (r : ℕ) := Fin (r+1) → Bool
def pos : Tag r → ℕ | none => r | some (j,_) => j.val
lemma le_pos (x : Tag r) : pos x ≤ r := by
  cases x
  · exact le_rfl
  exact (Fin.isLt _).le
def input (x : Tag r) (v : Word r) : Tape := fun i =>
  let b := v ⟨i.toNat % (r+1),Nat.mod_lt _ (by omega)⟩
  if i = r then (x.map Prod.snd).getD b else if i ≤ (pos x : ℤ) then b else false
lemma input_low (x : Tag r) (v : Word r) (i : Fin (r+1)) (l : i.val ≤ pos x) :
    input x v i.val = v i := by
  have val : (⟨i.val % (r+1),Nat.mod_lt _ (by omega)⟩ : Fin (r+1)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  cases x with
  | none => simp [input,val,le_pos,pos,show i.val ≤ r by omega]
  | some p =>
    change i.val ≤ p.1.val at l
    simp [input,val,show i.val ≠ r by omega, show i.val ≤ p.1.val from l,pos]

open Finset
lemma lower (I : Finset ℕ) (S : Tag r → Finset (Word r))
    (ini : ∀ i ∈ I, i<r ∧ ∀ b : Bool, H.allow (fun x => if x=i then b else false))
    (inn : ∀ x, ∀ v ∈ S x, H.allow (input x v)) :
    I.card * 2^(r+1) + ∑ x, (S x).card ≤ k * 2^(r+1) := by
  classical
  let pack (x : Tag r) (v : Word r) : Fin k × Word r :=
    ((atBack r z (input x v) (pos x)).1, fun i => if i.val ≤ pos x then
        bit (atBack r z (input x v) (pos x-i.val)) else v i)
  have inj {x y : Tag r} {v w : Word r} (vx : v ∈ S x) (wy : w ∈ S y) (e : pack x v = pack y w) : x = y ∧ v = w := by
    obtain ⟨ec,eb⟩ := Prod.mk.inj e
    have d (i : ℕ) (h : i ≤ pos x) (h' : i ≤ pos y) :
        bit (atBack r z (input x v) (pos x-i)) = bit (atBack r z (input y w) (pos y-i)) := by
      have a' := le_pos x
      simpa only [if_pos h,if_pos h'] using congrFun eb ⟨i,by omega⟩
    obtain ⟨ef,eg,eh⟩ := H.back _ _ (inn _ _ vx) (inn _ _ wy) _ _ (le_pos x) (le_pos y) ec d
    have xy : x = y := by
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some p => change r = p.1.val at ef;omega
      | some p =>
        cases y with
        | none => change p.1.val = r at ef;omega
        | some b =>
          change p.1.val = b.1.val at ef
          exact congrArg some (Prod.ext (Fin.ext ef) (by simpa [input] using eg))
    subst y
    refine ⟨rfl,?_⟩
    funext i
    by_cases h : i.val ≤ pos x
    · simpa only [input_low x _ i h] using eh i.val h
    simpa only [if_neg h] using congrFun eb i
  let code : (↥I × Word r) ⊕ (Σ x, ↥(S x)) → Fin k × Word r :=
    Sum.elim (fun i => ((z (fun _ => false) i.1.val).1,i.2)) (fun u => pack u.1 u.2)
  have hi : Function.Injective code := by
    rintro (⟨i,v⟩|⟨x,u⟩) (⟨j,w⟩|⟨y,d⟩) h
    · have eq := H.distinct (a₁:=⟨i.val,(ini _ i.2).1⟩) (a₂:=⟨j.val,(ini _ j.2).1⟩) (Prod.mk.inj h).1
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (Fin.mk.inj eq)) (Prod.mk.inj h).2)
    · exact (H.separate i (ini _ i.2).1 (ini _ i.2).2 (input y d) (inn y d d.2) _ (le_pos y) (Prod.mk.inj h).1).elim
    · exact (H.separate j (ini _ j.2).1 (ini _ j.2).2 (input x u) (inn x u u.2) _ (le_pos x) (Prod.mk.inj h).1.symm).elim
    obtain ⟨rfl,eq⟩ := inj u.2 d.2 h
    exact congrArg (fun v => Sum.inr (Sigma.mk x v)) (Subtype.ext eq)
  simpa [Word,Fintype.card_sigma] using Fintype.card_le_of_injective code hi
end WalkProbe.Full

namespace WalkProbe.Full
open Finset
variable {r : ℕ}
def F (g : ℕ → Bool) (i : ℕ) := (range i).filter fun j => g j
def D (g : ℕ → Bool) (x : Tag r) :=
  let l := min r (pos x+1)
  F g l ∪ Ico l (r+1)
def embed (g : ℕ → Bool) (x : Tag r) (w : ↥(D g x) → Bool) : Word r :=
  fun i => if h : i.val ∈ D g x then w ⟨i.val,h⟩ else false
def words (g : ℕ → Bool) (x : Tag r) := univ.image (embed g x)
lemma card_words (g : ℕ → Bool) (x : Tag r) : (words g x).card = 2^(D g x).card := by
  have hi : Function.Injective (embed g x) := by
    intro w v e
    funext i
    have l : i.val < r+1 := by
      have h := i.2
      simp only [D,F,mem_union,mem_filter,mem_range,mem_Ico] at h
      omega
    have eq := congrFun e ⟨i.val,l⟩
    simpa [embed,i.2] using eq
  rw [words,card_image_of_injective _ hi]
  simp [Fintype.card_fun]
lemma fc (g : ℕ → Bool) (i : ℕ) :
    (F g i).card = ((List.range i).filter g).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter g),List.toFinset_filter,List.toFinset_range]
  rfl
lemma dc (g : ℕ → Bool) (x : Tag r) :
    (D g x).card = ((List.range (min r (pos x+1))).filter g).length +
      (r+1-min r (pos x+1)) := by
  unfold D
  rw [card_union_of_disjoint,fc,Nat.card_Ico]
  exact disjoint_left.mpr fun i h u => (not_le.mpr (mem_range.mp (mem_filter.mp h).1)) (mem_Ico.mp u).1
lemma total (g : ℕ → Bool) :
    (∑ x : Tag r, (words g x).card) = 2^(((List.range r).filter g).length+1) +
      ((List.range r).map (fun j => 2^(((List.range (j+1)).filter g).length+1) * 2^(r-j))).sum := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    sum_range]
  congr 1
  · rw [card_words,dc]; simp [pos]
  refine sum_congr rfl fun j _ => ?_
  simp only [card_words,dc,pos,min_eq_right (show j.val+1≤r from j.isLt)]
  simp [← pow_add]
  ring
lemma low (g : ℕ → Bool) (x : Tag r) (w : Word r) (h : w ∈ words g x)
    (i : ℕ) (l : i < r) (b : g i = false) : input x w i = false := by
  by_cases u : i ≤ pos x
  · rw [show input x w i = w ⟨i,by omega⟩ from input_low x w ⟨i,by omega⟩ u]
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    have ne : i ∉ D g x := by simp [D,F,b];omega
    simp [embed,ne]
  simp [input,l.ne,not_le.mp u,u]
end WalkProbe.Full

namespace WalkProbe.Full
open Finset
variable {k r : ℕ} {M : Mach k} {q : Fin k} {a : Bool → Fin k} {z : Tape → ℕ → Z k}
lemma known (H : Full r M q a z) (j : ℕ) (hj : j < r)
    (h : ∀ f : Tape, f j = false → H.allow f) : 2*r+j ≤ k := by
  classical
  let g := fun i : ℕ => decide (i≠j)
  have fg (l) : F g l = (range l).erase j := by ext i;simp [F,g,and_comm]
  have ini : ∀ i ∈ F g r, i < r ∧ ∀ b : Bool, H.allow (fun x => if x=i then b else false) := by
    intro i hi
    rw [fg] at hi
    obtain ⟨e,u⟩ := mem_erase.mp hi
    exact ⟨mem_range.mp u,fun b => h _ (by simp [Ne.symm e])⟩
  have v := H.lower (F g r) (words g) ini (fun x w hw => h _
    (low g x w hw j hj (by simp [g])))
  have eq (x : Tag r) :
      (words g x).card = 2^r + if pos x < j then 2^r else 0 := by
    have l : (D g x).card = (F g (min r (pos x+1))).card + (r+1-min r (pos x+1)) := by
      rw [dc,fc]
    rw [card_words,l,fg]
    split
    next m =>
      rw [erase_eq_of_notMem (by simp;omega),card_range,show
        min r (pos x+1) + (r+1-min r (pos x+1)) = r+1 by omega,pow_succ]
      omega
    next m =>
      rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range,
        show min r (pos x+1)-1 + (r+1-min r (pos x+1)) = r by omega,add_zero]
  have u : (∑ x : Tag r, if pos x < j then (2:ℕ)^r else 0) = j*(2^r+2^r) := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    change ((if r<j then 2^r else 0)+(∑ x : Fin r, ∑ _ : Bool, if x.val<j then (2:ℕ)^r else 0)) = _
    rw [if_neg (show ¬r<j by omega),zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ _ : Bool, if i<j then (2:ℕ)^r else 0) r]
    simp_rw [Fintype.sum_bool]
    have e : ((range r).filter fun i => i<j) = range j := by ext i;simp;omega
    rw [sum_add_distrib,← sum_filter,e,sum_const,smul_eq_mul,card_range,mul_add]
  simp_rw [eq] at v
  rw [fg,card_erase_of_mem (mem_range.mpr hj),card_range,sum_add_distrib,u,sum_const,
      smul_eq_mul,card_univ] at v
  simp only [Tag,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ] at v
  have c : (2*(r-1) + (r*2+1) + 2*j)*2^r ≤ k*2*2^r := by
    convert v using 1 <;> ring
  have := Nat.le_of_mul_le_mul_right c (by positivity)
  omega
end WalkProbe.Full

namespace WalkProbe.Full
open Finset
variable {k r : ℕ} {M : Mach k} {q : Fin k} {a : Bool → Fin k} {z : Tape → ℕ → Z k}
lemma anyBlank (H : Full r M q a z) (hr : 2 ≤ r)
    (h : ∀ (f : Tape), (∃ j : ℕ, j<r ∧ f j = false) → H.allow f) : 3*r+1 ≤ k := by
  classical
  let edge : Fin r := ⟨r-1,by omega⟩
  let D : Finset (Tag r) := insert none (univ.image fun b : Bool => some (edge,b))
  let B : Finset (Word r) := univ.image fun b : Bool => fun i : Fin (r+1) =>
    if i.val = r then b else true
  let S := fun x : Tag r => if x ∈ D then univ \ B else univ
  have ini : ∀ i ∈ range r, i<r ∧ ∀ b : Bool, H.allow (fun x => if x=i then b else false) := by
    intro i hi
    refine ⟨mem_range.mp hi,fun b => h _ ?_⟩
    by_cases e : i=0
    · exact ⟨1,hr,by simp [e]⟩
    exact ⟨0,by omega,by simp;omega⟩
  have inn : ∀ x, ∀ v ∈ S x, H.allow (input x v) := by
    intro x v hv
    apply h
    by_cases l : pos x+1<r
    · exact ⟨pos x+1,l,by simp [input];omega⟩
    have d : x ∈ D := by
      cases x with
      | none => simp [D]
      | some u =>
        obtain ⟨i,b⟩ := u
        change ¬i.val+1<r at l
        have eq : i=edge := Fin.ext (by change i.val=r-1;omega)
        exact mem_insert_of_mem (mem_image.mpr ⟨b,mem_univ _,by rw [eq]⟩)
    rw [show S x=univ \ B by simp [S,d]] at hv
    by_contra! rep
    apply (mem_sdiff.mp hv).2
    refine mem_image.mpr ⟨v ⟨r,by omega⟩,mem_univ _,?_⟩
    funext i
    split
    next e => exact congrArg v (Fin.ext e.symm)
    next e =>
      have u := rep i.val (by omega)
      rw [input_low x v i (by omega)] at u
      simp at u
      exact u.symm
  have bound := H.lower _ _ ini inn
  have dc : D.card ≤ 3 := by
    unfold D
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact card_image_le.trans (by simp)
  have bc : B.card ≤ 2 := card_image_le.trans (by simp)
  have miss : ∑ x : Tag r, (univ : Finset (Word r)).card ≤
      (∑ x, (S x).card) + ∑ x : Tag r, if x ∈ D then 2 else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ D
    · simp only [S,if_pos hx]
      have := le_card_sdiff B (univ : Finset (Word r))
      omega
    simp [S,hx]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at miss
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Word,Tag,Fintype.card_fun] at miss
  rw [card_range] at bound
  have ac : 6 < 2^(r+1) := lt_of_lt_of_le (by decide : 6 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! s
  have t := Nat.mul_le_mul_right (2^(r+1)) (show k ≤ 3*r by omega)
  nlinarith
end WalkProbe.Full

open WalkProbe WalkProbe.Full
theorem Conjectures.Goldbach.TmLocatedVersusUnlocatedBlank : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let solves := fun (r k : ℕ) (allow : (ℤ → Bool) → Prop) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ f : ℤ → Bool, allow f →
          let State := Fin k × ℤ × (ℤ → Bool)
          let stepAt := fun c : State =>
            let x := c.2.1
            let f := c.2.2
            let row := M c.1
            ((if f x then row.2 else row.1)).map fun (w, right, q) =>
              (q, x + (if right then (1 : ℤ) else -1),
                fun i : ℤ => if i = x then w else f i)
          let valid := fun (z : ℕ → State) (T : ℕ) =>
            (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
            stepAt (z T) = none
          ∃ z : ℕ → State, valid z (2*r) ∧ z 0 = (q,0,f) ∧ z (2*r) = (ans (f (r : ℤ)),0,f)
    ∀ r k : ℕ, 2 ≤ r →
      (∀ j : ℕ, j < r →
        solves r k (fun f => f (j : ℤ) = false) → 2*r+j ≤ k) ∧
      (solves r k (fun f => ∃ j : ℕ, j < r ∧ f (j : ℤ) = false) ↔ 3*r+1 ≤ k)) := by
  intro _ _ _ _ _ r k hr
  constructor
  · intro j hj
    rintro ⟨M,q,a,inj,h⟩
    letI : Nonempty (Fin k) := ⟨q⟩
    choose! z hz using h
    let P := fun f : Tape => f j = false
    have tgl (f) (hf : P f) : P (fun i => if i=r then !(f r) else f i) := by
      simpa [P,hj.ne] using hf
    let H : Full r M q a z :=
      ⟨inj,P,rfl,tgl,fun f v => (hz f v).1.1,fun f v => (hz f v).1.2,
        fun f v => (hz f v).2.1,fun f v => (hz f v).2.2⟩
    exact H.known j hj (fun _ u => u)
  constructor
  · rintro ⟨M,q,a,inj,h⟩
    letI : Nonempty (Fin k) := ⟨q⟩
    choose! z hz using h
    let P := fun f : Tape => ∃ i : ℕ, i<r ∧ f i = false
    have tgl (f) (hf : P f) : P (fun i => if i=r then !(f r) else f i) := by
      obtain ⟨i,l,h⟩ := hf
      exact ⟨i,l,by simp [l.ne,h]⟩
    let H : Full r M q a z :=
      ⟨inj,P,⟨0,by omega,rfl⟩,tgl,fun f v => (hz f v).1.1,fun f v => (hz f v).1.2,
        fun f v => (hz f v).2.1,fun f v => (hz f v).2.2⟩
    exact H.anyBlank hr (fun _ u => u)
  intro big
  have l : 1 ≤ r := by omega
  let U := Fin (r+1) ⊕ Bool × Fin r
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=U) (β:=Fin k) (by simp [U];omega)
  let p (i : ℕ) := a (.inl ⟨i % (r+1),Nat.mod_lt _ (by omega)⟩)
  let ret (b : Bool) (i : ℕ) := a (.inr (b,⟨i % r,Nat.mod_lt _ l⟩))
  let rule : U → Bool → Option (Move k) := fun s v => match s with
    | .inl i => if i.val = r then some (v,false,ret v (r-1)) else some (v,true,p (i.val+1))
    | .inr (b,i) => if i.val = 0 then none else some (v,false,ret b (i.val-1))
  let M : Mach k := Function.extend a (fun i => (rule i false,rule i true)) (fun _ => (none,none))
  have tab (i) : M (a i) = (rule i false,rule i true) := a.injective.extend_apply _ _ _
  refine ⟨M,p 0,fun b => ret b 0,?_,?_⟩
  · intro b c e
    exact (Prod.mk.inj (Sum.inr.inj (a.injective e))).1
  intro f _
  let z : ℕ → Z k := fun t =>
    if t ≤ r then (p t,t,f)
    else (ret (f r) (2*r-t),((2*r-t:ℕ):ℤ),f)
  have readAt (i) (x : ℤ) : WalkProbe.read M (a i,x,f) = rule i (f x) := by
    simp only [WalkProbe.read,tab]
    cases f x <;> rfl
  have wr (x : ℤ) : (fun j => if j = x then f x else f j) = f := by
    funext j;split <;> grind
  have fin : z (2*r) = (ret (f r) 0,0,f) := by simp [z,show ¬ 2*r ≤ r by omega]
  refine ⟨z,⟨?_,?_⟩,by simp [z],fin⟩
  · intro t h
    change step M (z t) = some (z (t+1))
    rcases lt_trichotomy t r with l|l|l
    · simp only [z,if_pos l.le,if_pos (show t+1 ≤ r from l),step,p,readAt,rule,
        Nat.mod_eq_of_lt (show t < r+1 by omega),if_neg l.ne,Option.map_some,ite_true,wr,Nat.cast_add,Nat.cast_one]
    · subst t
      rw [show z r = (p r,(r:ℤ),f) by simp [z],
          show z (r+1) = (ret (f r) (r-1),((r-1:ℕ):ℤ),f) by simp [z,show 2*r-(r+1)=r-1 by omega]]
      simp only [step,p,readAt,rule,Nat.mod_eq_of_lt (show r < r+1 by omega),
        ↓reduceIte,Option.map_some,wr,Bool.false_eq_true,show ((r-1:ℕ):ℤ) = r+ (-1) by omega]
    · let j := 2*r-t
      have pos : 0 < j := by unfold j;omega
      have jl : j < r := by unfold j;omega
      rw [show z t = (ret (f r) j,(j:ℤ),f) by simp [z,j,not_le.mpr l],
          show z (t+1) = (ret (f r) (j-1),((j-1:ℕ):ℤ),f) by
            simp [z,show ¬ t+1 ≤ r by omega,show 2*r-(t+1) = j-1 by unfold j;omega]]
      simp only [step,ret,readAt,rule,Nat.mod_eq_of_lt jl,if_neg pos.ne',
        Bool.false_eq_true,↓reduceIte,Option.map_some,wr,show ((j-1:ℕ):ℤ) = j+ (-1) by omega]
  · change step M (z (2*r)) = none
    simp [step,fin,ret,readAt,rule]
