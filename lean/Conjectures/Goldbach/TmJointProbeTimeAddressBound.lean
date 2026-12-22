import Mathlib
/- Strengthen our TmProbeBackstepStateTradeoff argument by excluding
both halting rows. For a separate address bound, take last crossings
before a first visit, then propagate equality on a translated blank
half-line. The matching construction adapts our TmFullDataProbeOptimum. -/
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

end WalkProbe

namespace WalkProbe
variable {k n : ℕ} {M : Mach k} {z : ℕ → Z k}
def Fresh (z : ℕ → Z k) (t : ℕ) := ∀ a < t, (z a).2.1 < (z t).2.1

lemma blank (h : Run M z n) (b : ∀ i, (z 0).2.2 i = false)
    {t} (ht : t ≤ n) (p : Fresh z t) : read M (z t) = (M (z t).1).1 := by
  have aux (a : ℕ) (l : a ≤ t) : (z a).2.2 (z t).2.1 = false := by
    induction a with
    | zero => exact b _
    | succ a ih =>
      obtain ⟨w,d,_,_,eq⟩ := move (h a (by omega))
      simp only [eq,if_neg (p a l).ne',ih (by omega)]
  simp [read,aux t le_rfl]

lemma noRep (h : Run M z n) (b : ∀ i, (z 0).2.2 i = false)
    (endp : (z n).2.1 = 0) {i j : ℕ}
    (lt : i < j) (le : j ≤ n) (a : 0 ≤ (z i).2.1) (f : Fresh z i)
    (d : (z j).2.1 + i = (z i).2.1 + j) (eq : (z i).1 = (z j).1) : False := by
  have pump (t : ℕ) (l : i ≤ t) (r : t ≤ n) :
      (z t).2.1 + i = (z i).2.1 + t ∧
      (j ≤ t → (z (i+(t-j))).1 = (z t).1) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases e : t ≤ j
      · have h₁ := slope h l r
        have h₂ := slope h e le
        refine ⟨by omega,fun hj => ?_⟩
        rw [show t = j by omega, Nat.sub_self,Nat.add_zero,eq]
      obtain _|u := t
      · omega
      have hu := ih u (by omega) (by omega) (by omega)
      let v := i+(u-j)
      have hv : v < u := by unfold v; omega
      have fr (s : ℕ) (ls : i ≤ s) (rs : s ≤ u) : Fresh z s := by
        intro x hx
        have ss := (ih s (by omega) ls (by omega)).1
        rcases lt_or_ge x i with l'|l'
        · have := f x l'; omega
        have := (ih x (by omega) l' (by omega)).1
        omega
      obtain ⟨w,d₁,q₁,x₁,_⟩ := move (h v (by omega))
      obtain ⟨w',d₂,q₂,x₂,_⟩ := move (h u r)
      have ls : i ≤ v := Nat.le_add_right _ _
      rw [blank h b (by omega) (fr _ ls hv.le),hu.2 (by omega)] at q₁
      rw [blank h b (by omega) (fr _ (by omega) le_rfl)] at q₂
      rw [q₁] at q₂
      obtain ⟨_,hd,hq⟩ := Prod.mk.inj (Option.some.inj q₂) |>.imp_right Prod.mk.inj
      have p := (ih v (by omega) ls (by omega)).1
      have q := (ih (v+1) (by omega) (by omega) (by omega)).1
      rw [hd] at x₁
      refine ⟨by omega,fun _ => ?_⟩
      rw [show i+(u.succ-j) = v+1 by unfold v;omega,hq]
  have := (pump n (by omega) le_rfl).1
  omega

end WalkProbe

namespace WalkProbe

lemma bound {k n r s : ℕ} {M : Mach k} {z : ℕ → Z k} (h : Run M z n)
    (A : Bool → Fin k) (ai : Function.Injective A) (ends : ∀ y, (M (A y)).1 = none)
    (b : ∀ i, (z 0).2.2 i = false) (c : ∀ i, (z n).2.2 i = false)
    (beg : (z 0).2.1 = 0) (ed : (z n).2.1 = 0)
    (hit : ∃ t ≤ n, (z t).2.1 = r) (hr : 1 ≤ r) (hn : n ≤ 2*r+2*s) :
    r+1 ≤ (s+1)*(k-2) := by
  classical
  obtain ⟨a,an,ha⟩ := hit
  have visits (x : Fin (r+1)) : ∃ t ≤ a, (x.val : ℤ) ≤ (z t).2.1 :=
    ⟨a,le_rfl, by omega⟩
  let τ := fun x => Nat.find (visits x)
  have le (x) : τ x ≤ a := (Nat.find_spec (visits x)).1
  have lt (x) : τ x < n := by have := le x; by_contra! e; rw [show a=n by omega,ed] at ha;omega
  have earlier (x) (t) (ht : t < τ x) : (z t).2.1 < (x.val : ℤ) := by
    have := le x
    exact lt_of_not_ge fun e => Nat.find_min (visits x) ht ⟨by omega,e⟩
  have atx (x) : (z (τ x)).2.1 = (x.val : ℤ) := by
    have e : (x.val : ℤ) ≤ (z (τ x)).2.1 := (Nat.find_spec (visits x)).2
    rcases Nat.eq_zero_or_pos (τ x) with f|f
    · rw [f,beg] at e ⊢;omega
    have := earlier x (τ x-1) (by omega)
    have p := slope h (Nat.sub_le (τ x) 1) (lt x).le
    omega
  have fr (x) : Fresh z (τ x) := fun t ht => (earlier x t ht).trans_eq (atx x).symm
  have delay (t) (ht : t ≤ n) : ∃ w : ℕ, (t:ℤ) = (z t).2.1 + 2*w := by
    induction t with
    | zero => exact ⟨0,by simp [beg]⟩
    | succ t ih =>
      obtain ⟨w,p⟩ := ih (by omega)
      obtain ⟨_,d,_,g,_⟩ := move (h t ht)
      split at g
      · exact ⟨w,by omega⟩
      · exact ⟨w+1,by omega⟩
  choose w hw using fun x => delay _ (lt x).le
  have ws (x) : w x ≤ s := by
    have l := slope h (le x) an
    have m := slope h an le_rfl
    have := hw x
    omega
  let U := Finset.univ \ Finset.univ.image A
  have mem (x) : (z (τ x)).1 ∈ U := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro u
    obtain ⟨y,_,e⟩ := Finset.mem_image.mp u
    obtain ⟨_,_,st,_⟩ := move (h _ (lt x))
    rw [blank h b (lt x).le (fr x),← e,ends] at st
    contradiction
  let f : Fin (r+1) → Fin (s+1) × U := fun x => (⟨w x, Nat.lt_succ.mpr (ws x)⟩,⟨_,mem x⟩)
  have inj : Function.Injective f := by
    intro x y eq
    have u : w x = w y := congrArg (fun z => z.1.val) eq
    have v : (z (τ x)).1 = (z (τ y)).1 := congrArg (fun z => z.2.val) eq
    have d := hw x
    have g := hw y
    have l := atx x
    have m := atx y
    rcases lt_trichotomy (τ x) (τ y) with a|a|a
    · exact (noRep h b ed a (lt y).le (by omega) (fr x) (by omega) v).elim
    · rw [a] at l; exact Fin.ext (by omega)
    · exact (noRep h b ed a (lt x).le (by omega) (fr y) (by omega) v.symm).elim
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,U,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injective _ ai,Finset.card_univ,Fintype.card_bool] using Fintype.card_le_of_injective f inj

end WalkProbe

namespace WalkProbe
open Finset
variable {k n : ℕ} {M : Mach k} {z : ℕ → Z k}
lemma pump {i j : ℕ} {l : ℤ} (h : Run M z n) (ed : (z n).2.1 = 0)
    (b : ∀ t, i ≤ t → t ≤ j → l ≤ (z t).2.1 ∧ ∀ x ≥ l, (z t).2.2 x = false)
    (hl : 0 ≤ l) (d : (z i).2.1 < (z j).2.1) (lt : i<j) (jn : j ≤ n)
    (eq : (z i).1 = (z j).1) : False := by
  have aux (t) (s : i ≤ t) (u : t ≤ n) :
      (l ≤ (z t).2.1 ∧ ∀ x ≥ l, (z t).2.2 x = false) ∧
        (j ≤ t → (z (i+(t-j))).1 = (z t).1 ∧
        (z (i+(t-j))).2.1 + (z j).2.1 = (z t).2.1 + (z i).2.1) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases p : t ≤ j
      · refine ⟨b _ s p,fun m => ?_⟩
        rw [show t=j by omega];simp [eq,add_comm]
      obtain _|a := t
      · omega
      let v := i+(a-j)
      have g : i ≤ v := Nat.le_add_right _ _
      have w : v<a := by unfold v;omega
      have hb := ih a (by omega) (by omega) (by omega)
      obtain ⟨e,y⟩ := hb.2 (by omega)
      have hv := ih v (by omega) g (by omega)
      have hu := ih (v+1) (by omega) (by omega) (by omega)
      obtain ⟨c,d',r,x,f⟩ := move (h v (by omega))
      obtain ⟨c',s',r',x',f'⟩ := move (h a u)
      have m : read M (z v) = read M (z a) := by
        unfold read
        rw [hv.1.2 _ hv.1.1,hb.1.2 _ hb.1.1,show (z v).1 = _ from e]
      rw [r,r'] at m
      obtain ⟨rfl,rfl,st⟩ := Prod.mk.inj (Option.some.inj m) |>.imp_right Prod.mk.inj
      have zc := hu.1.2 _ hv.1.1
      simp only [f,↓reduceIte] at zc
      have inc := hv.1.1
      have inc' := hu.1.1
      change (z v).2.1 + _ = _ at y
      rw [show i+(a.succ-j)=v+1 by unfold v;omega]
      exact ⟨⟨by omega,fun t ht => by simp [f',zc,hb.1.2 t ht]⟩,fun _ => ⟨st,by omega⟩⟩
  have w := (aux n (by omega) le_rfl).2 jn
  have := (aux (i+(n-j)) (by omega) (by omega)).1.1
  omega
end WalkProbe

namespace WalkProbe
open Finset
variable {k n : ℕ} {M : Mach k} {z : ℕ → Z k}
lemma cross (h : Run M z n) {p q : ℕ} (l : p ≤ q) (u : q ≤ n)
    (x : ℤ) (a : (z p).2.1 ≤ x) (b : x ≤ (z q).2.1) :
    ∃ t, p ≤ t ∧ t ≤ q ∧ (z t).2.1 = x := by
  induction q,l using Nat.le_induction with
  | base => exact ⟨_,le_rfl,le_rfl,by omega⟩
  | succ q l ih =>
    by_cases w : x ≤ (z q).2.1
    · obtain ⟨t,f,g,v⟩ := ih (by omega) w
      exact ⟨t,f,by omega,v⟩
    have := slope h (show q ≤ q+1 by omega) u
    exact ⟨q+1,by omega,le_rfl,by omega⟩
lemma strip (h : Run M z n) (beg : (z 0).2.1 = 0) (ed : (z n).2.1 = 0)
    (A : Bool → Fin k) (ai : Function.Injective A) (ends : ∀ y, (M (A y)).1 = none)
    {l r : ℕ} (lr : l ≤ r) {a : ℕ} (fa : Fresh z a) (an : a<n) (ar : (z a).2.1=r)
    (clean : ∀ i ≤ a, ∀ x ≥ (l:ℤ), (z i).2.2 x = false) :
    r-l+1 ≤ k-2 := by
  classical
  let S := Icc l r
  have last (p) (hp : p ∈ S) : ∃ t ≤ a, (z t).2.1=p ∧ ∀ v, t<v → v≤a → (p:ℤ)<(z v).2.1 := by
    obtain ⟨m,q⟩ := mem_Icc.mp hp
    let F := (range (a+1)).filter fun t => (z t).2.1=p
    obtain ⟨t,_,v,g⟩ := cross h (Nat.zero_le a) an.le p (by omega) (by omega)
    have ne : F.Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩⟩
    have b := F.max'_mem ne
    obtain ⟨d,e⟩ := mem_filter.mp b
    refine ⟨_,Nat.le_of_lt_succ (mem_range.mp d),e,?_⟩
    intro u f l'
    by_contra! low
    obtain ⟨i,y,w,x⟩ := cross h l' an.le _ low (by omega)
    have a' := le_max' F i (mem_filter.mpr ⟨mem_range.mpr (by omega),x⟩)
    omega
  choose! T tp tq tr using last
  have order (p) (hp : p ∈ S) (q) (hq : q ∈ S) (pq : p<q) : T p < T q := by
    have f := tq p hp
    have g := tq q hq
    rcases lt_trichotomy (T p) (T q) with v|v|v
    · exact v
    · rw [v] at f;omega
    · have := tr q hq _ v (tp p hp);omega
  have inj (p) (hp : p ∈ S) (q) (hq : q ∈ S) (pq : p<q)
      (eq : (z (T p)).1 = (z (T q)).1) : False := by
    have ot := order p hp q hq pq
    have u := tq p hp
    have v := tq q hq
    have g := tp q hq
    have m := (mem_Icc.mp hp).1
    refine pump (l:=l) h ed ?_ (by omega) (by omega) ot (by omega) eq
    intro i t r
    refine ⟨?_,clean i (by omega)⟩
    rcases t.eq_or_lt with d|d
    · rw [← d];omega
    have := tr p hp i d (by omega);omega
  let U := univ \ univ.image A
  have card : S.card ≤ U.card := by
    apply card_le_card_of_injOn (fun p => (z (T p)).1)
    · intro p hp
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rintro he
      obtain ⟨y,_,e⟩ := mem_image.mp he
      obtain ⟨_,_,st,_⟩ := move (h _ ((tp p hp).trans_lt an))
      have up := tq p hp
      have lo := (mem_Icc.mp hp).1
      simp [read,clean _ (tp p hp) _ (by omega : (l:ℤ)≤(z (T p)).2.1),← e,ends] at st
    · intro p hp q hq eq
      rcases lt_trichotomy p q with d|d|d
      · exact (inj p hp q hq d eq).elim
      · exact d
      exact (inj q hq p hp d eq.symm).elim
  rw [show S = Icc l r from rfl,Nat.card_Icc,show U=univ \ univ.image A from rfl,
    card_sdiff_of_subset (subset_univ _),card_image_of_injective _ ai,card_univ,
    card_univ,Fintype.card_bool,Fintype.card_fin] at card
  omega
end WalkProbe

namespace WalkProbe
open Finset
variable {k n : ℕ} {M : Mach k} {z : ℕ → Z k}
lemma addresses {r m : ℕ} (h : Run M z n) (beg : (z 0).2.1 = 0) (ed : (z n).2.1 = 0)
    (b : ∀ i, (z 0).2.2 i = false) (A : Bool → Fin k) (ai : Function.Injective A)
    (ends : ∀ y, (M (A y)).1 = none)
    (addr : Fin m → ℤ) (ch : ∀ t ≤ n, ∀ x, (z t).2.2 x ≠ false → ∃ i, addr i = x)
    (hit : ∃ t ≤ n, (z t).2.1 = r) (hr : 1 ≤ r) :
    r+1 ≤ (m+1)*(k-2) := by
  classical
  obtain ⟨a,an,ha⟩ := hit
  have visits (x : Fin (r+1)) : ∃ t ≤ a, (x.val : ℤ) ≤ (z t).2.1 :=
    ⟨a,le_rfl, by omega⟩
  let τ := fun x => Nat.find (visits x)
  have le (x) : τ x ≤ a := (Nat.find_spec (visits x)).1
  have lt (x) : τ x < n := by have := le x; by_contra! e; rw [show a=n by omega,ed] at ha;omega
  have earlier (x) (t) (ht : t < τ x) : (z t).2.1 < (x.val : ℤ) := by
    have := le x
    exact lt_of_not_ge fun e => Nat.find_min (visits x) ht ⟨by omega,e⟩
  have atx (x) : (z (τ x)).2.1 = (x.val : ℤ) := by
    have e : (x.val : ℤ) ≤ (z (τ x)).2.1 := (Nat.find_spec (visits x)).2
    rcases Nat.eq_zero_or_pos (τ x) with f|f
    · rw [f,beg] at e ⊢;omega
    have := earlier x (τ x-1) (by omega)
    have p := slope h (Nat.sub_le (τ x) 1) (lt x).le
    omega
  have fr (x) : Fresh z (τ x) := fun t ht => (earlier x t ht).trans_eq (atx x).symm

  let U := fun x : Fin (r+1) => univ.filter fun i => addr i < (x.val:ℤ)
  have wide (x y : Fin (r+1)) (f : x.val ≤ y.val) (e : (U x).card = (U y).card) :
      y.val-x.val+1 ≤ k-2 := by
    have sub : U x ⊆ U y := fun i hi => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (by exact_mod_cast f)⟩
    have eq := eq_of_subset_of_card_le sub e.ge
    apply strip h beg ed A ai ends f (fr y) (lt y) (atx y)
    intro t ht p hp
    by_cases g : p < (y.val:ℤ)
    · by_contra bad
      obtain ⟨i,u⟩ := ch t (by have := lt y;omega) p bad
      have h : i ∈ U y := mem_filter.mpr ⟨mem_univ _,u.trans_lt g⟩
      rw [← eq] at h
      have := (mem_filter.mp h).2
      omega
    induction t with
    | zero => exact b _
    | succ t ih =>
      have d := earlier y t ht
      obtain ⟨_,_,_,_,e⟩ := move (h t (by have := lt y;omega))
      simp only [e,if_neg (show p ≠ (z t).2.1 by omega),ih (by omega)]
  have kp : 0 < k-2 := by have := wide 0 0 le_rfl rfl;omega
  let f : Fin (r+1) → Fin (m+1) × Fin (k-2) := fun x =>
    (⟨(U x).card,Nat.lt_succ.mpr (by simpa using card_le_univ (U x))⟩,⟨x.val % (k-2),Nat.mod_lt _ kp⟩)
  have inj : Function.Injective f := by
    intro x y e
    have q : (U x).card = (U y).card := congrArg (fun a => a.1.val) e
    have w : x.val ≡ y.val [MOD k-2] := by
      unfold Nat.ModEq
      exact congrArg (fun a => a.2.val) e
    have key (i j : ℕ) (l : i≤j) (d : j-i+1 ≤ k-2) (a : i ≡ j [MOD k-2]) : i=j := by
      have b : 0 ≡ j-i [MOD k-2] := Nat.ModEq.add_left_cancel' i (by simpa [Nat.add_sub_cancel' l] using a)
      have := b.eq_of_lt_of_lt kp (show j-i < k-2 by omega)
      omega
    exact Fin.ext (by rcases le_total x.val y.val with g|g
                      · exact key _ _ g (wide x y g q) w
                      · exact (key _ _ g (wide y x g q.symm) w.symm).symm)
  simpa using Fintype.card_le_of_injective f inj
end WalkProbe

namespace WalkProbe
open Finset
variable {k n : ℕ} {M : Mach k} {z : ℕ → Z k}
variable {r : ℕ} {T : Bool → ℕ} {w : Bool → ℕ → Z k}
def tape (r : ℕ) (b : Bool) (x : ℤ) := if x = r then b else false
lemma clear (h : ∀ b, Run M (w b) (T b))
    (atEnd : ∀ b, step M (w b (T b)) = none)
    (ed : ∀ b, (w b (T b)).2.1 = 0) (ne : (w false (T false)).1 ≠ (w true (T true)).1)
    (input : ∀ b, ∀ t ≤ T b, (w b t).2.2 = tape r b)
    (len : 2*r ≤ T false) (len' : r ≤ T true) (hr : 1 ≤ r) : 3*r+1 ≤ k := by
  let s (b : Bool) (i : ℕ) := (w b (T b-i)).1
  let L (b : Bool) := if b then r-1 else T false
  have le (b) : L b ≤ T b := by cases b <;> simp [L] <;> omega
  have rd (b) (i) (l : i ≤ L b) : read M (w b (T b-i)) = (M (s b i)).1 := by
    have q := le b
    have m := slope (h b) (Nat.sub_le (T b) i) le_rfl
    rw [ed] at m
    unfold read
    rw [input b _ (Nat.sub_le _ _)]
    cases b
    · simp [tape,s]
    · simp only [L,↓reduceIte] at l
      simp [tape,s,show (w true (T true-i)).2.1 ≠ (r:ℤ) by omega]
  have stop (b) : (M (s b 0)).1 = none := by
    rw [← rd _ _ (Nat.zero_le _),Nat.sub_zero]
    simpa [step] using atEnd b
  have go (b) (i) (l : i+1 ≤ L b) : ∃ x d, (M (s b (i+1))).1 = some (x,d,s b i) := by
    have q := le b
    obtain ⟨x,d,t,_⟩ := move (h b (T b-(i+1)) (by omega))
    rw [rd b _ l,show T b-(i+1)+1=T b-i by omega] at t
    exact ⟨x,d,t⟩
  have uniq (b c) (i j) (l : i≤L b) (m : j≤L c) (eq : s b i = s c j) :
      i=j ∧ s b 0 = s c 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact ⟨rfl,eq⟩
      | succ j =>
        obtain ⟨_,_,u⟩ := go _ _ m
        rw [← eq,stop] at u
        contradiction
    | succ i ih =>
      obtain ⟨_,_,u⟩ := go _ _ l
      rw [eq] at u
      cases j with
      | zero => rw [stop] at u;contradiction
      | succ j =>
        obtain ⟨_,_,v⟩ := go _ _ m
        rw [v] at u
        have f := ih j (by omega) (by omega) (Prod.mk.inj (Prod.mk.inj (Option.some.inj u.symm)).2).2
        exact ⟨by omega,f.2⟩
  let F : Fin (T false+1) ⊕ Fin r → Fin k := Sum.elim (fun i => s false i) (fun i => s true i)
  have inj : Function.Injective F := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (Fin.ext (uniq false false i j (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) eq).1)
    · exact (ne (uniq false true i j (Nat.le_of_lt_succ i.isLt) (by simp [L];omega) eq).2).elim
    · exact (ne (uniq false true j i (Nat.le_of_lt_succ j.isLt) (by simp [L];omega) eq.symm).2).elim
    · exact congrArg Sum.inr (Fin.ext (uniq true true i j (by simp [L];omega) (by simp [L];omega) eq).1)
  have b := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_sum,Fintype.card_fin] at b
  omega
end WalkProbe

open WalkProbe
theorem Conjectures.Goldbach.TmJointProbeTimeAddressBound : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let ok := fun (r s m k : ℕ) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ b : Bool,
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
          let f := fun x : ℤ => if x = (r : ℤ) then b else false
          ∃ (z : ℕ → State) (T : ℕ) (addr : Fin m → ℤ),
            valid z T ∧ z 0 = (q,0,f) ∧ z T = (ans b,0,f) ∧
            (b = false → T ≤ 2*r + 2*s) ∧
            (∀ t, t ≤ T → ∀ x, (z t).2.2 x ≠ f x → ∃ i, addr i = x)
    ∀ r s m k : ℕ, 1 ≤ r →
      (ok r s m k → r+1 ≤ (min s m + 1) * (k-2)) ∧
      (ok r s 0 k ↔ 3*r+1 ≤ k)) := by
  intro _ _ _ _ ok r s m k hr
  have aux (d : ℕ) (g : ok r s d k) :
      r+1 ≤ (min s d + 1) * (k-2) ∧ (d = 0 → 3*r+1 ≤ k) := by
    obtain ⟨M,q,a,ai,h⟩ := g
    choose z T addr v using h
    have ha : ∀ b, Run M (z b) (T b) := fun b => (v b).1.1
    have hs : ∀ b, step M (z b (T b)) = none := fun b => (v b).1.2
    have ini : ∀ b, z b 0 = (q,0,tape r b) := fun b => (v b).2.1
    have fin : ∀ b, z b (T b) = (a b,0,tape r b) := fun b => (v b).2.2.1
    have ed (b) : (z b (T b)).2.1 = 0 := by rw [fin]
    have beg (b) : (z b 0).2.1 = 0 := by rw [ini]
    have ne : (z false (T false)).1 ≠ (z true (T true)).1 := by
      rw [fin,fin]; exact ai.ne (by decide)
    have flip (b) : ∃ t ≤ T b, (z b t).2.1 = r := by
      cases b
      · exact hit (r:=r) ha hs (by rw [ini,ini]) (by rw [ini,ini])
          (by intro i e;simp [ini,tape,e]) ne
      · exact hit (r:=r) (T:=fun x => T (!x)) (z:=fun x => z (!x))
          (fun _ => ha _) (fun _ => hs _) (by simp [ini]) (by simp [ini])
          (by intro i e;simp [ini,tape,e]) ne.symm
    have ends (b) : (M (a b)).1 = none := by
      have p := hs b
      simpa [step,WalkProbe.read,fin,tape,show (0:ℤ) ≠ r by omega] using p
    have init (i) : (z false 0).2.2 i = false := by simp [ini,tape]
    constructor
    · rcases le_total s d with l|l
      · rw [min_eq_left l]
        exact bound (ha false) a ai ends init (fun i => by simp [fin,tape])
          (beg _) (ed _) (flip false) hr ((v false).2.2.2.1 rfl)
      · rw [min_eq_right l]
        apply addresses (ha false) (beg _) (ed _) init a ai ends (addr false) _ (flip false) hr
        intro t u x h
        exact (v false).2.2.2.2 _ u _ (by simpa using h)
    intro e
    have rd (b) (t) (h : t ≤ T b) : (z b t).2.2 = tape r b := by
      funext i
      by_contra bad
      obtain ⟨j,_⟩ := (v b).2.2.2.2 _ h _ bad
      have := j.isLt
      omega
    have ln (b) : 2*r ≤ T b := by
      obtain ⟨t,g,p⟩ := flip b
      have l := slope (ha b) (Nat.zero_le t) g
      have f := slope (ha b) g le_rfl
      rw [beg] at l
      rw [ed] at f
      omega
    exact clear ha hs ed ne rd (ln _) (by have := ln true;omega) hr
  refine ⟨fun x => (aux m x).1,fun x => (aux 0 x).2 rfl,?_⟩
  intro big
  let U := Fin (r+1) ⊕ Bool × Fin r
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=U) (β:=Fin k) (by simp [U];omega)
  let p (i : ℕ) := a (.inl ⟨i % (r+1),Nat.mod_lt _ (by omega)⟩)
  let ret (b : Bool) (i : ℕ) := a (.inr (b,⟨i % r,Nat.mod_lt _ hr⟩))
  let rule : U → Bool → Option (Move k) := fun s v => match s with
    | .inl i => if i.val = r then some (v,false,ret v (r-1)) else some (v,true,p (i.val+1))
    | .inr (b,i) => if i.val = 0 then none else some (v,false,ret b (i.val-1))
  let M : Mach k := Function.extend a (fun i => (rule i false,rule i true)) (fun _ => (none,none))
  have tab (i) : M (a i) = (rule i false,rule i true) := a.injective.extend_apply _ _ _
  refine ⟨M,p 0,fun b => ret b 0,?_,?_⟩
  · intro b c e
    exact (Prod.mk.inj (Sum.inr.inj (a.injective e))).1
  intro b
  let f := tape r b
  let z : ℕ → Z k := fun t =>
    if t ≤ r then (p t,t,f)
    else (ret (f r) (2*r-t),((2*r-t:ℕ):ℤ),f)
  have readAt (i) (x : ℤ) : WalkProbe.read M (a i,x,f) = rule i (f x) := by
    simp only [WalkProbe.read,tab]
    cases f x <;> rfl
  have wr (x : ℤ) : (fun j => if j = x then f x else f j) = f := by
    funext j;split <;> grind
  have fin : z (2*r) = (ret (f r) 0,0,f) := by simp [z,show ¬ 2*r ≤ r by omega]
  refine ⟨z,2*r,Fin.elim0,⟨?_,?_⟩,by change z 0 = (p 0,0,f);simp [z],?_,fun _ => by omega,?_⟩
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
  · change z (2*r) = (ret b 0,0,f)
    simpa [f,tape] using fin
  · intro t u x h
    change (z t).2.2 x ≠ f x at h
    simp only [z] at h
    split at h <;> exact (h rfl).elim
