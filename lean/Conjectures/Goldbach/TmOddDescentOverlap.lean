import Mathlib
namespace TMO
def Can (p q r s : ℕ) : Prop := (∃ (X : Type) (f : X → Option X) (c : ℕ → ℕ → X) (h : ℕ → X),
      let run := fun (x : X) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option X) (some x) (fun _ y => y.bind f) t
      let go := fun x y => ∃ t : ℕ, 0 < t ∧ run x t = some y
      let before := fun x y z => ∃ t : ℕ, run x t = some z ∧
        ∀ i : ℕ, i ≤ t → run x i ≠ some y
      (∀ i j a b, 1 ≤ i → 2 ≤ j → 1 ≤ a → 2 ≤ b →
        c i j = c a b → i = a ∧ j = b) ∧
      Function.Injective h ∧ (∀ n, f (h n) = none) ∧
      (∀ i j, 2 ≤ i → 2 ≤ j →
         go (c i j) (if Nat.Prime i ∧ Nat.Prime j then c (i+j) 2
                      else c (i-1) (j+1))) ∧
      (∀ j, 2 ≤ j → go (c 1 j) (h (j+1))) ∧
      ∃ z, before (c p q) (c (p-1) (q+1)) z ∧
           before (c r s) (c (r-1) (s+1)) z)
namespace Fr
variable {X : Type} {f : X → Option X} {x y z : X}
def R (f : X → Option X) (x : X) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option X) (some x) (fun _ y => y.bind f) t
def G (f : X → Option X) (x y : X) := ∃ t, 0 < t ∧ R f x t = some y
lemma add {i : ℕ} (h : R f x i = some y) (j : ℕ) : R f x (i+j) = R f y j := by
  induction j with
  | zero => exact h
  | succ j ih => exact congrArg (fun a : Option X => a.bind f) ih
lemma tr (a : G f x y) (b : G f y z) : G f x z := by
  obtain ⟨i,hi,h⟩ := a
  obtain ⟨j,hj,k⟩ := b
  exact ⟨i+j,by omega,(add h j).trans k⟩
lemma dead (a : f x = none) (b : G f x y) : False := by
  obtain ⟨i,hi,h⟩ := b
  suffices R f x i = none by rw [this] at h; contradiction
  clear h
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => exact a
    | succ i =>
      change (R f x (i+1)).bind f = none
      rw [ih (by omega)]; rfl
lemma cmp (a : G f x y) (b : G f x z) : y=z ∨ G f y z ∨ G f z y := by
  obtain ⟨i,hi,h⟩ := a
  obtain ⟨j,hj,k⟩ := b
  rcases lt_trichotomy i j with l|l|l
  · exact .inr (.inl ⟨j-i,by omega,by rw [← add h,show i+(j-i)=j by omega,k]⟩)
  · subst j; rw [h] at k; exact .inl (Option.some.inj k)
  · exact .inr (.inr ⟨i-j,by omega,by rw [← add k,show j+(i-j)=i by omega,h]⟩)
lemma noCycle (a : G f x y) (b : f y = none) (d : G f x x) : False := by
  obtain ⟨i,hi,h⟩ := a
  obtain ⟨j,hj,k⟩ := d
  have aux (n : ℕ) : R f x (j*n) = some x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,add ih,k]
  have : i < j*(i+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hj)
  exact dead (y := x) b ⟨j*(i+1)-i,by omega,by rw [← add h,show i+(j*(i+1)-i)=j*(i+1) by omega,aux]⟩
lemma pre {i : ℕ} (h : R f x i = some z) (e : ∀ j ≤ i, R f x j ≠ some y)
    (a : G f x y) : G f z y := by
  obtain ⟨t,_,ht⟩ := a
  have := not_le.mp (fun l => e t l ht)
  exact ⟨t-i,by omega,by rw [← add h, show i+(t-i)=t by omega,ht]⟩
lemma oddStep {i j : ℕ} (ho : Odd (i+j)) (hi : 3 ≤ i) (hj : 3 ≤ j) :
    ¬ (Nat.Prime i ∧ Nat.Prime j) := by
  rintro ⟨a,b⟩
  obtain ⟨u,hu⟩ := a.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := b.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := ho
  omega
lemma triple {n : ℕ} (hn : 6 ≤ n) (ha : Nat.Prime (n-2)) (hb : Nat.Prime n) :
    ¬ Nat.Prime (n+2) := by
  intro hc
  have aux (k : ℕ) (hk : 3 < k) (hp : Nat.Prime k) : ¬ 3 ∣ k := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 he
    omega
  have := aux _ (by omega) ha
  have := aux _ (by omega) hb
  have := aux _ (by omega) hc
  omega

theorem front (p q r s : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (ho : Odd (p+q)) (ho' : Odd (r+s)) (hne : (p,q) ≠ (r,s)) (hle : p+q ≤ r+s)
    (hh : Can p q r s) : r+s=p+q+2 ∧ Nat.Prime (p+q-2) ∧ Nat.Prime (p+q) := by
  obtain ⟨X,f,c,h,_,inj,halt,step,finish,z,⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := hh
  change ∀ a b, 2 ≤ a → 2 ≤ b → G f (c a b) _ at step
  have down (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (o : Odd (a+b)) :
      G f (c a b) (c (a-1) (b+1)) := by
    have w := step a b (by omega) (by omega)
    rw [ite_eq_right (oddStep o ha hb)] at w
    exact w
  have desc (a b u v : ℕ) (ha : u < a) (hb : 3 ≤ b) (hu : 2 ≤ u)
      (eq : a+b=u+v) (o : Odd (a+b)) : G f (c a b) (c u v) := by
    induction a generalizing b with
    | zero => omega
    | succ a ih =>
      have w := down (a+1) b (by omega) hb o
      rw [Nat.add_sub_cancel] at w
      by_cases e : u=a
      · rw [e,show v=b+1 by omega]
        exact w
      · apply tr w
        exact ih _ (by omega) (by omega) (by omega) (by rwa [show a+(b+1)=a+1+b by omega])
  have reach (a b u v : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hu : 2 ≤ u) (lt : u<a)
      (eq : a+b=u+v) (o : Odd (a+b)) {x : X} (hx : G f x (c (a-1) (b+1))) : G f x (c u v) := by
    by_cases e : u=a-1
    · rwa [e,show v=b+1 by omega]
    · apply tr hx
      exact desc _ _ _ _ (by omega) (by omega) hu (by omega) (by rwa [show a-1+(b+1)=a+b by omega])
  have endRow (n : ℕ) (hn : 6 ≤ n) (o : Odd n) (np : ¬Nat.Prime n) :
      G f (c n 2) (h (n+2)) := by
    have w := step n 2 (by omega) le_rfl
    rw [ite_eq_right (fun h => np h.1)] at w
    have w' := step 2 n le_rfl (by omega)
    rw [ite_eq_right (fun h => np h.2)] at w'
    apply tr w
    refine tr (desc _ _ 2 n (by omega) (by omega) le_rfl (by omega) ?_) (tr w' (finish _ (by omega)))
    obtain ⟨k,hk⟩ := o
    exact ⟨k+1,by omega⟩
  have result (n : ℕ) (hn : 6 ≤ n) (o : Odd n) (w : G f z (c 2 (n-2))) :
      ∃ k, G f z (h k) ∧ n ≤ k ∧ (k=n ∨ (Nat.Prime (n-2) ∧
        ((k=n+2 ∧ ¬ Nat.Prime n ∧ G f z (c n 2)) ∨
          (k=n+4 ∧ Nat.Prime n ∧ ¬ Nat.Prime (n+2) ∧ G f z (c (n+2) 2))))) := by
    have a := step 2 (n-2) le_rfl (by omega)
    by_cases e : Nat.Prime (n-2)
    · rw [ite_eq_left ⟨Nat.prime_two,e⟩,show 2+(n-2)=n by omega] at a
      have b := tr w a
      by_cases d : Nat.Prime n
      · have t := triple hn e d
        have l := step n 2 (by omega) le_rfl
        rw [ite_eq_left ⟨d,Nat.prime_two⟩] at l
        have on : Odd (n+2) := by obtain ⟨u,hu⟩ := o; exact ⟨u+1,by omega⟩
        exact ⟨n+2+2,tr (tr b l) (endRow _ (by omega) on t),by omega,.inr ⟨e,.inr ⟨rfl,d,t,tr b l⟩⟩⟩
      · exact ⟨n+2,tr b (endRow _ hn o d),by omega,.inr ⟨e,.inl ⟨rfl,d,b⟩⟩⟩
    · rw [ite_eq_right (fun h => e h.2)] at a
      have u : G f (c 1 (n-2+1)) (h (n-2+1+1)) := finish _ (by omega)
      rw [show n-2+1+1=n by omega] at u
      exact ⟨n,tr (tr w a) u,le_rfl,.inl rfl⟩
  have wp := pre (f := f) hi ei (down p q hp hq ho)
  have wr := pre (f := f) hj ej (down r s hr hs ho')
  obtain ⟨k,hk,_,casesk⟩ := result (p+q) (by omega) ho (reach p q _ _ hp hq le_rfl hp (by omega) ho wp)
  obtain ⟨l,hl,hll,_⟩ := result (r+s) (by omega) ho' (reach r s _ _ hr hs le_rfl hr (by omega) ho' wr)
  have kl : k=l := by
    rcases cmp hk hl with e|e|e
    · exact inj e
    · exact (dead (halt _) e).elim
    · exact (dead (halt _) e).elim
  have notP (d : G f z (c p q)) : False :=
    noCycle hk (halt k) (by obtain ⟨t,ht,he⟩ := d; exact ⟨t+i,by omega,(add he i).trans hi⟩)
  have notR (d : G f z (c r s)) : False :=
    noCycle hk (halt k) (by obtain ⟨t,ht,he⟩ := d; exact ⟨t+j,by omega,(add he j).trans hj⟩)
  have lt : p+q < r+s := by
    by_contra! he
    rcases lt_trichotomy p r with e|e|e
    · exact notP (reach r s p q hr hs (by omega) e (by omega) ho' wr)
    · exact hne (Prod.ext e (show q=s by omega))
    · exact notR (reach p q r s hp hq (by omega) e (by omega) ho wp)
  have block (n : ℕ) (e : r+s=n+2) (d : ¬ Nat.Prime n) (a : G f z (c n 2)) : False := by
    have b := step n 2 (by omega) le_rfl
    rw [ite_eq_right (fun h => d h.1)] at b
    have g := tr a b
    apply notR
    by_cases u : r=n-1
    · rwa [u,show s=3 by omega]
    · exact tr g (desc _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by rwa [show n-1+(2+1)=r+s by omega]))
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := ho'
  rcases casesk with e|⟨u,⟨e,d,v⟩|⟨e,t,d,v⟩⟩
  · omega
  · exact (block _ (by omega) d v).elim
  · by_cases w : r+s=p+q+2
    · exact ⟨w,u,t⟩
    · exact (block _ (by omega) d v).elim
end Fr
private def pathR {X : Type} (f : X → Option X) (x : X) (n : ℕ) :=
  Nat.rec (motive := fun _ => Option X) (some x) (fun _ y => y.bind f) n
private theorem prefixR {X : Type} {f : X → Option X} {x y : X} (e : f x = some y) (n : ℕ) :
    pathR f x (n+1) = pathR f y n := by
  induction n with
  | zero => exact e
  | succ n ih => exact congrArg (fun a => Option.bind a f) ih
private theorem noPair {i j : ℕ} (a : 3 ≤ i) (b : 3 ≤ j) (h : Odd (i+j)) :
    ¬(Nat.Prime i ∧ Nat.Prime j) := by
  rintro ⟨u,v⟩
  obtain ⟨x,hx⟩ := u.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := v.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := h
  omega

theorem rev (p q r s : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (ho : Odd (p+q)) (ho' : Odd (r+s)) (_hne : (p,q) ≠ (r,s)) (_hle : p+q ≤ r+s)
    (hh : r+s=p+q+2 ∧ Nat.Prime (p+q-2) ∧ Nat.Prime (p+q)) : Can p q r s := by
  classical
  obtain ⟨he,h1,h2⟩ := hh
  let X := Sum (ℕ × ℕ) ℕ
  let c : ℕ → ℕ → X := fun i j => Sum.inl (i,j)
  let h : ℕ → X := Sum.inr
  let stepR (i j : ℕ) :=
    if i = 1 then h (j+1)
    else if i = r ∧ j = s then c p q
    else if i = p+q ∧ j = 2 then c (r-1) (s+1)
    else if Nat.Prime i ∧ Nat.Prime j then c (i+j) 2 else c (i-1) (j+1)
  let f : X → Option X := Sum.elim (fun a => some (stepR a.1 a.2)) (fun _ => none)
  have st (i j) : f (c i j) = some (stepR i j) := rfl
  have descend (i j : ℕ) (hi : 2 ≤ i) (hj : 3 ≤ j) (od : Odd (i+j))
      (ne : i+j ≠ r+s ∨ i < r) (pr : Nat.Prime (i+j-2)) :
      ∃ n, pathR f (c i j) n = some (c (i+j) 2) := by
    induction i using Nat.strong_induction_on generalizing j with
    | ind i ih =>
      have hn : ¬ (i = r ∧ j = s) := by omega
      have hn' : ¬ (i = p+q ∧ j = 2) := by omega
      by_cases htwo : i = 2
      · have pj : Nat.Prime j := by rwa [show i+j-2 = j by omega] at pr
        refine ⟨1,?_⟩
        change f (c i j) = _
        rw [st]
        simp only [stepR, if_neg (by omega : i ≠ 1), if_neg hn, if_neg hn',
          if_pos (show Nat.Prime i ∧ Nat.Prime j from ⟨htwo.symm ▸ Nat.prime_two,pj⟩)]
      · have eq : i-1+(j+1) = i+j := by omega
        obtain ⟨n,en⟩ := ih (i-1) (by omega) (j+1) (by omega) (by omega) (eq.symm ▸ od)
          (by omega) (by rw [eq];exact pr)
        have es : f (c i j) = some (c (i-1) (j+1)) := by
          rw [st]
          simp only [stepR, if_neg (by omega : i ≠ 1),if_neg hn,if_neg hn',
            if_neg (noPair (by omega) hj od)]
        refine ⟨n+1,?_⟩
        rw [prefixR es n,← eq]
        exact en
  have rs : f (c r s) = some (c p q) := by rw [st];simp [stepR,show r ≠ 1 by omega]
  have pq : f (c (p+q) 2) = some (c (r-1) (s+1)) := by
    rw [st];simp [stepR,show p+q ≠ 1 by omega,show 2 ≠ s by omega]
  refine ⟨X,f,c,h,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j a b _ _ _ _ e; exact Prod.mk.inj (Sum.inl.inj e)
  · exact fun _ _ e => Sum.inr.inj e
  · intro n; rfl
  · intro i j hi hj
    by_cases e : i = r ∧ j = s
    · obtain ⟨rfl,rfl⟩ := e
      rw [if_neg (noPair hr hs ho')]
      obtain ⟨n,en⟩ := descend p q (by omega) hq ho (by omega) h1
      refine ⟨n+1+1, by omega,?_⟩
      change pathR f (c i j) (n+1+1) = _
      rw [prefixR rs]
      change (pathR f (c p q) n).bind f = _
      rw [en];exact pq
    by_cases k : i = p+q ∧ j = 2
    · obtain ⟨rfl,rfl⟩ := k
      rw [if_pos (show Nat.Prime (p+q) ∧ Nat.Prime 2 from ⟨h2,Nat.prime_two⟩)]
      have es : r-1+(s+1) = r+s := by omega
      obtain ⟨n,en⟩ := descend (r-1) (s+1) (by omega) (by omega) (by rw [es];exact ho')
        (by omega) (by rw [show r-1+(s+1)-2 = p+q by omega];exact h2)
      refine ⟨n+1,by omega,?_⟩
      change pathR f (c (p+q) 2) (n+1) = _
      rw [prefixR pq,← he,← es]
      exact en
    · refine ⟨1,by decide,?_⟩
      change f (c i j) = _
      rw [st]
      simp only [stepR,if_neg (by omega : i ≠ 1),if_neg e,if_neg k]
  · intro j _
    refine ⟨1,by decide,?_⟩
    change f (c 1 j) = _
    rw [st];simp [stepR]
  · refine ⟨c p q,⟨0,rfl,?_⟩,⟨1,rs,?_⟩⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      change some (c p q) ≠ some (c (p-1) (q+1))
      intro heq; obtain ⟨hL,hR⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj heq)); omega
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change some (c r s) ≠ some (c (r-1) (s+1))
        intro heq; obtain ⟨hL,hR⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj heq)); omega
      · change f (c r s) ≠ some (c (r-1) (s+1))
        rw [rs]
        intro heq; obtain ⟨hL,hR⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj heq)); omega
end TMO

theorem Conjectures.Goldbach.TmOddDescentOverlap : (by
  classical
  exact
    ∀ (p q r s : ℕ), 3 ≤ p → 3 ≤ q → 3 ≤ r → 3 ≤ s →
    Odd (p+q) → Odd (r+s) → (p,q) ≠ (r,s) → p+q ≤ r+s →
    ((∃ (X : Type) (f : X → Option X) (c : ℕ → ℕ → X) (h : ℕ → X),
      let run := fun (x : X) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option X) (some x) (fun _ y => y.bind f) t
      let go := fun x y => ∃ t : ℕ, 0 < t ∧ run x t = some y
      let before := fun x y z => ∃ t : ℕ, run x t = some z ∧
        ∀ i : ℕ, i ≤ t → run x i ≠ some y
      (∀ i j a b, 1 ≤ i → 2 ≤ j → 1 ≤ a → 2 ≤ b →
        c i j = c a b → i = a ∧ j = b) ∧
      Function.Injective h ∧ (∀ n, f (h n) = none) ∧
      (∀ i j, 2 ≤ i → 2 ≤ j →
         go (c i j) (if Nat.Prime i ∧ Nat.Prime j then c (i+j) 2
                      else c (i-1) (j+1))) ∧
      (∀ j, 2 ≤ j → go (c 1 j) (h (j+1))) ∧
      ∃ z, before (c p q) (c (p-1) (q+1)) z ∧
           before (c r s) (c (r-1) (s+1)) z) ↔
      r+s=p+q+2 ∧ Nat.Prime (p+q-2) ∧ Nat.Prime (p+q))) := by
  intro p q r s hp hq hr hs ho ho2 ne le
  exact ⟨TMO.Fr.front p q r s hp hq hr hs ho ho2 ne le, TMO.rev p q r s hp hq hr hs ho ho2 ne le⟩
