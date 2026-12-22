import Mathlib

/- Prove the rolling residue invariant with exact sweep durations. -/

section
namespace Roll
abbrev Tape := ℤ → Bool
abbrev Z := Fin 18 × ℤ × Tape
abbrev Table := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def a (b r : Bool) (s : Fin 18) := some (b,r,s)
def tick (T : Table) (z : Z) :=
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def inner (s : Fin 18) (b : Bool) :=
      s = 0 ∨ s = 1 ∨ (s = 2 ∧ b = true) ∨ s = 5 ∨ s = 6 ∨
      s = 7 ∨ s = 8 ∨ s = 11 ∨ s = 12
def used (x : Bool) (s : Fin 18) (v : Bool) :=
      inner s v ∨ s = 13 ∨ s = 14 ∨ (s = 3 ∧ v = true) ∨ (x = true ∧ s = 9 ∧ v = true)
def seg (T : Table) (ok : Fin 18 → Bool → Prop) (l h : ℤ) (c z : Z) (k : ℕ) :=
      ∃ w : ℕ → Z, w 0 = c ∧ w k = z ∧ ∀ j : ℕ, j < k →
        let u := w j
        tick T u = some (w (j+1)) ∧ l ≤ u.2.1 ∧ u.2.1 ≤ h ∧ ok u.1 (u.2.2 u.2.1)
def rem (n d : ℕ) := (n-d-1) % d
def cost (n d : ℕ) :=
      (∑ t ∈ Finset.range (n-d-1),
        (2*t+2*(t % d)+7+(if t % d+1 = d then d+2 else 0))) + rem n d + 2*(n-d) + 3
def base (f : Tape) (b e m l : ℤ) (u : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then decide (i ≠ l ∧ (i ≤ m ∨ m+1+u < i)) else f i
def pre (f : Tape) (b e m l : ℤ) (u : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then decide (i ≠ l ∧ i ≠ m+1+u) else f i
def flag (r : Bool) (f : Tape) (b e m l : ℤ) (u : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then if l ≤ i ∧ i < m then r else if i=m then !r else decide (i ≠ m+1+u) else f i
structure Instr (T : Table) (r : Bool) : Prop where
  h0 : T 0 r = a true true 0
  h0n : T 0 (!r) = a true true 13
  h1f : T 1 false = a true false 1
  h1 : T 1 true = a true true 2
  h2 : T 2 true = a false false 6
  h5f : T 5 false = a false true 12
  h5 : T 5 true = a false true 5
  h6f : T 6 false = a true false 6
  h6 : T 6 true = a (!r) false 7
  h7f : T 7 false = a r false 8
  h7 : T 7 true = a r false 7
  h8f : T 8 false = a false true 0
  h8 : T 8 true = a false true 11
  h11 : T 11 r = a true true 11
  h11n : T 11 (!r) = a true true 5
  h12f : T 12 false = a false false 1
  h12 : T 12 true = a false false 6
namespace seg
variable {T : Table} {ok : Fin 18 → Bool → Prop} {l h : ℤ} {a b c : Z} {p q : ℕ}
theorem zero (a : Z) : seg T ok l h a a 0 := ⟨fun _ => a,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
theorem one (ha : tick T a = some b) (hl : l ≤ a.2.1) (hu : a.2.1 ≤ h) (ho : ok a.1 (a.2.2 a.2.1)) :
    seg T ok l h a b 1 := by
  refine ⟨fun i => if i=0 then a else b,rfl,rfl,?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨ha,hl,hu,ho⟩
theorem join (u : seg T ok l h a b p) (v : seg T ok l h b c q) : seg T ok l h a c (p+q) := by
  obtain ⟨x,x0,xp,hx⟩ := u
  obtain ⟨y,y0,yq,hy⟩ := v
  let z := fun i => if i ≤ p then x i else y (i-p)
  have he (i : ℕ) (hi : p ≤ i) : z i = y (i-p) := by
    by_cases e : i = p
    · subst i; simp [z,xp,y0]
    simp [z,show ¬i ≤ p by omega]
  refine ⟨z,by simp [z,x0],by rw [he _ (by omega),Nat.add_sub_cancel_left,yq],?_⟩
  intro i hi
  dsimp only
  by_cases a : i < p
  · simp only [z,ite_eq_left a.le,ite_eq_left (show i+1 ≤ p by omega)]
    exact hx i a
  rw [he i (by omega),he (i+1) (by omega),show i+1-p=i-p+1 by omega]
  exact hy _ (by omega)
end seg
end Roll
end

section
namespace Roll
variable {T : Table} {s : Fin 18} {d w : Bool} {l h : ℤ}
theorem walkR (ht : T s d = a w true s) (ok : inner s d) (f : Tape) (p q : ℤ)
    (hp : l ≤ p) (he : p ≤ q) (hq : q ≤ h+1) (hf : ∀ i, p ≤ i → i < q → f i = d) :
    seg T inner l h (s,p,f) (s,q,fun i => if p ≤ i ∧ i < q then w else f i) (q-p).toNat := by
  let F := fun (x : ℤ) (i : ℤ) => if p ≤ i ∧ i < x then w else f i
  refine ⟨fun j => (s,p+(j:ℤ),F (p+j)),?_,?_,?_⟩
  · have ee : F p = f := by funext i;simp [F,show ¬(p ≤ i ∧ i < p) by omega]
    simp [ee]
  · dsimp only;rw [show p+((q-p).toNat:ℤ)=q by omega]
  intro i hi
  have e : F (p+i) (p+i) = d := by simp [F,hf (p+i) (by omega) (by omega)]
  refine ⟨?_,by dsimp;omega,by dsimp;omega,by dsimp only;rw [e];exact ok⟩
  have hw : (fun j => if j=p+(i:ℤ) then w else F (p+i) j) = F (p+(↑(i+1:ℕ):ℤ)) := by
    funext j
    unfold F
    split_ifs <;> first | rfl | omega
  simp only [tick,e,ht,a,Option.map_some,ite_true,hw,show p+i+1=p+(↑(i+1:ℕ):ℤ) by omega]
theorem walkL (ht : T s d = a w false s) (ok : inner s d) (f : Tape) (p q : ℤ)
    (hp : p ≤ h) (he : q ≤ p) (hq : l-1 ≤ q) (hf : ∀ i, q < i → i ≤ p → f i = d) :
    seg T inner l h (s,p,f) (s,q,fun i => if q < i ∧ i ≤ p then w else f i) (p-q).toNat := by
  let F := fun (x : ℤ) (i : ℤ) => if x < i ∧ i ≤ p then w else f i
  refine ⟨fun j => (s,p-(j:ℤ),F (p-j)),?_,?_,?_⟩
  · have ee : F p = f := by funext i;simp [F,show ¬(p < i ∧ i ≤ p) by omega]
    simp [ee]
  · dsimp only;rw [show p-((p-q).toNat:ℤ)=q by omega]
  intro i hi
  have e : F (p-i) (p-i) = d := by simp [F,hf (p-i) (by omega) (by omega)]
  refine ⟨?_,by dsimp;omega,by dsimp;omega,by dsimp only;rw [e];exact ok⟩
  have hw : (fun j => if j=p-(i:ℤ) then w else F (p-i) j) = F (p-(↑(i+1:ℕ):ℤ)) := by
    funext j
    unfold F
    split_ifs <;> first | rfl | omega
  simp only [tick,e,ht,a,Option.map_some,Bool.false_eq_true,ite_false,hw,show p-i+ -1=p-(↑(i+1:ℕ):ℤ) by omega]
end Roll
end

section
namespace Roll

theorem left6 {T : Table} {r : Bool} (H : Instr T r) (f : Tape) (b e m l : ℤ) (u : ℕ)
    (hb : b ≤ l) (hm : l < m) (he : m+1+u ≤ e) :
    seg T inner (b-1) (e+1) (6,m+u,base f b e m l u)
      (8,l-1,flag r f b e m l u) (u+(m-l).toNat+1) := by
  let g := fun i : ℤ => if m < i ∧ i ≤ m+u then true else base f b e m l u i
  let j := fun i : ℤ => if i = m then !r else g i
  let v := fun i : ℤ => if l < i ∧ i ≤ m-1 then r else j i
  let d := (m-1-l).toNat
  have hg : g m = true := by
    unfold g base
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact decide_eq_true (by omega)
  have hv : v l = false := by
    unfold v j g base
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact decide_eq_false (by omega)
  have hf : (fun i => if i = l then r else v i) = flag r f b e m l u := by
    funext i
    unfold v j g base flag
    split_ifs <;> first | rfl | omega | (rw [decide_eq_decide]; omega) | (symm; exact decide_eq_true (by omega))
  have s0 : seg T inner (b-1) (e+1) (6,m+u,base f b e m l u) (6,m,g) u := by
    have hs := walkL H.h6f (by unfold inner; decide) (base f b e m l u) (m+u) m
      (l:=b-1) (h:=e+1) (by omega) (by omega) (by omega) (by
        intro i hi hi'
        unfold base
        rw [ite_eq_left (by omega)]
        exact decide_eq_false (by omega))
    rwa [show (m+u-m).toNat = u by omega] at hs
  have s1 : seg T inner (b-1) (e+1) (6,m,g) (7,m-1,j) 1 := by
    refine seg.one ?_ (by dsimp;omega) (by dsimp;omega) (by simp [inner])
    simp only [tick,hg,H.h6,a,Option.map_some,Bool.false_eq_true,ite_false,j,sub_eq_add_neg]
  have s2 : seg T inner (b-1) (e+1) (7,m-1,j) (7,l,v) d := by
    refine walkL H.h7 (by unfold inner; decide) j (m-1) l (by omega) (by omega) (by omega) ?_
    intro i hi hi'
    unfold j g base
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact decide_eq_true (by omega)
  have s3 : seg T inner (b-1) (e+1) (7,l,v) (8,l-1,flag r f b e m l u) 1 := by
    refine seg.one ?_ (by dsimp;omega) (by dsimp;omega) (by simp [inner])
    simp only [tick,hv,H.h7f,a,Option.map_some,Bool.false_eq_true,ite_false,hf,sub_eq_add_neg]
  rw [show u+(m-l).toNat+1 = u+1+d+1 by dsimp [d]; omega]
  exact ((s0.join s1).join s2).join s3

end Roll
end

section
namespace Roll

theorem right8 {T : Table} {r : Bool} (H : Instr T r) (f : Tape) (b e m l : ℤ) (u : ℕ)
    (hb : b ≤ l) (hm : l < m) (he : m+1+u ≤ e) (h0 : f (b-1) = false) :
    seg T inner (b-1) (e+1) (8,l-1,flag r f b e m l u)
      (if l=b then (13,m+1,pre f b e m (l-1) u) else (5,m+1,pre f b e m (l-1) u))
      ((m-l).toNat+2) := by
  let s : Fin 18 := if l=b then 0 else 11
  let z : Fin 18 := if l=b then 13 else 5
  let p := pre f b e m (l-1) u
  let g : Tape := fun i => if i=l-1 then false else flag r f b e m l u i
  let j : Tape := fun i => if i=m then !r else p i
  have ht : T 8 (flag r f b e m l u (l-1)) = a false true s := by
    by_cases h : l=b
    · subst l
      have hh : flag r f b e m b u (b-1) = false := by
        unfold flag
        rw [ite_eq_right (by omega),h0]
      rw [hh]
      simpa [s] using H.h8f
    · have hh : flag r f b e m l u (l-1) = true := by
        unfold flag
        split_ifs <;> grind
      rw [hh]
      simpa [s,h] using H.h8
  have hr : T s r = a true true s := by
    unfold s
    split
    · exact H.h0
    · exact H.h11
  have hn : T s (!r) = a true true z := by
    unfold s z
    split
    · exact H.h0n
    · exact H.h11n
  have hi (v : Bool) : inner s v := by
    unfold s
    split <;> simp [inner]
  have hj : j m = !r := by simp [j]
  have hw : (fun i => if i = m then true else j i) = p := by
    funext i
    by_cases h : i=m
    · subst i
      simp only [ite_true,p,pre,ite_eq_left (by omega : b ≤ m ∧ m ≤ e)]
      exact (decide_eq_true (by omega)).symm
    · simp [h,j]
  have hfirst : seg T inner (b-1) (e+1) (8,l-1,flag r f b e m l u) (s,l,g) 1 := by
    refine seg.one ?_ ?_ ?_ ?_
    · simp only [tick,ht,a,Option.map_some,ite_true,sub_add_cancel,g]
    · dsimp; omega
    · dsimp; omega
    · simp [inner]
  have hlast : seg T inner (b-1) (e+1) (s,m,j) (z,m+1,p) 1 := by
    refine seg.one ?_ ?_ ?_ ?_
    · simp only [tick,hj,hn,a,Option.map_some,ite_true,hw]
    · dsimp; omega
    · dsimp; omega
    · exact hi _
  have hread (i : ℤ) (h1 : l ≤ i) (h2 : i < m) : g i = r := by
    unfold g flag
    rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left ⟨h1,h2⟩]
  have hwrite (i : ℤ) : j i = if l ≤ i ∧ i < m then true else g i := by
    unfold j p pre g flag
    split_ifs <;> grind
  have run := walkR (l := b-1) (h := e+1) hr (hi r) g l m (by omega) hm.le (by omega) hread
  rw [← funext hwrite] at run
  have allseg := (hfirst.join run).join hlast
  rw [show 1+(m-l).toNat+1=(m-l).toNat+2 by omega] at allseg
  by_cases h : l=b <;> simpa only [z,p,h,ite_true,ite_false] using allseg

end Roll
end

section
namespace Roll
private lemma reset_keep (f : Tape) (i : ℤ) (w : Bool) (hr : f i = w) :
    (fun x : ℤ => if x = i then w else f x) = f := by
  funext x
  split
  · next he => rw [he,hr]
  · rfl

theorem reset5 {T : Table} {r : Bool} (H : Instr T r) (f : Tape) (b e m l : ℤ) (u : ℕ)
    (hb : b ≤ l) (hm : l < m) (he : m+1+u ≤ e) (h0 : f (e+1) = false) :
    let v := if m+1+u = e then 0 else u+1
    seg T inner (b-1) (e+1) (5,m+1,pre f b e m l u)
      (6,m+v,base f b e m l v) (u+2+(if m+1+u=e then u+3 else 0)) := by
  let p := m+1+(u:ℤ)
  have hp : base f b e m l u p = false := by
    unfold base p
    rw [ite_eq_left (by omega)]
    exact decide_eq_false (by omega)
  have h5 : seg T inner (b-1) (e+1)
      (5,m+1,pre f b e m l u) (5,p,base f b e m l u) u := by
    have hs := walkR (l:=b-1) (h:=e+1) H.h5 (by simp [inner]) (pre f b e m l u)
      (m+1) p (by omega) (by dsimp [p];omega) (by dsimp [p];omega) (by
        intro i hil hir
        unfold p at hir
        unfold pre
        rw [ite_eq_left (by omega)]
        exact decide_eq_true (by omega))
    have hw : (fun i => if m+1 ≤ i ∧ i < p then false else pre f b e m l u i) =
        base f b e m l u := by
      funext i
      unfold p pre base
      split_ifs <;> grind
    rwa [hw,show (p-(m+1)).toNat=u by unfold p;omega] at hs
  have h12 : seg T inner (b-1) (e+1)
      (5,p,base f b e m l u) (12,p+1,base f b e m l u) 1 := by
    refine seg.one ?_ (by dsimp [p];omega) (by dsimp [p];omega) (by simp [inner])
    simp only [tick,hp,H.h5f,a,Option.map_some,ite_true,reset_keep _ _ _ hp]
  have htop := h5.join h12
  dsimp only
  split_ifs with hx
  · have hp' : p = e := hx
    rw [hp'] at htop
    have hrf : base f b e m l u (e+1) = false := by
      unfold base
      rw [ite_eq_right (by omega),h0]
    have h1 : seg T inner (b-1) (e+1)
        (12,e+1,base f b e m l u) (1,e,base f b e m l u) 1 := by
      refine seg.one ?_ (by dsimp;omega) le_rfl (by simp [inner])
      simp only [tick,hrf,H.h12f,a,Option.map_some,Bool.false_eq_true,ite_false,
        reset_keep _ _ _ hrf,show e+1+(-1) = e by omega]
    let g : Tape := fun i => if b ≤ i ∧ i ≤ e then decide (i ≠ l) else f i
    have hwalk : seg T inner (b-1) (e+1)
        (1,e,base f b e m l u) (1,m,g) (u+1) := by
      have hs := walkL (l:=b-1) (h:=e+1) H.h1f (by simp [inner]) (base f b e m l u)
        e m (by omega) (by omega) (by omega) (by
          intro i hil hir
          unfold base
          rw [ite_eq_left (by omega)]
          exact decide_eq_false (by omega))
      have hw : (fun i => if m < i ∧ i ≤ e then true else base f b e m l u i) = g := by
        funext i
        unfold g base
        split_ifs <;> grind
      rwa [hw,show (e-m).toNat=u+1 by omega] at hs
    have hgm : g m = true := by
      unfold g
      rw [ite_eq_left (by omega)]
      exact decide_eq_true (by omega)
    have hgn : g (m+1) = true := by
      unfold g
      rw [ite_eq_left (by omega)]
      exact decide_eq_true (by omega)
    have h2 : seg T inner (b-1) (e+1) (1,m,g) (2,m+1,g) 1 := by
      refine seg.one ?_ (by dsimp;omega) (by dsimp;omega) (by simp [inner])
      simp only [tick,hgm,H.h1,a,Option.map_some,ite_true,reset_keep _ _ _ hgm]
    have heq : (fun i => if i=m+1 then false else g i) = base f b e m l 0 := by
      funext i
      unfold g base
      split_ifs <;> grind
    have h6 : seg T inner (b-1) (e+1) (2,m+1,g) (6,m,base f b e m l 0) 1 := by
      refine seg.one ?_ (by dsimp;omega) (by dsimp;omega) (by simp [inner,hgn])
      simp only [tick,hgn,H.h2,a,Option.map_some,Bool.false_eq_true,ite_false,heq,
        show m+1+(-1) = m by omega]
    rw [Nat.cast_zero,add_zero,show u+2+(u+3) = u+1+1+(u+1)+1+1 by omega]
    exact ((((htop.join h1).join hwalk).join h2).join h6)
  · have hrf : base f b e m l u (p+1) = true := by
      unfold p base
      rw [ite_eq_left (by omega)]
      exact decide_eq_true (by omega)
    have heq : (fun i => if i=p+1 then false else base f b e m l u i) =
        base f b e m l (u+1) := by
      funext i
      unfold p base
      split_ifs <;> grind
    rw [Nat.add_zero,show m+((u+1:ℕ):ℤ) = p by dsimp [p];omega]
    refine htop.join (seg.one ?_ (by dsimp [p];omega) (by dsimp [p];omega) (by simp [inner]))
    simp only [tick,hrf,H.h12,a,Option.map_some,Bool.false_eq_true,ite_false,heq,
      show p+1+(-1) = p by omega]

end Roll
end

section
namespace Roll
def span (d t : ℕ) := 2*t+2*(t % d)+7+(if t % d+1 = d then d+2 else 0)
def at6 (f : Tape) (b e m : ℤ) (d t : ℕ) : Z :=
  (6,m+(t % d:ℕ),base f b e m (m-t-1) (t % d))
theorem iteration {T : Table} {r : Bool} (H : Instr T r) (f : Tape) (b e m : ℤ)
    (d t : ℕ) (hd : 1 ≤ d) (em : e=m+d) (hb : b < m-t-1)
    (h0 : f (b-1) = false) (h1 : f (e+1) = false) :
    seg T inner (b-1) (e+1) (at6 f b e m d t) (at6 f b e m d (t+1)) (span d t) := by
  let u := t % d
  let l := m-t-1
  have hv : u < d := Nat.mod_lt _ hd
  have a : m+1+u ≤ e := by omega
  have hl : l < m := by unfold l;omega
  have x := left6 H f b e m l u hb.le hl a
  have y := right8 H f b e m l u hb.le hl a h0
  rw [ite_eq_right (show l ≠ b from hb.ne')] at y
  have z := reset5 H f b e m (l-1) u (by unfold l;omega) (by omega) a h1
  dsimp only at z
  have eq : (if m+1+(u:ℤ)=e then 0 else u+1) = (t+1) % d := by
    rw [← Nat.mod_add_mod]
    change _ = (u+1) % d
    split
    · rw [show u+1=d by omega,Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : u+1<d)]
  have full := (x.join y).join z
  have dur : u+(m-l).toNat+1+((m-l).toNat+2)+(u+2+(if m+1+(u:ℤ)=e then u+3 else 0)) = span d t := by
    unfold span
    have h : (m-l).toNat = t+1 := by unfold l;omega
    change _ = 2*t+2*u+7+(if u+1=d then d+2 else 0)
    split_ifs <;> omega
  rw [dur,eq,show l-1=m-(↑(t+1:ℕ):ℤ)-1 by unfold l;omega] at full
  exact full

theorem whole {T : Table} {r : Bool} (H : Instr T r) (b : ℤ) (n d : ℕ) (f : Tape)
    (hd : 1 ≤ d) (hn : d<n) (h0 : f (b-1)=false) (h1 : f (b+n+1)=false) :
    let m := b + ((n-d:ℕ):ℤ)
    seg T inner (b-1) (b+n+1) (6,m,pre f b (b+n) m (m-1) 0)
      (13,m+1,pre f b (b+n) m (b-1) (rem n d)) (cost n d) := by
  let e := b+(n:ℤ)
  let m := b+((n-d:ℕ):ℤ)
  have a : e=m+d := by unfold e m;omega
  let N := n-d-1
  have hb : m=b+N+1 := by unfold m N;omega
  have s (t : ℕ) (ht : t ≤ N) :
      seg T inner (b-1) (e+1) (at6 f b e m d 0) (at6 f b e m d t)
        (∑ i ∈ Finset.range t, span d i) := by
    induction t with
    | zero => simpa using (seg.zero (T:=T) (ok:=inner) (l:=b-1) (h:=e+1) (at6 f b e m d 0))
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact (ih (by omega)).join (iteration H f b e m d t hd a (by omega) h0 h1)
  have u : N % d < d := Nat.mod_lt _ hd
  have l := left6 H f b e m b (N % d) le_rfl (by omega) (by omega)
  have w := right8 H f b e m b (N % d) le_rfl (by omega) (by omega) h0
  rw [ite_eq_left rfl] at w
  have h := s N le_rfl
  have last : at6 f b e m d N = (6,m+(N % d:ℕ),base f b e m b (N % d)) := by
    unfold at6
    rw [show m-N-1=b by omega]
  have first : at6 f b e m d 0 = (6,m,pre f b e m (m-1) 0) := by
    simp only [at6,Nat.zero_mod,Nat.cast_zero,sub_zero,add_zero]
    congr 2
    funext i
    simp only [base,pre,Nat.cast_zero,add_zero]
    split
    · congr 1; apply propext;omega
    · rfl
  rw [first,last] at h
  have z := (h.join l).join w
  have dt : ((∑ i ∈ Finset.range N, span d i) + (N % d + (m-b).toNat+1)) +
        ((m-b).toNat+2) = cost n d := by
    unfold cost rem
    unfold span N
    have : (m-b).toNat = n-d := by unfold m;omega
    omega
  rw [dt] at z
  exact z
end Roll
end

section
theorem Conjectures.Goldbach.TmRollingResidueRound : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    let inner := fun (s : Fin 18) (b : Bool) =>
      s = 0 ∨ s = 1 ∨ (s = 2 ∧ b = true) ∨ s = 5 ∨ s = 6 ∨
      s = 7 ∨ s = 8 ∨ s = 11 ∨ s = 12
    let seg := fun (ok : Fin 18 → Bool → Prop) (l h : ℤ) (c z : Z) (k : ℕ) =>
      ∃ w : ℕ → Z, w 0 = c ∧ w k = z ∧ ∀ j : ℕ, j < k →
        let u := w j
        tick u = some (w (j+1)) ∧ l ≤ u.2.1 ∧ u.2.1 ≤ h ∧ ok u.1 (u.2.2 u.2.1)
    let rem := fun n d : ℕ => (n-d-1) % d
    let cost := fun n d : ℕ =>
      (∑ t ∈ Finset.range (n-d-1),
        (2*t+2*(t % d)+7+(if t % d+1 = d then d+2 else 0))) + rem n d + 2*(n-d) + 3
    let roundLaw :=
      ∀ (b : ℤ) (n d : ℕ) (f : ℤ → Bool), 1 ≤ d → d < n →
        f (b-1) = false → f (b+n+1) = false →
        let m := b + ((n-d : ℕ) : ℤ)
        let before := fun i : ℤ => if b ≤ i ∧ i ≤ b+n then
          decide (i ≠ m-1 ∧ i ≠ m+1) else f i
        let after := fun i : ℤ => if b ≤ i ∧ i ≤ b+n then
          decide (i ≠ m+1+(rem n d : ℤ)) else f i
        seg inner (b-1) (b+n+1) (6,m,before) (13,m+1,after) (cost n d)
    ∀ r : Bool,
    T 0 r = a true true 0 → T 0 (!r) = a true true 13 →
    T 1 false = a true false 1 → T 1 true = a true true 2 →
    T 2 true = a false false 6 →
    T 5 false = a false true 12 → T 5 true = a false true 5 →
    T 6 false = a true false 6 → T 6 true = a (!r) false 7 →
    T 7 false = a r false 8 → T 7 true = a r false 7 →
    T 8 false = a false true 0 → T 8 true = a false true 11 →
    T 11 r = a true true 11 → T 11 (!r) = a true true 5 →
    T 12 false = a false false 1 → T 12 true = a false false 6 →
    roundLaw) := by
  refine fun T r a b c d e f g h i j k l m o p q s x n z y h1 h2 h3 h4 => ?_
  have H : Roll.Instr T r := ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,o,p,q,s⟩
  have w := Roll.whole H x n z y h1 h2 h3 h4
  have eq (u : ℤ) (v : ℕ) : Roll.pre y x (x+n) u (x-1) v = (fun i =>
      if x ≤ i ∧ i ≤ x+n then decide (i ≠ u+1+(v:ℤ)) else y i) := by
    funext t
    unfold Roll.pre
    split
    · simp [show t ≠ x-1 by omega]
    · rfl
  dsimp only at w
  rw [eq] at w
  have eq0 (u : ℤ) : Roll.pre y x (x+n) u (u-1) 0 = (fun i => if x ≤ i ∧ i ≤ x+n then decide (i ≠ u-1 ∧ i ≠ u+1) else y i) := by funext i; simp only [Roll.pre,Nat.cast_zero,add_zero]
  rw [eq0] at w
  exact w
end
