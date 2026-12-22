import Mathlib

/- Assemble the residue sweeps until reaching the largest proper divisor. -/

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
def before (f : Tape) (b e m : ℤ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then decide (i ≠ m-1 ∧ i ≠ m+1) else f i
def after (f : Tape) (b e m : ℤ) (r : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then decide (i ≠ m+1+(r:ℤ)) else f i
def gap (x : Bool) (f : Tape) (b e m : ℤ) (r : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then decide (i ≤ m ∨ m+1+(r:ℤ) < i ∨ (x = true ∧ i = m+1+(r:ℤ))) else f i
structure Rules (T : Table) (x : Bool) : Prop where
  h1 : T 1 true = a true true 2
  h2 : T 2 true = a false false 6
  h2f : T 2 false = none
  h13f : T 13 false = a x true 3
  h13 : T 13 true = a false true 13
  h3 : T 3 true = a true false (if x then 9 else 14)
  h9 : x = true → T 9 true = a true false 14
  h14f : T 14 false = a true false 14
  h14 : T 14 true = a false true 1
end Roll
end

section
namespace Roll
def solid (f : Tape) (b e : ℤ) : Tape := fun i => if b ≤ i ∧ i ≤ e then true else f i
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
variable {T : Table} {x : Bool}
def blank (f : Tape) (b e m : ℤ) : Tape := fun i => if i=m then false else solid f b e i
theorem start (H : Rules T x) (f : Tape) (b e m : ℤ) (hb : b ≤ m) (he : m+1 ≤ e) :
    seg T (used x) (b-1) (e+1) (14,m,solid f b e) (2,m+2,blank f b e m) 2 := by
  have u : seg T (used x) (b-1) (e+1) (14,m,solid f b e) (1,m+1,blank f b e m) 1 := by
    apply seg.one
    · have a0 : solid f b e m = true := by simp [solid,hb,show m ≤ e by omega]
      simp only [tick,a0,H.h14,a]
      rfl
    · dsimp;omega
    · dsimp;omega
    · exact Or.inr (Or.inr (Or.inl rfl))
  have v : seg T (used x) (b-1) (e+1) (1,m+1,blank f b e m) (2,m+2,blank f b e m) 1 := by
    have a1 : blank f b e m (m+1) = true := by simp [blank,solid,he,show b ≤ m+1 by omega]
    apply seg.one
    · have hw : (fun i => if i=m+1 then true else blank f b e m i) = blank f b e m := by
        funext i
        split <;> simp_all only
      simp only [tick,a1,H.h1,a,Option.map_some,ite_true,hw,show m+1+1=m+2 by omega]
    · dsimp;omega
    · dsimp;omega
    · exact Or.inl (Or.inr (Or.inl rfl))
  exact u.join v
theorem launch (H : Rules T x) (f : Tape) (b e m : ℤ) (hb : b ≤ m) (he : m+2 ≤ e) :
    seg T (used x) (b-1) (e+1) (14,m,solid f b e) (6,m+1,before f b e (m+1)) 3 := by
  have a2 : blank f b e m (m+2) = true := by simp [blank,solid,he,show b ≤ m+2 by omega]
  have v : seg T (used x) (b-1) (e+1) (2,m+2,blank f b e m) (6,m+1,before f b e (m+1)) 1 := by
    apply seg.one
    · have hw : (fun i => if i=m+2 then false else blank f b e m i) = before f b e (m+1) := by
        funext i
        simp only [blank,before,solid]
        split_ifs <;> first | rfl | (simp; omega)
      simp only [tick,a2,H.h2,a,Option.map_some,Bool.false_eq_true,ite_false,hw,show m+2+ -1=m+1 by omega]
    · dsimp;omega
    · dsimp;omega
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,a2⟩)))
  exact (start H f b e m hb (by omega)).join v
def Law (T : Table) :=
  ∀ (b : ℤ) (n j : ℕ) (f : Tape), 1 ≤ j → j < n → f (b-1) = false → f (b+n+1) = false →
    let m := b + ((n-j : ℕ) : ℤ)
    seg T inner (b-1) (b+n+1) (6,m,before f b (b+n) m) (13,m+1,after f b (b+n) m (rem n j)) (cost n j)
theorem lift {l h : ℤ} {a b : Z} {p : ℕ} (s : seg T inner l h a b p) : seg T (used x) l h a b p := by
  obtain ⟨z,u,v,w⟩ := s
  exact ⟨z,u,v,fun i hi => ⟨(w i hi).1,(w i hi).2.1,(w i hi).2.2.1,Or.inl (w i hi).2.2.2⟩⟩
end Roll
end

section
namespace Roll

theorem sweep {T : Table} {x : Bool} (H : Rules T x) (f : Tape) (b e m : ℤ) (r : ℕ)
    (hb : b ≤ m) (he : m+1+(r:ℤ) ≤ e) :
    seg T (used x) (b-1) (e+1) (13,m+1,after f b e m r)
      (3,m+2+(r:ℤ),gap x f b e m r) (r+1) := by
  let c := m+1
  have hc : c = m+1 := rfl
  let p := fun (j : ℕ) (i : ℤ) => if c ≤ i ∧ i < c+j then false else after f b e m r i
  have s : seg T (used x) (b-1) (e+1) (13,c,after f b e m r) (13,c+r,p r) r := by
    refine ⟨fun j => (13,c+j,p j),?_,rfl,?_⟩
    · have hp : p 0 = after f b e m r := by
        funext i
        unfold p
        rw [ite_eq_right (by omega)]
      simp [hp]
    intro j hj
    have hr : p j (c+j) = true := by
      unfold p after
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact decide_eq_true (by omega)
    have hstep : (fun i => if i = c + (j:ℤ) then false else p j i) = p (j+1) := by
      funext i
      unfold p
      split_ifs <;> first | rfl | omega
    refine ⟨?_,by dsimp;omega,by dsimp;omega,Or.inr (Or.inl rfl)⟩
    simp only [tick,hr,H.h13,a,Option.map_some,ite_true,hstep]
    push_cast
    rw [add_assoc]
  have hl : p r (c+r) = false := by
    unfold p after
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact decide_eq_false (by omega)
  have hg : (fun i => if i = c + (r:ℤ) then x else p r i) = gap x f b e m r := by
    funext i
    unfold p after gap
    by_cases hi : i = c + r
    · rw [ite_eq_left hi,ite_eq_left (by omega)]
      cases x <;> simp <;> omega
    rw [ite_eq_right hi]
    by_cases hu : c ≤ i ∧ i < c+r
    · rw [ite_eq_left hu,ite_eq_left (by omega)]
      exact (decide_eq_false (by omega)).symm
    rw [ite_eq_right hu]
    by_cases ht : b ≤ i ∧ i ≤ e
    · rw [ite_eq_left ht,ite_eq_left ht]
      exact (decide_eq_true (by omega)).trans (decide_eq_true (by omega)).symm
    rw [ite_eq_right ht,ite_eq_right ht]
  refine s.join (seg.one ?_ (by dsimp;omega) (by dsimp;omega) (Or.inr (Or.inl rfl)))
  simp only [tick,hl,H.h13f,a,Option.map_some,ite_true,hg]
  rw [show c+(r:ℤ)+1 = m+2+(r:ℤ) by omega]

end Roll
end

section
namespace Roll
private def leftGap (f : Tape) (b e m : ℤ) (r : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ e then decide (i ≤ m ∨ m+(r:ℤ) < i) else f i

private lemma fill14 {T : Table} {x : Bool} (H : Rules T x) (f : Tape)
    (b e m : ℤ) (r : ℕ) (hb : b ≤ m) (he : m+(r:ℤ) ≤ e) :
    seg T (used x) (b-1) (e+1) (14,m+(r:ℤ),leftGap f b e m r)
      (14,m,solid f b e) r := by
  induction r with
  | zero =>
    have hh : leftGap f b e m 0 = solid f b e := by
      funext i
      simp only [leftGap,solid,Nat.cast_zero,add_zero]
      split <;> grind
    rw [hh,Nat.cast_zero,add_zero]
    exact seg.zero _
  | succ r ih =>
    let z := m+((r+1:ℕ):ℤ)
    have hread : leftGap f b e m (r+1) z = false := by
      unfold leftGap z
      split <;> grind
    have hw : (fun i => if i = z then true else leftGap f b e m (r+1) i) =
        leftGap f b e m r := by
      funext i
      unfold leftGap z
      split_ifs <;> grind
    conv => arg 7; rw [Nat.add_comm r 1]
    refine seg.join (seg.one ?_ ?_ ?_ ?_) (ih (by omega))
    · change tick T (14,z,leftGap f b e m (r+1)) = _
      simp only [tick,hread,H.h14f,a,Option.map_some,Bool.false_eq_true,ite_false,hw,
        show z+(-1) = m+(r:ℤ) by unfold z; omega]
    · dsimp; omega
    · dsimp; omega
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem restore {T : Table} {x : Bool} (H : Rules T x) (f : Tape) (b e m : ℤ)
    (r : ℕ) (hb : b ≤ m) (he : m+2+(r:ℤ) ≤ e) :
    seg T (used x) (b-1) (e+1) (3,m+2+(r:ℤ),gap x f b e m r)
      (14,m,solid f b e) (r+2) := by
  let z := m+2+(r:ℤ)
  let y := m+1+(r:ℤ)
  let j : Fin 18 := if x then 9 else 14
  have h1 : gap x f b e m r z = true := by
    unfold gap z
    split <;> grind
  have h2 : gap x f b e m r y = x := by
    unfold gap y
    split <;> cases x <;> grind
  have ht : T j x = a true false 14 := by
    unfold j
    split
    · next hx => rw [hx]; exact H.h9 hx
    · next hx => rw [Bool.eq_false_iff.mpr hx]; exact H.h14f
  have hkeep : (fun i => if i = z then true else gap x f b e m r i) =
      gap x f b e m r := by
    funext i
    split
    · next hi => rw [hi,h1]
    · rfl
  have hw : (fun i => if i = y then true else gap x f b e m r i) =
      leftGap f b e m r := by
    funext i
    unfold y gap leftGap
    split_ifs <;> grind
  have hs : seg T (used x) (b-1) (e+1) (3,z,gap x f b e m r)
      (j,y,gap x f b e m r) 1 := by
    refine seg.one ?_ ?_ ?_ ?_
    · simp only [tick,h1,H.h3,a,Option.map_some,Bool.false_eq_true,ite_false,hkeep,
        show z+(-1) = y by unfold z y; omega]
      rfl
    · dsimp [z]; omega
    · dsimp [z]; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h1⟩)))
  have hs' : seg T (used x) (b-1) (e+1) (j,y,gap x f b e m r)
      (14,m+(r:ℤ),leftGap f b e m r) 1 := by
    refine seg.one ?_ ?_ ?_ ?_
    · simp only [tick,h2,ht,a,Option.map_some,Bool.false_eq_true,ite_false,hw,
        show y+(-1) = m+(r:ℤ) by unfold y; omega]
    · dsimp [y]; omega
    · dsimp [y]; omega
    · change used x j (gap x f b e m r y)
      rw [h2]
      cases x <;> simp [used,j]
  rw [Nat.add_comm r 2]
  exact (hs.join hs').join (fill14 H f b e m r hb (by omega))
end Roll
end

section
namespace Roll

private lemma rem_dvd {n j : ℕ} (hj : 1 ≤ j) (hlt : j < n) :
    rem n j + 1 = j ↔ j ∣ n := by
  let m := n-j-1
  have he : n = j*(m/j+1) + (m % j+1) := by
    have := Nat.mod_add_div m j
    rw [Nat.mul_add, Nat.mul_one]
    unfold m at *
    omega
  have ht : j ∣ n ↔ j ∣ m % j+1 := by
    conv_lhs => rw [he]
    exact Nat.dvd_add_right (dvd_mul_right _ _)
  rw [ht]
  change m % j+1 = j ↔ _
  have hu := Nat.mod_lt m (by omega : 0 < j)
  constructor
  · intro h
    rw [h]
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < m % j+1) h
    omega

-- Largest proper divisor as in ShiftTrial.factors,
-- Conjectures.Goldbach.TmShiftedTrialCore.Descent.
theorem num (n : ℕ) (hn : 2 ≤ n) :
    let d := n / n.minFac
    1 ≤ d ∧ d < n ∧ (n.Prime ↔ d ≤ 1) ∧
      ∀ j, d ≤ j → j < n → rem n j < j ∧ (rem n j + 1 = j ↔ j = d) := by
  intro d
  have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have h1 : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0 < n.minFac)).2
    (by rw [one_mul]; exact Nat.minFac_le (by omega))
  have ht : d * 2 ≤ n := (Nat.mul_le_mul_left d h2).trans_eq
    (Nat.div_mul_cancel (Nat.minFac_dvd n))
  have hm : ∀ j, d < j → j < n → ¬ j ∣ n := by
    intro j hj hj' hdv
    have hk : 2 ≤ n/j := by
      have he := Nat.div_mul_cancel hdv
      by_contra h
      have hle := Nat.mul_le_mul_right j (show n/j ≤ 1 by omega)
      omega
    have hmn := Nat.minFac_le_of_dvd hk (Nat.div_dvd_of_dvd hdv)
    have hh := Nat.div_le_div_left (a:=n) hmn (by omega)
    rw [Nat.div_div_self hdv (by omega)] at hh
    exact hj.not_ge hh
  refine ⟨h1,by omega,⟨?_,?_⟩,?_⟩
  · intro hp
    unfold d
    rw [hp.minFac_eq,Nat.div_self (by omega)]
  · intro he
    exact Nat.prime_def_lt'.mpr ⟨hn,fun j hj hj' => hm j (by omega) hj'⟩
  · intro j hj hlt
    refine ⟨Nat.mod_lt _ (by omega),?_⟩
    rw [rem_dvd (by omega) hlt]
    constructor
    · intro h
      by_contra he
      exact hm j (by omega) hlt h
    · rintro rfl
      exact Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
end Roll
end

section
namespace Roll
def part (n d j : ℕ) := cost n j + rem n j + 1 + (if j=d then 0 else rem n j + 5)
def last (x : Bool) (f : Tape) (b : ℤ) (n d : ℕ) : Tape := fun i =>
  if b ≤ i ∧ i ≤ b+n then decide (i ≤ b+((n-d:ℕ):ℤ) ∨ (x = true ∧ i = b+n)) else f i
def atM (b : ℤ) (n j : ℕ) := b + ((n-j:ℕ):ℤ)
theorem loop {T : Table} {x : Bool} (H : Rules T x) (hl : Law T) (b : ℤ) (n : ℕ) (f : Tape)
    (hn : 2 ≤ n) (h0 : f (b-1) = false) (he : f (b+n+1) = false) :
    let d := n/n.minFac
    ∀ j, d ≤ j → j < n →
      seg T (used x) (b-1) (b+n+1)
       (6,atM b n j,before f b (b+n) (atM b n j)) (3,b+n+1,last x f b n d)
       (∑ i ∈ Finset.Ico d (j+1),part n d i) := by
  let d := n/n.minFac
  obtain ⟨hd,hu,_,hc⟩ := num n hn
  change 1 ≤ d at hd
  change d < n at hu
  have beginRound (j : ℕ) (a : d ≤ j) (u : j < n) :
      seg T (used x) (b-1) (b+n+1) (6,atM b n j,before f b (b+n) (atM b n j))
       (3,atM b n j+2+(rem n j:ℤ),gap x f b (b+n) (atM b n j) (rem n j))
       (cost n j + rem n j + 1) := by
    have hr := (hc j a u).1
    rw [Nat.add_assoc]
    exact (lift (x:=x) (hl b n j f (by omega) u h0 he)).join
      (sweep H f b (b+n) _ _ (by omega) (by omega))
  dsimp only
  intro j hj
  change d ≤ j at hj
  induction j,hj using Nat.le_induction with
  | base =>
    intro u
    have h := beginRound d le_rfl u
    have e : rem n d + 1 = d := (hc d le_rfl u).2.mpr rfl
    have p : atM b n d + 2 + (rem n d:ℤ) = b+n+1 := by unfold atM;omega
    have a : gap x f b (b+n) (atM b n d) (rem n d) = last x f b n d := by
      funext i
      simp only [gap,last,atM]
      split
      · congr 1
        apply propext
        have h : b + (↑(n-d:ℕ):ℤ) + 1 + ↑(rem n d) = b+n := by omega
        rw [h]
        exact or_congr_right (or_iff_right (by omega))
      · rfl
    rw [p,a] at h
    change seg _ _ _ _ _ _ (∑ i ∈ Finset.Ico d (d+1),part n d i)
    simpa [part] using h
  | succ j hj ih =>
    intro u
    have l := beginRound (j+1) (by omega) u
    have hne : rem n (j+1) + 1 ≠ j+1 := by
      intro heq
      have : j+1 = d := (hc _ (by omega) u).2.mp heq
      omega
    have r := (hc (j+1) (by omega) u).1
    let m := atM b n (j+1)
    have hm : b ≤ m := by unfold m atM; omega
    have hv : m + 2 + (rem n (j+1):ℤ) ≤ b+n := by unfold m atM;omega
    have a := (restore H f b (b+n) m (rem n (j+1)) hm hv).join
      (launch H f b (b+n) m hm (by omega))
    rw [show m+1 = atM b n j by unfold m atM;omega] at a
    have z := (l.join a).join (ih (by omega))
    change seg _ _ _ _ _ _ (∑ i ∈ Finset.Ico d (j+1+1),part n d i)
    rw [Finset.sum_Ico_succ_top (by omega),Nat.add_comm _ (part n d (j+1))]
    unfold part
    rw [ite_eq_right (show j+1 ≠ d by omega),show rem n (j+1)+5=rem n (j+1)+2+3 by omega]
    exact z
end Roll
end

section
namespace Roll
def finalTape (x : Bool) (f : Tape) (b : ℤ) (n : ℕ) : Tape := fun i =>
  if n = 1 then (if i=b then false else f i) else last x f b n (n/n.minFac) i
def target (x : Bool) (f : Tape) (b : ℤ) (n : ℕ) : Z :=
  if n=1 then (2,b+2,finalTape x f b n) else (3,b+n+1,finalTape x f b n)
def len (n : ℕ) := if n=1 then 2 else 3 + ∑ j ∈ Finset.Ico (n/n.minFac) n,part n (n/n.minFac) j
theorem finish {T : Table} {x : Bool} (H : Rules T x) (hl : Law T) (b : ℤ) (n : ℕ) (f : Tape)
    (hn : 1 ≤ n) (h0 : f (b-1) = false) (he : f (b+n+1) = false)
    (hf : ∀ i, b ≤ i → i ≤ b+n → f i = true) :
    0 < len n ∧ seg T (used x) (b-1) (b+n+1) (14,b,f) (target x f b n) (len n) ∧
      ¬ used x (target x f b n).1 ((target x f b n).2.2 (target x f b n).2.1) ∧
      (n = 1 → tick T (target x f b n) = none) ∧
      (2 ≤ n → (n.Prime ↔ finalTape x f b n (b+n-1) = true)) := by
  have eq : solid f b (b+n) = f := by
    funext i
    unfold solid
    split
    · exact (hf i (by omega) (by omega)).symm
    · rfl
  by_cases e : n = 1
  · subst n
    have tape1 : finalTape x f b 1 = blank f b (b+1) b := by
      rw [show b+1 = b+((1:ℕ):ℤ) by omega]
      funext i
      simp only [finalTape,ite_true,blank,eq]
    have p : target x f b 1 = (2,b+2,blank f b (b+1) b) := by simp [target,tape1]
    have u := start H f b (b+1) b le_rfl le_rfl
    simp only [Nat.cast_one] at eq he ⊢
    have l : blank f b (b+1) b (b+2) = false := by
      rw [show b+1+1=b+2 by omega] at he
      simp [blank,eq,he]
    rw [eq] at u
    rw [p]
    refine ⟨by decide,u,?_,?_,by omega⟩
    · dsimp only
      rw [l]
      unfold used inner; cases x <;> decide
    · intro _
      simp [tick,l,H.h2f]
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hd,hu,pr,_⟩ := num n hn2
  have v := loop H hl b n f hn2 h0 he (n-1) (by omega) (by omega)
  have s := launch H f b (b+n) b le_rfl (by omega)
  rw [eq] at s
  rw [show atM b n (n-1) = b+1 by unfold atM;omega,show n-1+1=n by omega] at v
  have p : target x f b n = (3,b+n+1,last x f b n (n/n.minFac)) := by
    have a : finalTape x f b n = last x f b n (n/n.minFac) := by funext i;simp [finalTape,e]
    simp only [target,ite_eq_right e,a]
  rw [p]
  refine ⟨by unfold len; rw [ite_eq_right e];omega,?_,?_,fun l => (e l).elim,?_⟩
  · unfold len
    rw [ite_eq_right e]
    exact s.join v
  · have a : last x f b n (n/n.minFac) (b+n+1) = false := by simp [last,he]
    dsimp only
    rw [a]
    unfold used inner; cases x <;> decide
  · intro _
    rw [pr]
    simp only [finalTape,ite_eq_right e,last,ite_eq_left (show b≤b+n-1 ∧ b+n-1≤b+n by omega),decide_eq_true_eq]
    omega
end Roll
end

section
theorem Conjectures.Goldbach.TmRollingDivisorPort : (by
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
    ∀ x : Bool,
    T 1 true = a true true 2 → T 2 true = a false false 6 → T 2 false = none →
    T 13 false = a x true 3 → T 13 true = a false true 13 →
    T 3 true = a true false (if x then 9 else 14) →
    (x = true → T 9 true = a true false 14) →
    T 14 false = a true false 14 → T 14 true = a false true 1 →
    roundLaw →
    let used := fun (s : Fin 18) (v : Bool) =>
      inner s v ∨ s = 13 ∨ s = 14 ∨ (s = 3 ∧ v = true) ∨ (x = true ∧ s = 9 ∧ v = true)
    let duration := fun n : ℕ =>
      let d := n / n.minFac
      3 + ∑ j ∈ Finset.Ico d n,
        (cost n j + rem n j + 1 + (if j = d then 0 else rem n j + 5))
    ∀ (b : ℤ) (n : ℕ) (f : ℤ → Bool), 1 ≤ n →
      f (b-1) = false → f (b+n+1) = false →
      (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      let out := fun i : ℤ =>
        if n = 1 then (if i = b then false else f i)
        else if b ≤ i ∧ i ≤ b+n then
          decide (i ≤ b+((n-n/n.minFac : ℕ) : ℤ) ∨ (x = true ∧ i = b+n)) else f i
      let z : Z := if n = 1 then (2,b+2,out) else (3,b+n+1,out)
      let k := if n = 1 then 2 else duration n
      0 < k ∧ seg used (b-1) (b+n+1) (14,b,f) z k ∧
      ¬ used z.1 (z.2.2 z.2.1) ∧ (n = 1 → tick z = none) ∧
      (2 ≤ n → (n.Prime ↔ out (b+n-1) = true))) := by
  exact fun T x h1 h2 h2f h13f h13 h3 h9 h14f h14 law b n f hn h0 he hf =>
    Roll.finish (T:=T) (x:=x) ⟨h1,h2,h2f,h13f,h13,h3,h9,h14f,h14⟩ law b n f hn h0 he hf
end
