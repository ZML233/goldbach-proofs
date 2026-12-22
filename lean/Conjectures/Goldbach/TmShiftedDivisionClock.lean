import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
namespace ShiftClock
abbrev Tape := ℤ → Bool
abbrev Z := Fin 18 × ℤ × Tape
abbrev Table := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def tick (T : Table) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)

structure Env where
  T : Table
  b : ℤ
  n : ℕ

def OK (e : Env) (z : ℕ → Z) (i : ℕ) :=
  tick e.T (z i) = some (z (i+1)) ∧ e.b ≤ (z i).2.1 ∧
  (z i).2.1 ≤ e.b+e.n+1 ∧ (z i).1 ≠ 14 ∧ (z i).1 ≠ 10

def Run (e : Env) (l : ℕ) (A B : Z) :=
  ∀ (z : ℕ → Z), (∀ i, z (i+1) = (tick e.T (z i)).getD (z i)) →
    ∀ t, z t = A → z (t+l) = B ∧ ∀ i, t ≤ i → i < t+l → OK e z i

variable {e : Env} {l m : ℕ} {A B C : Z}

lemma Run.join (h : Run e l A B) (g : Run e m B C) : Run e (l+m) A C := by
  intro z hz t ht
  obtain ⟨hb,h1⟩ := h z hz t ht
  obtain ⟨hc,h2⟩ := g z hz _ hb
  rw [← Nat.add_assoc]
  exact ⟨hc, fun i hi hi' => if h : i < t+l then h1 i hi h else h2 i (by omega) hi'⟩

def put (f : Tape) (x : ℤ) (v : Bool) : Tape := fun i => if i=x then v else f i
def paint (f : Tape) (x y : ℤ) (v : Bool) : Tape := fun i => if x ≤ i ∧ i ≤ y then v else f i

lemma one {a c : Fin 18} {v r w : Bool} {x : ℤ} {f : Tape}
    (h : e.T a w = some (v,r,c)) (hr : f x = w) (hl : e.b ≤ x) (hu : x ≤ e.b+e.n+1)
    (ha : a ≠ 14) (hb : a ≠ 10) :
    Run e 1 (a,x,f) (c,x+(if r then 1 else -1),put f x v) := by
  intro z hz t ht
  have step : tick e.T (z t) = some (c,x+(if r then 1 else -1),put f x v) := by
    rw [ht]; simp [tick, hr, h]; rfl
  have he := hz t
  rw [step] at he
  refine ⟨he, ?_⟩
  intro i hi hi'
  have : i = t := by omega
  subst i
  exact ⟨step.trans (congrArg some he.symm), by rw [ht]; exact ⟨hl,hu,ha,hb⟩⟩

lemma left {a : Fin 18} {w v : Bool} (h : e.T a w = some (v,false,a))
    (ha : a ≠ 14) (hb : a ≠ 10) (f : Tape) (x : ℤ) (l : ℕ)
    (hl : e.b ≤ x-l+1) (hu : x ≤ e.b+e.n+1)
    (hr : ∀ i, x-l < i → i ≤ x → f i = w) :
    Run e l (a,x,f) (a,x-l,paint f (x-l+1) x v) := by
  induction l with
  | zero =>
    have hp : paint f (x-↑(0:ℕ)+1) x v = f := by funext i; unfold paint; split <;> grind
    rw [hp]; simp [Run]; grind
  | succ l ih =>
    have hi := ih (by omega) (by intros; apply hr <;> omega)
    have hs : paint f (x-l+1) x v (x-l) = w := by
      unfold paint; split
      · omega
      · apply hr <;> omega
    have hj := hi.join (one h hs (by omega) (by omega) ha hb)
    have hp : put (paint f (x-l+1) x v) (x-l) v = paint f (x-↑(l+1)+1) x v := by
      funext i; unfold put paint; split_ifs <;> first | rfl | omega
    rw [hp, show x-↑l+(if false then (1:ℤ) else -1) = x-↑(l+1) by simp; omega] at hj
    exact hj

lemma right {a : Fin 18} {w v : Bool} (h : e.T a w = some (v,true,a))
    (ha : a ≠ 14) (hb : a ≠ 10) (f : Tape) (x : ℤ) (l : ℕ)
    (hl : e.b ≤ x) (hu : x+l-1 ≤ e.b+e.n+1)
    (hr : ∀ i, x ≤ i → i < x+l → f i = w) :
    Run e l (a,x,f) (a,x+l,paint f x (x+l-1) v) := by
  induction l with
  | zero =>
    have hp : paint f x (x+↑(0:ℕ)-1) v = f := by funext i; unfold paint; split <;> grind
    rw [hp]; simp [Run]; grind
  | succ l ih =>
    have hi := ih (by omega) (by intros; apply hr <;> omega)
    have hs : paint f x (x+l-1) v (x+l) = w := by
      unfold paint; split
      · omega
      · apply hr <;> omega
    have hj := hi.join (one h hs (by omega) (by omega) ha hb)
    have hp : put (paint f x (x+l-1) v) (x+l) v = paint f x (x+↑(l+1)-1) v := by
      funext i; unfold put paint; split_ifs <;> first | rfl | omega
    rw [hp, show x+↑l+(if true then (1:ℤ) else -1) = x+↑(l+1) by simp; omega] at hj
    exact hj

def band (e : Env) (f g : Tape) : Tape :=
  fun i => if e.b ≤ i ∧ i ≤ e.b+e.n then g i else f i
def mid (e : Env) (f : Tape) (j : ℕ) (r : Bool) (s : ℕ) := band e f (fun i =>
  if i ≤ e.b+j then decide (e.b < i ∧ i ≤ e.b+↑(j-s % j)) else
  if i = e.b+j+1 then !r else if i ≤ e.b+j+s then r else true)

def act (v r : Bool) (s : Fin 18) := some (v,r,s)
structure Rules (T : Table) (r u k : Bool) : Prop where
  t0 : T 3 true = act (!r) true 8
  t1 : T 8 true = act u false 11
  t2 : T 8 false = act false false 0
  t3 : T 11 r = act (!u) false 11
  t4 : T 11 (!r) = act true false 5
  t5 : T 5 false = act false false 5
  t6 : T 5 true = act false false 12
  t7 : T 12 false = act false true 1
  t8 : T 12 true = act true true 6
  t9 : T 6 false = act false true 6
  t10 : T 6 true = act (!r) true 7
  t11 : T 1 false = act true true 1
  t12 : T 1 true = act (!r) true 7
  t13 : T 7 (!u) = act r true 7
  t14 : T 7 u = act r true 8
  t15 : T 0 r = act true false 0
  t16 : T 0 (!r) = act (!k) false 10

variable {r u k : Bool} {f : Tape} {j s : ℕ}

lemma turn (h : Rules e.T r u k) (a x : ℤ) (d : ℕ)
    (ha : e.b < a) (hx : a+d = x) (hu : x+1 ≤ e.b+e.n)
    (g : Tape) (hprev : g (a-1) = decide (e.b < a-1))
    (hz : ∀ i, a ≤ i → i ≤ x → g i = false) (hend : g (x+1) = true) :
    Run e (1+(d+1)+1) (12,a-1,g)
      (7,x+2,put (paint g a x (decide (a-1=e.b))) (x+1) (!r)) := by
  by_cases hc : a-1 = e.b
  · have h0 := one (e:=e) (f:=g) (x:=a-1) h.t7 (by simpa [hc] using hprev)
      (by omega) (by omega) (by decide) (by decide)
    have he : put g (a-1) false = g := by
      funext i; unfold put; split
      · subst i; simpa [hc] using hprev.symm
      · rfl
    rw [he, show a-1+(if true then (1:ℤ) else -1) = a by simp] at h0
    have h1 := right (e:=e) h.t11 (by decide) (by decide) g a (d+1)
      (by omega) (by omega) (fun i hi hj => hz i hi (by omega))
    rw [show a+↑(d+1) = x+1 by omega, add_sub_cancel_right] at h1
    have h2 := one (e:=e) (f:=paint g a x true) (x:=x+1) h.t12
      (by simp [paint,hend]) (by omega) (by omega) (by decide) (by decide)
    rw [decide_eq_true hc]
    rw [show x+1+(if true then (1:ℤ) else -1) = x+2 by simp; omega] at h2
    exact (h0.join h1).join h2
  · have hh : e.b < a-1 := by omega
    have h0 := one (e:=e) (f:=g) (x:=a-1) h.t8 (by simpa [hh] using hprev)
      (by omega) (by omega) (by decide) (by decide)
    have he : put g (a-1) true = g := by
      funext i; unfold put; split
      · subst i; simpa [hh] using hprev.symm
      · rfl
    rw [he, show a-1+(if true then (1:ℤ) else -1) = a by simp] at h0
    have h1 := right (e:=e) h.t9 (by decide) (by decide) g a (d+1)
      (by omega) (by omega) (fun i hi hj => hz i hi (by omega))
    rw [show a+↑(d+1) = x+1 by omega, add_sub_cancel_right] at h1
    have h2 := one (e:=e) (f:=paint g a x false) (x:=x+1) h.t10
      (by simp [paint,hend]) (by omega) (by omega) (by decide) (by decide)
    rw [decide_eq_false hc]
    rw [show x+1+(if true then (1:ℤ) else -1) = x+2 by simp; omega] at h2
    exact (h0.join h1).join h2

set_option maxHeartbeats 1500000 in
lemma round (h : Rules e.T r u k) (f : Tape) (hj : 2 ≤ j) (hs : 1 ≤ s)
    (hn : j+s < e.n) :
    Run e (2*s+2*(s % j)+5) (8,e.b+j+s+1,mid e f j r s)
      (8,e.b+j+↑(s+1)+1,mid e f j r (s+1)) := by
  let x := e.b+j
  let y := x+s+1
  let d := s % j
  let a := x-d
  let F := mid e f j r s
  have hd : d < j := Nat.mod_lt _ (by omega)
  have ha : e.b < a := by omega
  have hy : y ≤ e.b+e.n := by omega
  have m1 : F y = true := by
    unfold F mid band; grind only
  have m2 : ∀ i, x+1 < i → i < y → F i = r := by
    intro i hlo hhi; unfold F mid band; grind only
  have m3 : F (x+1) = !r := by
    unfold F mid band; grind only
  have m4 : ∀ i, a < i → i ≤ x → F i = false := by
    intro i hlo hhi
    have hh : ¬(e.b < i ∧ i ≤ e.b+↑(j-s % j)) := by omega
    unfold F mid band; simp only [hh, decide_false]; grind only
  have m5 : F a = true := by
    have hh : e.b < a ∧ a ≤ e.b+↑(j-s % j) := by omega
    unfold F mid band; simp only [hh]; grind only
  have m6 : F (a-1) = decide (e.b < a-1) := by
    have hh : a-1 ≤ e.b+↑(j-s % j) := by omega
    unfold F mid band; simp only [hh, and_true]; grind only
  let F1 := put F y u
  let F2 := paint F1 (x+2) (y-1) (!u)
  let F3 := put F2 (x+1) true
  let F4 := paint F3 (a+1) x false
  let F5 := put F4 a false
  let F6 := put (paint F5 a x (decide (a-1=e.b))) (x+1) (!r)
  let F7 := paint F6 (x+2) (y-1) r
  have h1 : Run e 1 (8,y,F) (11,y-1,F1) := one h.t1 m1 (by omega) (by omega)
    (by decide) (by decide)
  have h2 : Run e (s-1) (11,y-1,F1) (11,x+1,F2) := by
    have H := left (e:=e) h.t3 (by decide) (by decide) F1 (y-1) (s-1)
      (by omega) (by omega) (by
        intro i hi hi'; unfold F1 put; rw [ite_eq_right (by omega)]; apply m2 <;> omega)
    rw [show y-1-↑(s-1) = x+1 by omega, show x+1+1=x+2 by omega] at H
    exact H
  have h3 : Run e 1 (11,x+1,F2) (5,x,F3) := by
    have he : F2 (x+1) = !r := by
      unfold F2 F1 paint put; split_ifs <;> first | exact m3 | omega
    have H := one (e:=e) h.t4 he (by omega) (by omega) (by decide) (by decide)
    rw [show x+1+(if false then (1:ℤ) else -1) = x by simp] at H
    exact H
  have h4 : Run e d (5,x,F3) (5,a,F4) := by
    apply left h.t5 (by decide) (by decide) _ _ _ (by omega) (by omega)
    intro i hi hi'; unfold F3 F2 F1 put paint
    have hv := m4 i hi hi'; grind only
  have h5 : Run e 1 (5,a,F4) (12,a-1,F5) := by
    apply one h.t6 _ (by omega) (by omega) (by decide) (by decide)
    unfold F4 F3 F2 F1 paint put
    grind only
  have h6 : Run e (1+(d+1)+1) (12,a-1,F5) (7,x+2,F6) := by
    apply turn h a x d ha (by omega) (by omega)
    · unfold F5 F4 F3 F2 F1 put paint; grind only
    · intro i hi hi'; unfold F5 F4 put paint; grind only
    · unfold F5 F4 F3 put paint; grind only
  have h7 : Run e (s-1) (7,x+2,F6) (7,y,F7) := by
    have H := right (e:=e) h.t13 (by decide) (by decide) F6 (x+2) (s-1)
      (by omega) (by omega) (by
        intro i hi hi'
        unfold F6 F5 F4 F3 F2 put paint; grind only)
    rw [show x+2+↑(s-1) = y by omega] at H
    exact H
  have h8 : Run e 1 (7,y,F7) (8,y+1,put F7 y r) := by
    apply one h.t14 _ (by omega) (by omega) (by decide) (by decide)
    unfold F7 F6 F5 F4 F3 F2 F1 put paint; grind only
  have H := ((((((h1.join h2).join h3).join h4).join h5).join h6).join h7).join h8
  have hm : (s+1) % j = if d+1 = j then 0 else d+1 := by
    rw [← Nat.mod_add_mod]; change (d+1) % j = _
    split
    · rename_i he; rw [he, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have endTape : put F7 y r = mid e f j r (s+1) := by
    funext i
    unfold F7 F6 F5 F4 F3 F2 F1 F put paint mid band
    rw [hm]
    have heq : e.b + ↑(j-s % j) = a := by omega
    rw [heq]
    by_cases hc : d+1=j
    · rw [ite_eq_left hc, Nat.sub_zero]; have he : a-1=e.b := by omega
      rw [decide_eq_true he]; grind (splits := 30) only
    · rw [ite_eq_right hc, show e.b + ↑(j-(d+1)) = a-1 by omega]; grind only
  rw [endTape, show 1+(s-1)+1+d+1+(1+(d+1)+1)+(s-1)+1 = 2*s+2*(s % j)+5 by omega,
    show y+1=e.b+j+↑(s+1)+1 by omega] at H
  exact H

def time (j s : ℕ) := 1 + ∑ i ∈ Finset.Ico 1 s, (2*i+2*(i % j)+5)

lemma nextTime (j s : ℕ) (hs : 1 ≤ s) :
    time j (s+1) = time j s + (2*s+2*(s % j)+5) := by
  unfold time
  rw [Finset.sum_Ico_succ_top hs, ← Nat.add_assoc]

lemma clock (hj : 2 ≤ j) (hs : 1 ≤ s) :
    time j s + s % j * (j-s % j) + 4 = s*(s+j+3) := by
  induction s, hs using Nat.le_induction with
  | base =>
    simp [time, Nat.mod_eq_of_lt (by omega : 1 < j)]
    omega
  | succ s hs ih =>
    have hd := Nat.mod_lt s (by omega : 0 < j)
    have hsub := Nat.sub_add_cancel hd.le
    rw [nextTime j s hs, ← Nat.mod_add_mod]
    by_cases h : s % j + 1 = j
    · rw [h, Nat.mod_self]
      rw [show j-s % j = 1 by omega] at ih
      nlinarith
    · rw [Nat.mod_eq_of_lt (by omega : s % j + 1 < j)]
      have h1 : j-s % j = j-(s % j+1)+1 := by omega
      rw [h1] at ih
      nlinarith [Nat.sub_add_cancel (by omega : s % j+1 ≤ j)]

def fee (n j : ℕ) := (n-j)*(n+4) - (n % j*(j-n % j)+3)

lemma cost {n : ℕ} (hj : 2 ≤ j) (hn : j < n) :
    fee n j = time j (n-j)+(n-j)+1 := by
  have h := clock (s:=n-j) hj (by omega)
  have hr : (n-j) % j = n % j := (Nat.mod_eq_sub_mod hn.le).symm
  rw [hr, Nat.sub_add_cancel hn.le] at h
  unfold fee
  rw [show n+4 = (n+3)+1 by omega, Nat.mul_add, Nat.mul_one]
  omega

def mark (e : Env) (f : Tape) (j : ℕ) : Z :=
  (3,e.b+j+1,band e f (fun i => decide (e.b < i ∧ i ≠ e.b+j)))
def cut (e : Env) (f : Tape) (j : ℕ) (k : Bool) : Z :=
  (10,e.b+j,band e f (fun i =>
      if i=e.b+j+1 then !k else decide (e.b < i ∧ (i ≤ e.b+↑(j-e.n % j) ∨ e.b+j < i))))

lemma start (h : Rules e.T r u k) (f : Tape) (hj : 2 ≤ j) (hn : j < e.n) :
    Run e (time j 1) (mark e f j) (8,e.b+j+↑(1:ℕ)+1,mid e f j r 1) := by
  let F := band e f (fun i => decide (e.b < i ∧ i ≠ e.b+j))
  have h1 : F (e.b+j+1) = true := by unfold F band; grind only
  have H := one (e:=e) h.t0 h1 (by omega) (by omega) (by decide) (by decide)
  have eq : put F (e.b+j+1) (!r) = mid e f j r 1 := by
    funext i
    unfold put F mid band
    rw [Nat.mod_eq_of_lt (by omega : 1 < j), show e.b + ↑(j-1) = e.b+j-1 by omega]
    by_cases hi : i ≤ e.b+j
    · simp only [show (i ≠ e.b+j) = (i ≤ e.b+j-1) by apply propext; omega]; grind only
    · grind only
  rw [eq] at H
  rw [show time j 1 = 1 by simp [time], Int.ofNat_one]
  exact H

lemma finish (h : Rules e.T r u k) (hj : 2 ≤ j) (hn : j < e.n)
    (hf : f (e.b+e.n+1) = false) :
    Run e (e.n-j+1) (8,e.b+j+↑(e.n-j)+1,mid e f j r (e.n-j)) (cut e f j k) := by
  let x := e.b+j
  let y := e.b+e.n
  let F := mid e f j r (e.n-j)
  have hy : e.b+j+↑(e.n-j) = y := by omega
  have hr : (e.n-j) % j = e.n % j := (Nat.mod_eq_sub_mod hn.le).symm
  have h1 : F (y+1) = false := by unfold F mid band; grind only
  have h2 : F (x+1) = !r := by unfold F mid band; grind only
  have h3 : ∀ i, x+1 < i → i ≤ y → F i = r := by
    intro i hi hi'; unfold F mid band; grind only
  have H := one (e:=e) h.t2 h1 (by omega) (by omega) (by decide) (by decide)
  have he : put F (y+1) false = F := by funext i; unfold put; grind only
  rw [he, show y+1+(if false then (1:ℤ) else -1) = y by simp] at H
  have G := left (e:=e) h.t15 (by decide) (by decide) F y (e.n-j-1)
    (by omega) (by omega) (by intro i hi hi'; apply h3 <;> omega)
  rw [show y-↑(e.n-j-1)=x+1 by omega, show x+1+1=x+2 by omega] at G
  have h4 : paint F (x+2) y true (x+1) = !r := by unfold paint; grind only
  have J := one (e:=e) h.t16 h4 (by omega) (by omega) (by decide) (by decide)
  have HJ := (H.join G).join J
  rw [show 1+(e.n-j-1)+1=e.n-j+1 by omega,
    show x+1+(if false then (1:ℤ) else -1) = x by simp] at HJ
  have eq : put (paint F (x+2) y true) (x+1) (!k) = (cut e f j k).2.2 := by
    funext i
    unfold put paint F mid cut band
    rw [hr]
    grind only
  rw [eq] at HJ
  rw [hy]
  exact HJ

lemma reach (h : Rules e.T r u k) (f : Tape) (hj : 2 ≤ j) (hs : 1 ≤ s)
    (hn : s ≤ e.n-j) :
    Run e (time j s) (mark e f j) (8,e.b+j+s+1,mid e f j r s) := by
  induction s, hs using Nat.le_induction with
  | base => exact start h f hj (by omega)
  | succ s hs ih =>
    rw [nextTime j s hs]
    exact (ih (by omega)).join (round h f hj hs (by omega))

def path (e : Env) (A : Z) : ℕ → Z
  | 0 => A
  | t+1 => (tick e.T (path e A t)).getD (path e A t)

lemma solve (h : Rules e.T r u k) (hj : 2 ≤ j) (hn : j < e.n)
    (hf : f (e.b+e.n+1) = false) :
    fee e.n j = time j (e.n-j)+(e.n-j)+1 ∧
    ∃ z : ℕ → Z, z 0 = mark e f j ∧ z (fee e.n j) = cut e f j k ∧
      (∀ s, 1 ≤ s → s ≤ e.n-j → z (time j s) = (8,e.b+j+s+1,mid e f j r s)) ∧
      ∀ i < fee e.n j, OK e z i := by
  let z := path e (mark e f j)
  have hz : ∀ i, z (i+1) = (tick e.T (z i)).getD (z i) := fun i => by simp [z,path]
  have hall := (reach h f hj (show 1 ≤ e.n-j by omega) le_rfl).join (finish h hj hn hf)
  have hfee := cost hj hn
  rw [← Nat.add_assoc, ← hfee] at hall
  have ht := hall z hz 0 rfl
  rw [zero_add] at ht
  refine ⟨hfee,z,rfl,ht.1,?_,fun i hi => ht.2 i (Nat.zero_le _) hi⟩
  intro s hs hu
  simpa only [zero_add] using ((reach h f hj hs hu) z hz 0 rfl).1

end ShiftClock

theorem Conjectures.Goldbach.TmShiftedDivisionClock : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ r u k : Bool,
    T 3 true = a (!r) true 8 → T 8 true = a u false 11 →
    T 8 false = a false false 0 → T 11 r = a (!u) false 11 →
    T 11 (!r) = a true false 5 → T 5 false = a false false 5 →
    T 5 true = a false false 12 → T 12 false = a false true 1 →
    T 12 true = a true true 6 → T 6 false = a false true 6 →
    T 6 true = a (!r) true 7 → T 1 false = a true true 1 →
    T 1 true = a (!r) true 7 → T 7 (!u) = a r true 7 →
    T 7 u = a r true 8 → T 0 r = a true false 0 →
    T 0 (!r) = a (!k) false 10 →
    ∀ (b : ℤ) (f : ℤ → Bool) (n : ℕ), f (b+n+1) = false →
    let band := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let mark := fun j : ℕ => ((3,b+j+1,band (fun i => decide (b < i ∧ i ≠ b+j))) : Z)
    let cut := fun j : ℕ => ((10,b+j,band (fun i =>
      if i=b+j+1 then !k else decide (b < i ∧ (i ≤ b+↑(j-n % j) ∨ b+j < i)))) : Z)
    let fee := fun j : ℕ => (n-j)*(n+4) - (n % j*(j-n % j)+3)
    ∀ j : ℕ, 2 ≤ j → j < n →
    let time := fun s : ℕ => 1 + ∑ i ∈ Finset.Ico 1 s, (2*i+2*(i % j)+5)
    let mid := fun s : ℕ => band (fun i =>
      if i ≤ b+j then decide (b < i ∧ i ≤ b+↑(j-s % j)) else
      if i = b+j+1 then !r else if i ≤ b+j+s then r else true)
    fee j = time (n-j)+(n-j)+1 ∧
    ∃ z : ℕ → Z, z 0 = mark j ∧ z (fee j) = cut j ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = (8,b+j+s+1,mid s)) ∧
      ∀ i < fee j, tick (z i) = some (z (i+1)) ∧
        b ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧ (z i).1 ≠ 14 ∧ (z i).1 ≠ 10) := by
  dsimp only
  intro T r u k h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 b f n hf j hj hn
  have rules : ShiftClock.Rules T r u k :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  exact ShiftClock.solve (e := ⟨T,b,n⟩) (f:=f) rules hj hn hf
