import Mathlib

private abbrev CTape := ℤ → Bool
private abbrev CCfg := Fin 18 × ℤ × CTape
private abbrev CTbl := Fin 18 → Bool → Option (Bool × Bool × Fin 18)

private def ctick (T : CTbl) (z : CCfg) : Option CCfg :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)

private structure ClockRun where
  T : CTbl
  z : ℕ → CCfg
  next : ∀ t d, ctick T (z t) = some d → z (t+1) = d
  b : ℤ
  n : ℕ

namespace ClockRun

private def Good (p : ClockRun) (t : ℕ) : Prop :=
  ∀ i < t, ctick p.T (p.z i) = some (p.z (i+1)) ∧
    p.b-1 ≤ (p.z i).2.1 ∧ (p.z i).2.1 ≤ p.b+p.n+1 ∧ (p.z i).1 ≠ 10 ∧
    (i ≠ 0 → (p.z i).1 ≠ 3)

private def At (p : ClockRun) (t : ℕ) (q : Fin 18) (x : ℤ) (f : CTape) :=
  p.z t = (q,x,f) ∧ p.Good t

private def put (f : CTape) (x : ℤ) (w : Bool) : CTape :=
  fun i => if i = x then w else f i

private def fill (f : CTape) (l h : ℤ) (w : Bool) : CTape :=
  fun i => if l ≤ i ∧ i < h then w else f i

variable {p : ClockRun} {t : ℕ} {q q' : Fin 18} {x : ℤ} {f : CTape} {a w r : Bool}

private lemma At.toPos (h : p.At t q x f) {t' : ℕ} {x' : ℤ} {g : CTape}
    (ht : t = t') (hx : x = x') (hf : ∀ i, f i = g i) : p.At t' q x' g := by
  rw [← ht, ← hx, ← funext hf]
  exact h

private lemma At.step (h : p.At t q x f) (rule : p.T q a = some (w,r,q'))
    (read : f x = a) (lo : p.b-1 ≤ x) (hi : x ≤ p.b+p.n+1)
    (ok : q ≠ 10) (start : t = 0 ∨ q ≠ 3) :
    p.At (t+1) q' (if r then x+1 else x-1) (put f x w) := by
  have e : ctick p.T (p.z t) = some (q', (if r then x+1 else x-1), put f x w) := by
    rw [h.1]
    cases r <;> simp [ctick, read, rule, sub_eq_add_neg] <;> rfl
  have eq := p.next t _ e
  refine ⟨eq, ?_⟩
  intro i hi'
  by_cases he : i = t
  · subst i
    refine ⟨by rw [eq]; exact e, ?_⟩
    rw [h.1]
    exact ⟨lo, hi, ok, fun hn => start.resolve_left hn⟩
  exact h.2 i (by omega)

set_option maxHeartbeats 2000000 in
private lemma At.right (h : p.At t q x f) (rule : p.T q a = some (w,true,q))
    (k : ℕ) (read : ∀ i, x ≤ i → i < x+k → f i = a)
    (lo : p.b-1 ≤ x) (hi : x+k ≤ p.b+p.n+2)
    (ok : q ≠ 10) (start : q ≠ 3) :
    p.At (t+k) q (x+k) (fill f x (x+k) w) := by
  induction k with
  | zero =>
    apply h.toPos rfl (by omega)
    intro i
    simp [fill]
  | succ k ih =>
    have h₁ := ih (fun i l u => read i l (by omega)) (by omega)
    have h₂ := h₁.step rule (by simp [fill, read (x+k) (by omega) (by omega)])
      (by omega) (by omega) ok (.inr start)
    apply h₂.toPos (by omega) (by simp; omega)
    intro i
    simp only [put, fill]
    split_ifs <;> first | rfl | omega

set_option maxHeartbeats 2000000 in
private lemma At.left (h : p.At t q x f) (rule : p.T q a = some (w,false,q))
    (k : ℕ) (read : ∀ i, x-k < i → i ≤ x → f i = a)
    (lo : p.b-2 ≤ x-k) (hi : x ≤ p.b+p.n+1)
    (ok : q ≠ 10) (start : q ≠ 3) :
    p.At (t+k) q (x-k) (fill f (x-k+1) (x+1) w) := by
  induction k with
  | zero =>
    apply h.toPos rfl (by omega)
    intro i
    simp [fill]
  | succ k ih =>
    have h₁ := ih (fun i l u => read i (by omega) u) (by omega)
    have h₂ := h₁.step rule (by simp [fill, read (x-k) (by omega) (by omega)])
      (by omega) (by omega) ok (.inr start)
    apply h₂.toPos (by omega) (by simp; omega)
    intro i
    simp only [put, fill]
    split_ifs <;> first | rfl | omega

private structure Rules (p : ClockRun) (w r : Bool) : Prop where
  a1 : p.T 1 true = some (w,false,1)
  b1 : p.T 1 false = some (false,true,12)
  a12 : p.T 12 w = some (false,true,6)
  b12 : p.T 12 (!w) = some (!w,false,1)
  a6 : p.T 6 w = some (true,true,6)
  b6 : p.T 6 (!w) = some (!r,true,7)
  a7 : p.T 7 true = some (r,true,7)
  b7 : p.T 7 false = some (r,true,8)
  a8 : p.T 8 true = some (false,false,11)
  b8 : p.T 8 false = some (false,false,0)
  a11 : p.T 11 r = some (true,false,11)
  b11 : p.T 11 (!r) = some (!w,false,5)
  a5 : p.T 5 true = some (w,false,5)
  b5 : p.T 5 false = some (true,true,12)
  a0 : p.T 0 r = some (true,false,0)
  b0 : p.T 0 (!r) = some (true,false,10)

private def block (p : ClockRun) (f g : CTape) : CTape :=
  fun i => if p.b ≤ i ∧ i ≤ p.b+p.n then g i else f i

private def mid (p : ClockRun) (f : CTape) (j k s : ℕ) (r : Bool) : CTape :=
  p.block f (fun i =>
    if i < p.b+j then decide (i ≠ p.b+k) else
    if i = p.b+j then !r else if i ≤ p.b+j+s then r else true)

private def gate (p : ClockRun) (f : CTape) (j k s : ℕ) (w : Bool) : CTape :=
  p.block f (fun i =>
    if i < p.b+k then true else if i < p.b+j then w else
    if i = p.b+j then !w else decide (i ≠ p.b+j+s))

variable {j k s : ℕ}

private lemma At.L (h : p.At t q x f) (rule : p.T q a = some (w,false,q'))
    (read : f x = a) (lo : p.b-1 ≤ x) (hi : x ≤ p.b+p.n+1)
    (ok : q ≠ 10) (start : t = 0 ∨ q ≠ 3) :
    p.At (t+1) q' (x-1) (put f x w) :=
  h.step rule read lo hi ok start

private lemma At.R (h : p.At t q x f) (rule : p.T q a = some (w,true,q'))
    (read : f x = a) (lo : p.b-1 ≤ x) (hi : x ≤ p.b+p.n+1)
    (ok : q ≠ 10) (start : q ≠ 3) :
    p.At (t+1) q' (x+1) (put f x w) :=
  h.step rule read lo hi ok (.inr start)

set_option maxHeartbeats 2000000 in
private lemma forward (d : Rules p w r) (hk : k < j) (hs : 1 ≤ s) (hn : j+s ≤ p.n)
    (h : p.At t 12 (p.b+k) (p.gate f j k s w)) :
    p.At (t+(j-k+s+1)) 8 (p.b+j+s+1) (p.mid f j k s r) := by
  have h6 := h.R d.a12 (by
    simp only [gate, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (by decide)
  have h6' := h6.right d.a6 (j-k-1) (by
    intro i l u
    simp only [put, gate, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (by decide)
  have h7 := h6'.R d.b6 (by
    simp only [fill, put, gate, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (by decide)
  have h7' := h7.right d.a7 (s-1) (by
    intro i l u
    simp only [put, fill, gate, block]
    split_ifs <;> first | rfl | omega | exact decide_eq_true (by omega))
    (by omega) (by omega) (by decide) (by decide)
  have h8 := h7'.R d.b7 (by
    simp only [put, fill, gate, block]
    split_ifs <;> first | rfl | omega | exact decide_eq_false (by omega))
    (by omega) (by omega) (by decide) (by decide)
  apply h8.toPos (by omega) (by omega)
  intro i
  simp only [put, fill, gate, mid, block]
  split_ifs <;> first | rfl | omega | symm; exact decide_eq_true (by omega) | symm; exact decide_eq_false (by omega) | exact decide_eq_true (by omega)


set_option maxHeartbeats 2000000 in
private lemma backward (d : Rules p w r) (hk : k < j) (hs : 1 ≤ s) (hn : j+s < p.n)
    (h : p.At t 8 (p.b+j+s+1) (p.mid f j k s r)) :
    p.At (t+(s+(j-k)+2)) 12 (p.b+(↑(k+1 : ℕ) : ℤ)) (p.gate f j (k+1) (s+1) w) := by
  have h11 := h.L d.a8 (by
    simp only [mid, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (.inr (by decide))
  have h11' := h11.left d.a11 s (by
    intro i l u
    simp only [put, mid, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (by decide)
  have h5 := h11'.L d.b11 (by
    simp only [put, fill, mid, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (.inr (by decide))
  have h5' := h5.left d.a5 (j-k-1) (by
    intro i l u
    simp only [put, fill, mid, block]
    split_ifs <;> first | rfl | omega | exact decide_eq_true (by omega))
    (by omega) (by omega) (by decide) (by decide)
  have h12 := h5'.R d.b5 (by
    simp only [put, fill, mid, block]
    split_ifs <;> first | rfl | omega | exact decide_eq_false (by omega))
    (by omega) (by omega) (by decide) (by decide)
  apply h12.toPos (by omega) (by omega)
  intro i
  simp only [put, fill, gate, mid, block]
  split_ifs <;> first | rfl | omega | symm; exact decide_eq_true (by omega) | symm; exact decide_eq_false (by omega) | exact decide_eq_true (by omega)

set_option maxHeartbeats 2000000 in
private lemma wrap (d : Rules p w r) (hj : 2 ≤ j) (hs : 1 ≤ s) (hn : j+s ≤ p.n)
    (hl : f (p.b-1) = false)
    (h : p.At t 12 (p.b+j) (p.gate f j j s w)) :
    p.At (t+(j+2)) 12 (p.b+↑(0 : ℕ)) (p.gate f j 0 s w) := by
  have h1 := h.L d.b12 (by
    simp only [gate, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (.inr (by decide))
  have h1' := h1.left d.a1 j (by
    intro i l u
    simp only [put, gate, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (by decide)
  have h12 := h1'.R d.b1 (by
    rw [show p.b+j-1-(j:ℤ) = p.b-1 by omega]
    simp only [put, fill, gate, block, hl]
    split_ifs <;> first | rfl | omega)
    (by omega) (by omega) (by decide) (by decide)
  apply h12.toPos (by omega) (by omega)
  intro i
  simp only [put, fill, gate, block]
  split_ifs <;> first | rfl | omega | (rw [show i = p.b-1 by omega]; exact hl.symm)


private def initial (p : ClockRun) (f : CTape) (j u : ℕ) (c : Bool) : CTape :=
  p.block f (fun i => if i = p.b+j then c else decide (i ≠ p.b+u))

set_option maxHeartbeats 2000000 in
private lemma initGate {u : ℕ} {c : Bool} (d : Rules p w r)
    (a3 : p.T 3 true = some (false,false,4)) (a4 : p.T 4 c = some (!w,false,13))
    (a13 : p.T 13 true = some (w,false,13)) (b13 : p.T 13 false = some (w,false,1))
    (hu : u+1 < j) (hn : j < p.n) (hl : f (p.b-1) = false)
    (h : p.At 0 3 (p.b+j+1) (p.initial f j u c)) :
    p.At (j+3) 12 (p.b+↑(0 : ℕ)) (p.gate f j 0 1 w) := by
  have h4 := h.L a3 (by
    simp only [initial, block]
    split_ifs <;> first | omega | exact decide_eq_true (by omega))
    (by omega) (by omega) (by decide) (.inl rfl)
  have h13 := h4.L a4 (by
    simp only [put, initial, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (.inr (by decide))
  have h13' := h13.left a13 (j-u-1) (by
    intro i l v
    simp only [put, initial, block]
    split_ifs <;> first | omega | exact decide_eq_true (by omega))
    (by omega) (by omega) (by decide) (by decide)
  have h1 := h13'.L b13 (by
    simp only [put, fill, initial, block]
    split_ifs <;> first | rfl | omega | exact decide_eq_false (by omega))
    (by omega) (by omega) (by decide) (.inr (by decide))
  have h1' := h1.left d.a1 u (by
    intro i l v
    simp only [put, fill, initial, block]
    split_ifs <;> first | omega | exact decide_eq_true (by omega))
    (by omega) (by omega) (by decide) (by decide)
  have h12 := h1'.R d.b1 (by
    rw [show p.b+j+1-1-1-↑(j-u-1)-1-(u:ℤ) = p.b-1 by omega]
    simp only [put, fill, initial, block, hl]
    split_ifs <;> first | rfl | omega)
    (by omega) (by omega) (by decide) (by decide)
  apply h12.toPos (by omega) (by omega)
  intro i
  simp only [put, fill, initial, gate, block]
  split_ifs <;> first
    | rfl
    | omega
    | (symm; exact decide_eq_false (by omega))
    | (rw [show i = p.b-1 by omega]; exact hl.symm)
    | (rw [decide_eq_true (show i ≠ p.b+u by omega)]; symm; exact decide_eq_true (by omega))

set_option maxHeartbeats 2000000 in
private lemma finish (d : Rules p w r) (hk : k < j) (hs : 1 ≤ s) (hn : j+s = p.n)
    (hr : f (p.b+p.n+1) = false)
    (h : p.At t 8 (p.b+j+s+1) (p.mid f j k s r)) :
    p.At (t+s+2) 10 (p.b+j-1) (p.block f (fun i => decide (i ≠ p.b+k))) := by
  have h0 := h.L d.b8 (by
    rw [show p.b+j+s+1 = p.b+p.n+1 by omega]
    simp only [mid, block, hr]
    split_ifs <;> first | rfl | omega)
    (by omega) (by omega) (by decide) (.inr (by decide))
  have h0' := h0.left d.a0 s (by
    intro i l u
    simp only [put, mid, block]
    split_ifs <;> first | rfl | omega) (by omega) (by omega) (by decide) (by decide)
  have h10 := h0'.L d.b0 (by
    simp only [put, fill, mid, block]
    split_ifs <;> first | rfl | omega)
    (by omega) (by omega) (by decide) (.inr (by decide))
  apply h10.toPos (by omega) (by omega)
  intro i
  simp only [put, fill, mid, block]
  split_ifs <;> first
    | rfl
    | omega
    | (symm; exact decide_eq_true (by omega))
    | (rw [show i = p.b+p.n+1 by omega]; exact hr.symm)


private def v (j s : ℕ) := (s-1) % j

private def lap (j s : ℕ) :=
  2*s+2*(j-v j s)+3+(if v j s+1=j then 2*j+2 else 0)

private def time (j s : ℕ) := 2*j+5+∑ t ∈ Finset.Ico 1 s, lap j t

set_option maxHeartbeats 2000000 in
private lemma nextMid (d : Rules p w r) (hj : 2 ≤ j) (hs : 1 ≤ s) (hn : j+s < p.n)
    (hl : f (p.b-1) = false)
    (h : p.At (time j s) 8 (p.b+j+s+1) (p.mid f j (v j s) s r)) :
    p.At (time j (s+1)) 8 (p.b+j+↑(s+1 : ℕ)+1) (p.mid f j (v j (s+1)) (s+1) r) := by
  have hk : v j s < j := Nat.mod_lt _ (by omega)
  have hnext : v j (s+1) = (v j s + 1) % j := by
    unfold v
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hs, Nat.add_sub_cancel]
  have ht : time j (s+1) = time j s + lap j s := by
    unfold time
    rw [Finset.sum_Ico_succ_top hs, ← add_assoc]
  have h12 := backward d hk hs hn h
  rw [ht, hnext]
  unfold lap
  by_cases e : v j s+1 = j
  · rw [ite_eq_left e, e, Nat.mod_self]
    rw [e] at h12
    have hreset := wrap d hj (by omega) (by omega) hl h12
    have h8 := forward d (by omega) (by omega) (by omega) hreset
    exact h8.toPos (by omega) rfl (fun _ => rfl)
  · rw [ite_eq_right e, Nat.mod_eq_of_lt (show v j s+1 < j by omega)]
    have h8 := forward d (by omega) (by omega) (by omega) h12
    exact h8.toPos (by omega) rfl (fun _ => rfl)

set_option maxHeartbeats 2000000 in
private lemma allMid (d : Rules p w r) (hj : 2 ≤ j) (hn : j < p.n)
    (hl : f (p.b-1) = false)
    (base : p.At (j+3) 12 (p.b+↑(0 : ℕ)) (p.gate f j 0 1 w)) :
    ∀ s : ℕ, 1 ≤ s → s ≤ p.n-j →
      p.At (time j s) 8 (p.b+j+s+1) (p.mid f j (v j s) s r) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro _
    have h8 := forward d (by omega) (by omega) (by omega) base
    rw [show v j 1 = 0 by simp [v]]
    exact h8.toPos (by simp [time]; omega) rfl (fun _ => rfl)
  | succ s hs ih =>
    intro h
    exact nextMid d hj hs (by omega) hl (ih (by omega))


set_option maxHeartbeats 2000000 in
private lemma lastMark {n : ℕ} (hj : 2 ≤ j) (hn : j < n) (b : ℤ) (g : CTape) :
    (if b ≤ b+j-1 ∧ b+j-1 ≤ b+n then decide (b+j-1 ≠ b+↑((n-1) % j : ℕ))
     else g (b+j-1)) = false ↔ j ∣ n := by
  have hk := Nat.mod_lt (n-1) (show 0 < j by omega)
  have he : n % j = ((n-1) % j + 1) % j := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [ite_eq_left (show b ≤ b+j-1 ∧ b+j-1 ≤ b+n by omega),
    decide_eq_false_iff_not, not_not, Nat.dvd_iff_mod_eq_zero, he]
  by_cases h : (n-1) % j + 1 = j
  · rw [h, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show (n-1) % j + 1 < j by omega)]
    omega

end ClockRun

open ClockRun

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.TmAscendingTrialClock : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    ∀ (w r c : Bool),
    T 3 true = a false false 4 → T 4 c = a (!w) false 13 →
    T 13 true = a w false 13 → T 13 false = a w false 1 →
    T 1 true = a w false 1 → T 1 false = a false true 12 →
    T 12 w = a false true 6 → T 12 (!w) = a (!w) false 1 →
    T 6 w = a true true 6 → T 6 (!w) = a (!r) true 7 →
    T 7 true = a r true 7 → T 7 false = a r true 8 →
    T 8 true = a false false 11 → T 8 false = a false false 0 →
    T 11 r = a true false 11 → T 11 (!r) = a (!w) false 5 →
    T 5 true = a w false 5 → T 5 false = a true true 12 →
    T 0 r = a true false 0 → T 0 (!r) = a true false 10 →
    ∀ (b : ℤ) (f : ℤ → Bool) (n j u : ℕ),
    2 ≤ j → j < n → u+1 < j → f (b-1) = false → f (b+n+1) = false →
    let block := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let initial := block (fun i => if i = b+j then c else decide (i ≠ b+u))
    let v := fun s : ℕ => (s-1) % j
    let lap := fun s : ℕ =>
      2*s+2*(j-v s)+3+(if v s+1=j then 2*j+2 else 0)
    let time := fun s : ℕ => 2*j+5+∑ t ∈ Finset.Ico 1 s, lap t
    let middle := fun s : ℕ => block (fun i =>
      if i < b+j then decide (i ≠ b+v s) else
      if i = b+j then !r else if i ≤ b+j+s then r else true)
    let done := time (n-j)+(n-j)+2
    let finalTape := block (fun i => decide (i ≠ b+((n-1) % j:ℕ)))
    ∃ z : ℕ → Z, z 0 = (3,b+j+1,initial) ∧
      z done = (10,b+j-1,finalTape) ∧ (finalTape (b+j-1) = false ↔ j ∣ n) ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = (8,b+j+s+1,middle s)) ∧
      (∀ i < done, tick (z i) = some (z (i+1)) ∧
        b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧ (z i).1 ≠ 10 ∧
        (i ≠ 0 → (z i).1 ≠ 3))) := by
  intro T Z a tick w r c a3 a4 a13 b13 a1 b1 a12 b12 a6 b6 a7 b7 a8 b8 a11 b11 a5 b5 a0 b0
    b f n j u hj hn hu hl hr block initial v lap time middle done finalTape
  let z : ℕ → CCfg := Nat.rec (motive := fun _ => CCfg) (3,b+j+1,initial)
    (fun _ prev => (ctick T prev).getD prev)
  have nxt : ∀ i d, ctick T (z i) = some d → z (i+1) = d := by
    intro i d hd
    change (ctick T (z i)).getD (z i) = d
    rw [hd]
    rfl
  let p : ClockRun := ⟨T,z,nxt,b,n⟩
  have rules : p.Rules w r :=
    ⟨a1,b1,a12,b12,a6,b6,a7,b7,a8,b8,a11,b11,a5,b5,a0,b0⟩
  have start : p.At 0 3 (p.b+j+1) (p.initial f j u c) :=
    ⟨rfl, by intro i h; omega⟩
  have base := initGate rules a3 a4 a13 b13 hu hn hl start
  have trace := allMid rules hj hn hl base
  have last := trace (n-j) (by omega) (le_refl _)
  have hk : ClockRun.v j (n-j) < j := Nat.mod_lt _ (by omega)
  have hend := finish rules hk (by omega) (show j+(n-j) = n by omega) hr last
  have he : ClockRun.v j (n-j) = (n-1) % j := by
    unfold ClockRun.v
    rw [← Nat.add_mod_right (n-j-1) j, show n-j-1+j = n-1 by omega]
  rw [he] at hend
  exact ⟨z, rfl, hend.1, lastMark hj hn b f, fun s l u => (trace s l u).1, hend.2⟩
