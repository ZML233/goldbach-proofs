import Mathlib

namespace HoleSweep

abbrev Table := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
abbrev Z := Fin 18 × ℤ × (ℤ → Bool)
def act (w u : Bool) (s : Fin 18) := some (w,u,s)
def step (T : Table) (z : Z) :=
  (T z.1 (z.2.2 z.2.1)).map fun (w,u,s) =>
    (s,z.2.1 + (if u then 1 else -1 : ℤ),fun j => if j=z.2.1 then w else z.2.2 j)
def tape (x : ℤ) (f : ℤ → Bool) (m d i a : ℕ) (j : ℤ) :=
  if x ≤ j ∧ j ≤ x+m+d then
    decide (j ≠ x+m-1-i ∧ j ≠ x+m ∧ j ≠ x+m+1+a)
  else f j
def lastTape (x : ℤ) (f : ℤ → Bool) (m d a : ℕ) (j : ℤ) :=
  if x ≤ j ∧ j ≤ x+m+d then decide (j ≠ x+m ∧ j ≠ x+m+1+a) else f j
def u (d i a t : ℕ) := (a+d-(t-i) % d) % d
def cost (d a t : ℕ) := 2*(t+a)+6+(if a=0 then 2*d+2 else 0)
def time (d i a l : ℕ) := ∑ t ∈ Finset.Ico i l, cost d (u d i a t) t
def Path (T : Table) (x : ℤ) (n : ℕ) (s e : Z) (k : ℕ) (v : ℕ → Z) :=
  v 0=s ∧ v k=e ∧ ∀ t < k, step T (v t)=some (v (t+1)) ∧
    x-1 ≤ (v t).2.1 ∧ (v t).2.1 ≤ x+n+1
def Run (T : Table) (x : ℤ) (n : ℕ) (s e : Z) (k : ℕ) := ∃ v, Path T x n s e k v

variable {T : Table} {x : ℤ} {n : ℕ}

/-- Join traces while keeping every entry up to and including the seam. -/
theorem glue {s r e : Z} {k l : ℕ} {v : ℕ → Z}
    (h : Path T x n s r k v) (g : Run T x n r e l) :
    ∃ w, Path T x n s e (k+l) w ∧ ∀ j ≤ k, w j = v j := by
  obtain ⟨u, hu, he, hg⟩ := g
  let w : ℕ → Z := fun j => if j ≤ k then v j else u (j-k)
  have hpre (j : ℕ) (hj : j ≤ k) : w j = v j := ite_eq_left hj
  have hpost (j : ℕ) (hj : k ≤ j) : w j = u (j-k) := by
    rcases hj.eq_or_lt with rfl | hlt
    · rw [hpre _ le_rfl, Nat.sub_self, h.2.1, hu]
    · exact ite_eq_right (by omega)
  refine ⟨w, ⟨(hpre 0 (Nat.zero_le _)).trans h.1, ?_, ?_⟩, hpre⟩
  · rw [hpost _ (by omega), Nat.add_sub_cancel_left, he]
  · intro t ht
    rcases lt_or_ge t k with htk | hkt
    · rw [hpre _ htk.le, hpre _ htk]
      exact h.2.2 t htk
    · rw [hpost _ hkt, hpost _ (by omega), show t+1-k=t-k+1 by omega]
      exact hg (t-k) (by omega)

theorem Run.join {s r e : Z} {k l : ℕ} (h : Run T x n s r k) (g : Run T x n r e l) :
    Run T x n s e (k+l) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw, _⟩ := glue hv g
  exact ⟨w, hw⟩

theorem single {s r : Fin 18} {j p : ℤ} {f g : ℤ → Bool} {w b : Bool}
    (h : T s (f j) = act w b r)
    (hp : p = j + (if b then 1 else -1 : ℤ))
    (hg : ∀ z, (if z=j then w else f z) = g z)
    (hl : x-1 ≤ j) (hu : j ≤ x+n+1) :
    Run T x n (s,j,f) (r,p,g) 1 := by
  refine ⟨fun t => if t=0 then (s,j,f) else (r,p,g), rfl, rfl, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst t
  refine ⟨?_, hl, hu⟩
  change step T (s,j,f) = some (r,p,g)
  have he : (fun z => if z=j then w else f z) = g := funext hg
  simp [step, h, act, hp, he]

theorem R {s : Fin 18} {j p : ℤ} {f : ℤ → Bool} {k : ℕ}
    (h : T s true = act true true s) (hp : p = j + k)
    (hf : ∀ z : ℤ, j ≤ z → z < p → f z = true)
    (hl : x-1 ≤ j) (hu : p ≤ x+n+1) :
    Run T x n (s,j,f) (s,p,f) k := by
  refine ⟨fun t => (s,j+(t:ℤ),f), by simp, by simp [hp], ?_⟩
  intro t ht
  have hj : f (j+(t:ℤ)) = true := hf _ (by omega) (by omega)
  have he : (fun z => if z=j+(t:ℤ) then true else f z) = f := by
    funext z
    split
    · subst z
      exact hj.symm
    · rfl
  refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
  change step T (s,j+(t:ℤ),f) = some (s,j+((t+1:ℕ):ℤ),f)
  simp only [step, hj, h, act, Option.map_some, he]
  rw [show j+((t+1:ℕ):ℤ) = j+(t:ℤ)+1 by omega]
  rfl

theorem L {s : Fin 18} {j p : ℤ} {f : ℤ → Bool} {k : ℕ}
    (h : T s true = act true false s) (hp : p = j - k)
    (hf : ∀ z : ℤ, p < z → z ≤ j → f z = true)
    (hl : x-1 ≤ p) (hu : j ≤ x+n+1) :
    Run T x n (s,j,f) (s,p,f) k := by
  refine ⟨fun t => (s,j-(t:ℤ),f), by simp, by simp [hp], ?_⟩
  intro t ht
  have hj : f (j-(t:ℤ)) = true := hf _ (by omega) (by omega)
  have he : (fun z => if z=j-(t:ℤ) then true else f z) = f := by
    funext z
    split
    · subst z
      exact hj.symm
    · rfl
  refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
  change step T (s,j-(t:ℤ),f) = some (s,j-((t+1:ℕ):ℤ),f)
  simp only [step, hj, h, act, Option.map_some, he]
  rw [show j-((t+1:ℕ):ℤ) = j-(t:ℤ)+ -1 by omega]
  rfl

def jump (d a : ℕ) := if a=0 then d-1 else a-1
/-- Restore the left hole, then move it one step left or exit through state 0. -/
theorem leftPhase
    (h0f : T 0 false=act false true 10) (h0t : T 0 true=act true true 0)
    (h7f : T 7 false=act true false 8) (h7t : T 7 true=act true false 7)
    (h8f : T 8 false=act false true 0) (h8t : T 8 true=act false true 11)
    (h9t : T 9 true=act true false 7)
    (h11f : T 11 false=act false true 5) (h11t : T 11 true=act true true 11)
    (f : ℤ → Bool) (m d t a : ℕ) (ht : 0 < t) (htm : t < m) (ha : a < d) (hleft : f (x-1)=false) :
    if t+1=m then
      Run T x (m+d) (9,x+m-1,tape x f m d t a) (10,x+m+1,lastTape x f m d a) (2*m+2)
    else
      Run T x (m+d) (9,x+m-1,tape x f m d t a) (5,x+m+1,tape x f m d (t+1) a) (2*t+4) := by
  have start : tape x f m d t a (x+m-1) = true := by
    unfold tape
    rw [ite_eq_left (by omega)]
    exact decide_eq_true (by omega)
  have h9 : Run T x (m+d) (9,x+m-1,tape x f m d t a)
      (7,x+m-2,tape x f m d t a) 1 := by
    refine single (w := true) (b := false) (by rw [start]; exact h9t)
      (by simp; omega) ?_ (by omega) (by omega)
    intro z
    split
    · subst z; exact start.symm
    · rfl
  have h7 : Run T x (m+d) (7,x+m-2,tape x f m d t a)
      (7,x+m-1-t,tape x f m d t a) (t-1) := by
    refine L h7t (by omega) ?_ (by omega) (by omega)
    intro z hl hu
    unfold tape
    rw [ite_eq_left (by omega)]
    exact decide_eq_true (by omega)
  have fill : Run T x (m+d) (7,x+m-1-t,tape x f m d t a)
      (8,x+m-2-t,lastTape x f m d a) 1 := by
    refine single (w := true) (b := false) ?_ (by simp; omega) ?_ (by omega) (by omega)
    · have hz : tape x f m d t a (x+m-1-t) = false := by
        unfold tape
        rw [ite_eq_left (by omega)]
        exact decide_eq_false (by omega)
      rw [hz]; exact h7f
    · intro z
      by_cases hz : z = x+m-1-t
      · rw [ite_eq_left hz]
        unfold lastTape
        rw [ite_eq_left (by omega)]
        exact (decide_eq_true (by omega)).symm
      · simp [tape, lastTape, hz]
  have prior := (h9.join h7).join fill
  have center : lastTape x f m d a (x+m) = false := by
    unfold lastTape
    rw [ite_eq_left (by omega)]
    exact decide_eq_false (by omega)
  split
  next hlast =>
    have outside : lastTape x f m d a (x+m-2-t) = false := by
      unfold lastTape
      rw [ite_eq_right (by omega), show x+(m:ℤ)-2-t = x-1 by omega, hleft]
    have h8 : Run T x (m+d) (8,x+m-2-t,lastTape x f m d a)
        (0,x,lastTape x f m d a) 1 := by
      refine single (w := false) (b := true) (by rw [outside]; exact h8f)
        (by simp; omega) ?_ (by omega) (by omega)
      intro z
      split
      · subst z; exact outside.symm
      · rfl
    have h0 : Run T x (m+d) (0,x,lastTape x f m d a)
        (0,x+m,lastTape x f m d a) m := by
      refine R h0t rfl ?_ (by omega) (by omega)
      intro z hl hu
      unfold lastTape
      rw [ite_eq_left (by omega)]
      exact decide_eq_true (by omega)
    have stop : Run T x (m+d) (0,x+m,lastTape x f m d a)
        (10,x+m+1,lastTape x f m d a) 1 := by
      refine single (w := false) (b := true) (by rw [center]; exact h0f)
        rfl ?_ (by omega) (by omega)
      intro z
      split
      · subst z; exact center.symm
      · rfl
    have path := ((prior.join h8).join h0).join stop
    rwa [show 1+(t-1)+1+1+m+1 = 2*m+2 by omega] at path
  next hmore =>
    have h8 : Run T x (m+d) (8,x+m-2-t,lastTape x f m d a)
        (11,x+m-1-t,tape x f m d (t+1) a) 1 := by
      refine single (w := false) (b := true) ?_ (by simp; omega) ?_ (by omega) (by omega)
      · have hz : lastTape x f m d a (x+m-2-t) = true := by
          unfold lastTape
          rw [ite_eq_left (by omega)]
          exact decide_eq_true (by omega)
        rw [hz]; exact h8t
      · intro z
        by_cases hz : z = x+m-2-t
        · rw [ite_eq_left hz]
          unfold tape
          rw [ite_eq_left (by omega)]
          exact (decide_eq_false (by omega)).symm
        · have heq : x+(m:ℤ)-1-↑(t+1:ℕ) = x+m-2-t := by omega
          unfold tape lastTape
          rw [heq]
          simp [hz]
    have h11 : Run T x (m+d) (11,x+m-1-t,tape x f m d (t+1) a)
        (11,x+m,tape x f m d (t+1) a) (t+1) := by
      refine R h11t (by omega) ?_ (by omega) (by omega)
      intro z hl hu
      unfold tape
      rw [ite_eq_left (by omega)]
      exact decide_eq_true (by omega)
    have mid : tape x f m d (t+1) a (x+m) = false := by
      unfold tape
      rw [ite_eq_left (by omega)]
      exact decide_eq_false (by omega)
    have stop : Run T x (m+d) (11,x+m,tape x f m d (t+1) a)
        (5,x+m+1,tape x f m d (t+1) a) 1 := by
      refine single (w := false) (b := true) (by rw [mid]; exact h11f)
        rfl ?_ (by omega) (by omega)
      intro z
      split
      · subst z; exact mid.symm
      · rfl
    have path := ((prior.join h8).join h11).join stop
    rwa [show 1+(t-1)+1+1+(t+1)+1 = 2*t+4 by omega] at path

/-- Move the right hole left with a full return sweep when it reaches the divider. -/
theorem rightPhase
    (h1f : T 1 false=act false false 12) (h1t : T 1 true=act true true 1)
    (h5f : T 5 false=act true false 12) (h5t : T 5 true=act true true 5)
    (h6f : T 6 false=act false false 9) (h6t : T 6 true=act true false 6)
    (h12f : T 12 false=act false true 1) (h12t : T 12 true=act false false 6)
    (f : ℤ → Bool) (m d t a : ℕ) (htm : t < m) (ha : a < d) (hright : f (x+m+d+1)=false) :
    Run T x (m+d) (5,x+m+1,tape x f m d t a) (9,x+m-1,tape x f m d t (jump d a))
      (2*a+2+(if a=0 then 2*d+2 else 0)) := by
  let b := x + (m : ℤ)
  let full := fun z : ℤ => if x ≤ z ∧ z ≤ x+m+d then
    decide (z ≠ x+m-1-t ∧ z ≠ x+m) else f z
  have hfull (z : ℤ) (hl : b < z) (hu : z ≤ b+d) : full z = true := by
    have hi : x ≤ z ∧ z ≤ x+m+d := by omega
    simp only [full, ite_eq_left hi, decide_eq_true_eq]
    omega
  have hb : full b = false := by
    simp [full, b]
  have hh (i : ℕ) (hi : i < d) : tape x f m d t i (b+1+i) = false := by
    have h : x ≤ b+1+i ∧ b+1+i ≤ x+m+d := by omega
    unfold tape
    rw [ite_eq_left h]
    simp [b]
  have hgood (i : ℕ) (z : ℤ) (hne : z ≠ b+1+i) : tape x f m d t i z = full z := by
    have h : z ≠ x+m+1+i := hne
    simp [tape, full, h]
  have hscan : Run T x (m+d) (5,b+1,tape x f m d t a)
      (5,b+1+a,tape x f m d t a) a := by
    apply R h5t rfl _ (by omega) (by omega)
    intro z hl hu
    rw [hgood a z (by omega)]
    exact hfull z (by omega) (by omega)
  have hfill : Run T x (m+d) (5,b+1+a,tape x f m d t a) (12,b+a,full) 1 := by
    apply single (w := true) (b := false) _ (by simp; omega) _ (by omega) (by omega)
    · rw [hh a ha]
      exact h5f
    · intro z
      split
      · subst z
        exact (hfull _ (by omega) (by omega)).symm
      · exact hgood a z (by omega)
  have finish (j : ℕ) (hj : 0 < j) (hjd : j ≤ d) :
      Run T x (m+d) (12,b+j,full) (9,b-1,tape x f m d t (j-1)) (j+1) := by
    let g := tape x f m d t (j-1)
    have he : b+j = b+1+((j-1 : ℕ) : ℤ) := by omega
    have hcut : Run T x (m+d) (12,b+j,full) (6,b+j-1,g) 1 := by
      apply single (w := false) (b := false) _ (by simp; omega) _ (by omega) (by omega)
      · rw [hfull _ (by omega) (by omega)]
        exact h12t
      · intro z
        split
        · subst z
          rw [he]
          exact (hh (j-1) (by omega)).symm
        · exact (hgood (j-1) z (by omega)).symm
    have hreturn : Run T x (m+d) (6,b+j-1,g) (6,b,g) (j-1) := by
      apply L h6t (by omega) _ (by omega) (by omega)
      intro z hl hu
      unfold g
      rw [hgood _ _ (by omega)]
      exact hfull z hl (by omega)
    have hg : g b = false := (hgood (j-1) b (by omega)).trans hb
    have hstop : Run T x (m+d) (6,b,g) (9,b-1,g) 1 := by
      apply single (w := false) (b := false) _ (by simp; omega) _ (by omega) (by omega)
      · rw [hg]
        exact h6f
      · intro z
        split
        · subst z
          exact hg.symm
        · rfl
    rw [show j+1 = 1+(j-1)+1 by omega]
    exact (hcut.join hreturn).join hstop
  by_cases ha0 : a = 0
  · subst a
    have hstart : Run T x (m+d) (12,b+((0 : ℕ) : ℤ),full) (1,b+1,full) 1 := by
      apply single (w := false) (b := true) _ (by simp) _ (by omega) (by omega)
      · simp only [Nat.cast_zero, add_zero, hb]
        exact h12f
      · intro z
        simp only [Nat.cast_zero, add_zero]
        split
        · subst z
          exact hb.symm
        · rfl
    have hwalk : Run T x (m+d) (1,b+1,full) (1,b+d+1,full) d := by
      apply R h1t (by omega) _ (by omega) (by omega)
      intro z hl hu
      exact hfull z (by omega) (by omega)
    have hbdy : full (b+d+1) = false := by
      unfold full
      rw [ite_eq_right (by omega)]
      exact hright
    have hturn : Run T x (m+d) (1,b+d+1,full) (12,b+d,full) 1 := by
      apply single (w := false) (b := false) _ (by simp) _ (by omega) (by omega)
      · rw [hbdy]
        exact h1f
      · intro z
        split
        · subst z
          exact hbdy.symm
        · rfl
    have h := ((((hscan.join hfill).join hstart).join hwalk).join hturn).join
      (finish d (by omega) le_rfl)
    rw [show jump d 0 = d-1 by simp [jump],
      ite_eq_left (rfl : (0 : ℕ) = 0),
      show 2*0+2+(2*d+2) = 0+1+1+d+1+(d+1) by omega]
    exact h
  · have h := (hscan.join hfill).join (finish a (by omega) ha.le)
    simp only [jump, ite_eq_right ha0]
    convert h using 1; omega


theorem u_succ {d i a t : ℕ} (ha : a < d) (hi : i ≤ t) :
    u d i a (t+1) = jump d (u d i a t) := by
  have cut (b : ℕ) (hb : b < d) :
      (a+d-b) % d = if b ≤ a then a-b else a+d-b := by
    split
    · rw [show a+d-b = a-b+d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hd : 0 < d := by omega
  have hr := Nat.mod_lt (t-i) hd
  have hn : (t+1-i) % d = if (t-i) % d + 1 = d then 0 else (t-i) % d + 1 := by
    rw [show t+1-i=t-i+1 by omega, ← Nat.mod_add_mod]
    split
    · rename_i h
      rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold u jump
  rw [cut _ (Nat.mod_lt _ hd), cut _ hr, hn]
  split_ifs <;> omega

theorem time_succ {d i a t : ℕ} (hi : i ≤ t) :
    time d i a (t+1) = time d i a t + cost d (u d i a t) t := by
  unfold time
  rw [Finset.sum_Ico_succ_top hi]

theorem time_mono {d i a t l : ℕ} (ht : t ≤ l) :
    time d i a t ≤ time d i a l := by
  unfold time
  apply Finset.sum_le_sum_of_subset
  exact Finset.Ico_subset_Ico_right ht

/-- A single trace witnesses every prescribed checkpoint up to the chosen round. -/
theorem checkpoints {i m a d : ℕ} (_him : i < m) (J : ℕ → Z)
    (h : ∀ t, i ≤ t → t + 1 < m →
       Run T x n (J t) (J (t+1)) (cost d (u d i a t) t)) :
    ∀ l, i ≤ l → l < m →
      ∃ v, Path T x n (J i) (J l) (time d i a l) v ∧
        ∀ t, i ≤ t → t ≤ l → v (time d i a t) = J t := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => J i, ?_, ?_⟩
    · simp [Path, time]
    · intro t ht ht'
      rw [le_antisymm ht ht']
  | succ l hl ih =>
    intro hm
    obtain ⟨v,hv,hv'⟩ := ih (by omega)
    obtain ⟨w,hw,hw'⟩ := glue hv (h l hl hm)
    rw [time_succ hl]
    refine ⟨w, hw, ?_⟩
    intro t ht htl
    rcases eq_or_lt_of_le htl with e | hlt
    · rw [e,time_succ hl]
      exact hw.2.1
    · have htle : t ≤ l := by omega
      rw [hw' _ (time_mono htle)]
      exact hv' t ht htle

end HoleSweep

open HoleSweep

theorem Conjectures.Goldbach.TmCoupledHoleSweep : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let act := fun (w u : Bool) (s : Fin 18) => some (w,u,s)
    let step := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,u,s) =>
        (s,z.2.1 + (if u then 1 else -1 : ℤ),fun j => if j=z.2.1 then w else z.2.2 j)
    let tape := fun (x : ℤ) (f : ℤ → Bool) (m d i a : ℕ) (j : ℤ) =>
      if x ≤ j ∧ j ≤ x+m+d then
        decide (j ≠ x+m-1-i ∧ j ≠ x+m ∧ j ≠ x+m+1+a)
      else f j
    let endTape := fun (x : ℤ) (f : ℤ → Bool) (m d a : ℕ) (j : ℤ) =>
      if x ≤ j ∧ j ≤ x+m+d then decide (j ≠ x+m ∧ j ≠ x+m+1+a) else f j
    let u := fun (d i a t : ℕ) => (a+d-(t-i) % d) % d
    let time := fun (d i a l : ℕ) => ∑ t ∈ Finset.Ico i l,
      (2*(t+u d i a t)+6+(if u d i a t=0 then 2*d+2 else 0))
    let path := fun (x : ℤ) (n : ℕ) (s e : Z) (k : ℕ) (v : ℕ → Z) =>
      v 0=s ∧ v k=e ∧ ∀ t < k, step (v t)=some (v (t+1)) ∧
        x-1 ≤ (v t).2.1 ∧ (v t).2.1 ≤ x+n+1
    T 0 false=act false true 10 → T 0 true=act true true 0 →
    T 1 false=act false false 12 → T 1 true=act true true 1 →
    T 5 false=act true false 12 → T 5 true=act true true 5 →
    T 6 false=act false false 9 → T 6 true=act true false 6 →
    T 7 false=act true false 8 → T 7 true=act true false 7 →
    T 8 false=act false true 0 → T 8 true=act false true 11 →
    T 9 true=act true false 7 →
    T 11 false=act false true 5 → T 11 true=act true true 11 →
    T 12 false=act false true 1 → T 12 true=act false false 6 →
    ∀ (x : ℤ) (f : ℤ → Bool) (m d i a : ℕ),
    0 < i → i < m → a < d → f (x-1)=false → f (x+m+d+1)=false →
    let atJ := fun (t : ℕ) => ((9 : Fin 18),x+m-1,tape x f m d t (u d i a t))
    let dst : Z := (10,x+m+1,endTape x f m d (u d i a (m-1)))
    ∃ v : ℕ → Z,
      path x (m+d) (atJ i) dst (time d i a (m-1)+2*m+2) v ∧
      ∀ t, i ≤ t → t < m → v (time d i a t)=atJ t) := by

  intro T
  dsimp only
  intro h0f h0t h1f h1t h5f h5t h6f h6t h7f h7t h8f h8t h9t h11f h11t h12f h12t
    x f m d i a hi him ha hleft hright
  let J := fun t : ℕ => ((9 : Fin 18), x+m-1, tape x f m d t (u d i a t))
  let dst : Z := (10,x+m+1,lastTape x f m d (u d i a (m-1)))
  have hu (t : ℕ) : u d i a t < d := Nat.mod_lt _ (by omega)
  have phase (t : ℕ) (ht : i ≤ t) (htm : t < m) :=
    leftPhase h0f h0t h7f h7t h8f h8t h9t h11f h11t f m d t (u d i a t)
      (by omega) htm (hu t) hleft
  have hcycle (t : ℕ) (ht : i ≤ t) (htm : t + 1 < m) :
      Run T x (m+d) (J t) (J (t+1)) (cost d (u d i a t) t) := by
    have hl := phase t ht (by omega)
    rw [ite_eq_right (ne_of_lt htm)] at hl
    have hr := rightPhase h1f h1t h5f h5t h6f h6t h12f h12t f m d (t+1)
      (u d i a t) htm (hu t) hright
    have h := hl.join hr
    dsimp only [J, cost]
    rw [u_succ ha ht]
    convert h using 1
    omega
  obtain ⟨v, hv, hs⟩ := checkpoints him J hcycle (m-1) (by omega) (by omega)
  have he : Run T x (m+d) (J (m-1)) dst (2*m+2) := by
    have h := phase (m-1) (by omega) (by omega)
    rw [ite_eq_left (show m-1+1=m by omega)] at h
    exact h
  obtain ⟨w, hw, hw'⟩ := glue hv he
  change ∃ v, Path T x (m+d) (J i) dst (time d i a (m-1)+2*m+2) v ∧
      ∀ t, i ≤ t → t < m → v (time d i a t) = J t
  rw [Nat.add_assoc]
  refine ⟨w, hw, ?_⟩
  intro t ht htm
  have htle : t ≤ m-1 := by omega
  exact (hw' _ (time_mono htle)).trans (hs t ht htle)
