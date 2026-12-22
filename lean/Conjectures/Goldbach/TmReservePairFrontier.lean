import Mathlib

/- The greatest proper divisor argument follows alkaid910's
   TmShiftedTrialCore.Descent. We use the stated single-round contract
   without assuming the behavior of any other transitions. Every
   concatenation preserves the entire tape, the bounds on visited cells
   and the exact elapsed step count. -/

section
namespace TR
abbrev Q := Fin 18
abbrev Tape := ℤ → Bool
abbrev Table := Q → Bool → Option (Bool × Bool × Q)
abbrev Z := Q × ℤ × Tape
def a (w h : Bool) (s : Q) := some (w,h,s)
structure Rules (T : Table) (r x : Bool) : Prop where
  r0t : T 0 r = a true true 0
  r0f : T 0 (!r) = a false true 10
  r1f : T 1 false = a false false 5
  r1t : T 1 true = a true true 1
  r2f : T 2 false = a false true 14
  r3t : T 3 true = a false true 2
  r4f : T 4 false = none
  r4t : T 4 true = a true true 1
  r5f : T 5 false = a true true 5
  r5t : T 5 true = a true false 12
  r6f : T 6 false = a (!r) false 7
  r6t : T 6 true = a false false 6
  r7f : T 7 false = a r false 8
  r7t : T 7 true = a r false 7
  r8f : T 8 false = a false true 0
  r8t : T 8 true = a false true 11
  r10f : T 10 false = a false true 13
  r10t : T 10 true = a x true 3
  r11t : T 11 r = a true true 11
  r11f : T 11 (!r) = a false true 5
  r12f : T 12 false = a false true 1
  r12t : T 12 true = a true false 6
  r13f : T 13 false = a true true 13
  r13t : T 13 true = a true true 4
  r14t : T 14 true = a false true 13
def tick (T : Table) (z : Z) :=
      (T z.1 (z.2.2 z.2.1)).map fun (w,h,s) =>
        (s,z.2.1 + (if h then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
def inside (s : Q) (u : Bool) :=
      s ∈ ([0,1,5,6,7,8,10,11,12,13] : List (Fin 18)) ∨
      ((s = 3 ∨ s = 4 ∨ s = 14) ∧ u = true) ∨ (s = 2 ∧ u = false)
def seg (T : Table) (l h : ℤ) (c e : Z) (k : ℕ) :=
      ∃ z : ℕ → Z, z 0 = c ∧ z k = e ∧ ∀ j < k,
        let v := z j
        tick T v = some (z (j+1)) ∧ l ≤ v.2.1 ∧ v.2.1 ≤ h ∧
          inside v.1 (v.2.2 v.2.1)
def u (d t : ℕ) := d - 1 - t % d
def cost (n d : ℕ) :=
      let m := n - 1 - d
      (∑ t ∈ Finset.range m, (2 * (u d t + t) + 7 +
        (if u d t = 0 then d+4 else 0))) + u d m + 2*m + 6
def before (b : ℤ) (f : Tape) (n d : ℕ) (i : ℤ) :=
  let y := b + ((n-1-d:ℕ):ℤ)
  if b-1 ≤ i ∧ i ≤ b+n then decide (i ≠ y-1 ∧ i ≠ y) else f i
def after (b : ℤ) (f : Tape) (n d : ℕ) (i : ℤ) :=
  let y := b + ((n-1-d:ℕ):ℤ)
  if b-1 ≤ i ∧ i ≤ b+n then decide (i < y ∨ y + (u d (n-1-d) : ℤ) < i) else f i
def start (b : ℤ) (f : Tape) (n d : ℕ) : Z := (12,b+n-1,before b f n d)
def stop (b : ℤ) (f : Tape) (n d : ℕ) : Z := (10,b+((n-1-d:ℕ):ℤ)+1,after b f n d)
def Round (T : Table) := ∀ (b : ℤ) (f : Tape) (n d : ℕ), 1 ≤ d → d < n →
    f (b-2) = false → f (b+n+1) = false →
    seg T (b-2) (b+n+1) (start b f n d) (stop b f n d) (cost n d)
def dv (n : ℕ) := n / n.minFac
def time (n : ℕ) :=
      let d := dv n
      n+3 + (∑ j ∈ Finset.Ico d n, cost n j) +
        (∑ j ∈ Finset.Ico (d+1) n, (j+3)) + 2 + (if d = 1 then 1 else 0)
def hole (x : Bool) (b : ℤ) (n : ℕ) (i : ℤ) :=
      let y := b + (n : ℤ) - 1 - (dv n : ℤ)
      i = y ∨ i = y+2 ∨ (i = y+1 ∧ x = false)
instance (x : Bool) (b : ℤ) (n : ℕ) (i : ℤ) : Decidable (hole x b n i) := by unfold hole;infer_instance
def out (x : Bool) (b : ℤ) (n : ℕ) (f : Tape) (i : ℤ) :=
      if b-1 ≤ i ∧ i ≤ b+n then decide (¬ hole x b n i) else f i
def port (x : Bool) (b : ℤ) (n : ℕ) (f : Tape) : Z :=
      if n.Prime then (14,b+n+2,out x b n f)
      else (2,b+n+2-(dv n : ℤ),out x b n f)
def Law (T : Table) (x : Bool) := ∀ (b : ℤ) (n : ℕ) (f : Tape), 2 ≤ n →
      f (b-2) = false → f (b-1) = false → f (b+n+1) = false →
      (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      seg T (b-2) (b+n+1) (14,b,f) (port x b n f) (time n)
end TR
end

section
namespace TR
variable {T : Table} {l h : ℤ} {c d e : Z} {m n : ℕ}

def write (f : Tape) (i : ℤ) (w : Bool) : Tape := fun j => if j = i then w else f j
lemma seg.refl (T : Table) (l h : ℤ) (c : Z) : seg T l h c c 0 :=
  ⟨fun _ => c,rfl,rfl,by intro j hj;omega⟩

lemma seg.trans (s : seg T l h c d m) (t : seg T l h d e n) : seg T l h c e (m+n) := by
  obtain ⟨z,hz,hm,hz'⟩ := s
  obtain ⟨y,hy,hn,hy'⟩ := t
  let w : ℕ → Z := fun i => if i < m then z i else y (i-m)
  have left {i : ℕ} (hi : i ≤ m) : w i = z i := by
    rcases hi.eq_or_lt with rfl|hi
    · simp [w,hy,hm]
    exact ite_eq_left hi
  have right {i : ℕ} (hi : m ≤ i) : w i = y (i-m) := ite_eq_right (not_lt.mpr hi)
  refine ⟨w,(left (Nat.zero_le _)).trans hz,?_,?_⟩
  · rw [right (by omega),Nat.add_sub_cancel_left,hn]
  intro j hj
  by_cases h : j < m
  · rw [left h.le,left (by omega)]
    exact hz' j h
  rw [right (by omega),right (by omega),show j+1-m = j-m+1 by omega]
  exact hy' _ (by omega)

lemma seg.widen {l' h' : ℤ} (s : seg T l h c e n) (hl : l' ≤ l) (hh : h ≤ h') :
    seg T l' h' c e n := by
  obtain ⟨z,hz,hm,hz'⟩ := s
  refine ⟨z,hz,hm,fun j hj => ?_⟩
  obtain ⟨a,b,c,d⟩ := hz' j hj
  exact ⟨a,hl.trans b,c.trans hh,d⟩

lemma step {q s : Q} {u w dir : Bool} {f : Tape} {i : ℤ}
    (r : T q u = a w dir s) (read : f i = u) (lo : l ≤ i) (hi : i ≤ h) (ins : inside q u) :
    seg T l h (q,i,f) (s,i + (if dir then 1 else -1 : ℤ),write f i w) 1 := by
  refine ⟨fun j => if j = 0 then (q,i,f) else (s,i + (if dir then 1 else -1 : ℤ),write f i w),
    rfl,rfl,?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨by simp [tick,read,r,a]; rfl,lo,hi,by change inside q (f i); rw [read]; exact ins⟩

lemma write_same {i : ℤ} {w : Bool} {f : Tape} (hh : f i = w) : write f i w = f := by
  ext j
  by_cases h : j = i <;> simp [write,h,hh]
end TR
end

section
namespace TR

private lemma u_zero {n d : ℕ} (hd : 1 ≤ d) (hlt : d < n) :
    u d (n-1-d) = 0 ↔ d ∣ n := by
  let m := n-1-d
  have he : n = d*(m/d+1) + (m % d+1) := by
    have := Nat.mod_add_div m d
    rw [Nat.mul_add, Nat.mul_one]
    unfold m at *
    omega
  have ht : d ∣ n ↔ d ∣ m % d+1 := by
    conv_lhs => rw [he]
    exact Nat.dvd_add_right (dvd_mul_right _ _)
  rw [ht]
  change d - 1 - m % d = 0 ↔ _
  have hu := Nat.mod_lt m (by omega : 0 < d)
  constructor
  · intro h
    rw [show m % d+1=d by omega]
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < m % d+1) h
    omega

-- The largest-proper-divisor argument follows ShiftTrial.factors in
-- Conjectures.Goldbach.TmShiftedTrialCore.Descent, including n = 2 here.
lemma factors {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ dv n ∧ dv n < n ∧ (dv n = 1 ↔ n.Prime) ∧
    ∀ d : ℕ, dv n ≤ d → d < n → (u d (n-1-d) = 0 ↔ d = dv n) := by
  have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have h1 : 1 ≤ dv n := (Nat.le_div_iff_mul_le (by omega : 0 < n.minFac)).2
    (by rw [one_mul]; exact Nat.minFac_le (by omega))
  have ht : dv n * 2 ≤ n := (Nat.mul_le_mul_left (dv n) h2).trans_eq
    (Nat.div_mul_cancel (Nat.minFac_dvd n))
  have hm : ∀ d, dv n < d → d < n → ¬ d ∣ n := by
    intro d hd hd' hdv
    have hk : 2 ≤ n/d := by
      have he := Nat.div_mul_cancel hdv
      by_contra h
      have hle := Nat.mul_le_mul_right d (show n/d ≤ 1 by omega)
      omega
    have hmn := Nat.minFac_le_of_dvd hk (Nat.div_dvd_of_dvd hdv)
    have hh := Nat.div_le_div_left (a:=n) hmn (by omega)
    rw [Nat.div_div_self hdv (by omega)] at hh
    exact hd.not_ge hh
  refine ⟨h1,by omega,⟨?_,?_⟩,?_⟩
  · intro he
    exact Nat.prime_def_lt'.mpr ⟨hn,fun d hd hd' => hm d (by omega) hd'⟩
  · intro hp
    unfold dv
    rw [hp.minFac_eq,Nat.div_self (by omega)]
  · intro d hd hlt
    rw [u_zero (by omega) hlt]
    constructor
    · intro h
      by_contra he
      exact hm d (by omega) hlt h
    · rintro rfl
      exact Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
end TR
end

section
namespace TR
open Finset
variable {T : Table} {r x : Bool}

def tailTime (n d : ℕ) :=
    (∑ j ∈ Ico (dv n) (d+1), cost n j) +
    (∑ j ∈ Ico (dv n + 1) (d+1), (j+3)) + 2 + (if dv n = 1 then 1 else 0)

theorem law (hround : Round T)
    (hentry : ∀ (b : ℤ) (n : ℕ) (f : Tape), 2 ≤ n → f (b-1) = false →
      f (b+n+1) = false → (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      seg T (b-2) (b+n+1) (14,b,f) (start b f n (n-1)) (n+3))
    (hmiss : ∀ (b : ℤ) (f : Tape) (n d : ℕ), 2 ≤ d → d < n → f (b+n+1) = false →
      u d (n-1-d) ≠ 0 →
      seg T (b-2) (b+n+1) (stop b f n d) (start b f n (d-1)) (d+3))
    (hhit : ∀ (b : ℤ) (f : Tape) (n : ℕ), 2 ≤ n → f (b+n+1) = false →
      seg T (b-2) (b+n+1) (stop b f n (dv n)) (port x b n f)
        (2 + if dv n = 1 then 1 else 0)) : Law T x := by
  intro b n f hn h₀ h₁ h₂ h₃
  obtain ⟨hd,hdn,_,hf⟩ := factors hn
  have loop (d : ℕ) (hlo : dv n ≤ d) (hhi : d < n) :
      seg T (b-2) (b+n+1) (start b f n d) (port x b n f) (tailTime n d) := by
    induction d, hlo using Nat.le_induction with
    | base =>
      have h := (hround b f n (dv n) hd hdn h₀ h₂).trans (hhit b f n hn h₂)
      simpa [tailTime,add_assoc] using h
    | succ d hd' ih =>
      have hu : u (d+1) (n-1-(d+1)) ≠ 0 :=
        fun h => (by omega : d+1 ≠ dv n) ((hf _ (by omega) hhi).mp h)
      have h := ((hround b f n (d+1) (by omega) hhi h₀ h₂).trans
        (hmiss b f n (d+1) (by omega) hhi h₂ hu)).trans (ih (by omega))
      have tm : tailTime n (d+1) = cost n (d+1) + (d+1+3) + tailTime n d := by
        unfold tailTime
        rw [sum_Ico_succ_top (by omega : dv n ≤ d+1),
          sum_Ico_succ_top (by omega : dv n+1 ≤ d+1)]
        omega
      rw [tm]
      exact h
  have h := (hentry b n f hn h₁ h₂ h₃).trans (loop (n-1) (by omega) (by omega))
  simpa only [time,tailTime,Nat.sub_add_cancel (by omega : 1 ≤ n),add_assoc] using h
end TR
end

section
namespace TR
lemma hit {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape)
    (n : ℕ) (hn : 2 ≤ n) (hf : f (b+n+1) = false) :
    seg T (b-2) (b+n+1) (stop b f n (dv n)) (port x b n f)
      (2 + if dv n = 1 then 1 else 0) := by
  obtain ⟨hd,hn',he,hu⟩ := factors hn
  have hu := (hu (dv n) le_rfl hn').mpr rfl
  let y := b + ((n-1-dv n : ℕ) : ℤ)
  have hy : b + (n : ℤ) - 1 - (dv n : ℤ) = y := by unfold y; omega
  have ha (i : ℤ) (hi : y < i) (hi' : i ≤ b+n) :
      after b f n (dv n) i = true := by
    have hb : b-1 ≤ i ∧ i ≤ b+n := by omega
    simp only [after,hu,Nat.cast_zero,add_zero,ite_eq_left hb,decide_eq_true_eq]
    exact .inr hi
  let mid := write (after b f n (dv n)) (y+1) x
  have hab : mid (y+2) = true := by
    unfold mid
    rw [write,ite_eq_right (show y+2 ≠ y+1 by omega)]
    exact ha _ (by omega) (by omega)
  have hw : write mid (y+2) false = out x b n f := by
    funext i
    simp only [mid,write,out,hole,after,hu,Nat.cast_zero,add_zero,hy]
    change (if i = y+2 then false else if i = y+1 then x else
      if b-1 ≤ i ∧ i ≤ b+n then decide (i < y ∨ y < i) else f i) =
        if b-1 ≤ i ∧ i ≤ b+n then decide (¬ (i = y ∨ i = y+2 ∨ i = y+1 ∧ x = false)) else f i
    split_ifs <;> cases x <;> simp <;> omega
  have s₁ : seg T (b-2) (b+n+1) (stop b f n (dv n)) (3,y+2,mid) 1 := by
    have h := step R.r10t (ha (y+1) (by omega) (by omega))
      (show b-2 ≤ y+1 by omega) (show y+1 ≤ b+n+1 by omega) (by unfold inside; decide)
    rw [ite_eq_left (show true = true from rfl), show y+1+1 = y+2 by omega] at h
    exact h
  have s₂ : seg T (b-2) (b+n+1) (3,y+2,mid) (2,y+3,out x b n f) 1 := by
    rw [← hw, show y+3=y+2+1 by omega]
    exact step R.r3t hab (show b-2 ≤ y+2 by omega) (show y+2 ≤ b+n+1 by omega) (by unfold inside; decide)
  refine (s₁.trans s₂).trans ?_
  unfold port
  by_cases hd1 : dv n = 1
  · rw [ite_eq_left (he.mp hd1),ite_eq_left hd1,show y+3=b+n+1 by omega]
    have hro : out x b n f (b+n+1) = false := by simp [out,hf]
    rw [show b+(n:ℤ)+2 = b+n+1+1 by omega]
    have h := step R.r2f hro (show b-2 ≤ b+n+1 by omega) le_rfl (by unfold inside; decide)
    rw [write_same hro] at h
    exact h
  · rw [ite_eq_right (mt he.mpr hd1),ite_eq_right hd1,show b+n+2-(dv n:ℤ) = y+3 by omega]
    exact seg.refl _ _ _ _
end TR
end

section
namespace TR
namespace Fill

def pre (g : Tape) (c : ℤ) (k t : ℕ) (i : ℤ) :=
  if c + t ≤ i ∧ i < c + k then false else g i

lemma scan13 {T : Table} {r x : Bool} (R : Rules T r x) (l h c : ℤ) (g : Tape) (k : ℕ)
    (hl : l ≤ c) (hh : c + k ≤ h) (hg : ∀ i, c ≤ i → i < c + k → g i = true) :
    seg T l h (13,c,pre g c k 0) (13,c+k,g) k := by
  refine ⟨fun t => (13,c+t,pre g c k t),by simp,?_,?_⟩
  · have he : pre g c k k = g := by
      funext i
      unfold pre;split <;> first | rfl | omega
    simp only [he]
  intro t ht
  have hc : pre g c k t (c+t) = false := by
    rw [pre,ite_eq_left ⟨le_rfl,by omega⟩]
  have he : (fun i => if i = c + (t:ℤ) then true else pre g c k t i) = pre g c k (t+1) := by
    funext i
    unfold pre
    split_ifs <;> first | rfl | omega | exact (hg _ (by omega) (by omega)).symm
  refine ⟨?_,by dsimp;omega,by dsimp;omega,?_⟩
  · simp only [tick,hc,R.r13f,a,Option.map_some,ite_true]
    rw [he,show c+(t:ℤ)+1 = c+((t+1:ℕ):ℤ) by omega]
  change inside 13 (pre g c k t (c+t))
  rw [hc]
  unfold inside;decide

lemma scan1 {T : Table} {r x : Bool} (R : Rules T r x) (l h c : ℤ) (g : Tape) (k : ℕ)
    (hl : l ≤ c) (hh : c + k ≤ h) (hg : ∀ i, c ≤ i → i < c + k → g i = true) :
    seg T l h (1,c,g) (1,c+k,g) k := by
  refine ⟨fun t => (1,c+t,g),by simp,rfl,?_⟩
  intro t ht
  have hc := hg (c+t) (by omega) (by omega)
  have he : (fun i => if i = c + (t:ℤ) then true else g i) = g := by
    funext i
    split
    · rename_i h;rw [h,hc]
    rfl
  refine ⟨?_,by dsimp;omega,by dsimp;omega,?_⟩
  · simp only [tick,hc,R.r1t,a,Option.map_some,ite_true]
    rw [he,show c+(t:ℤ)+1 = c+((t+1:ℕ):ℤ) by omega]
  change inside 1 (g (c+t))
  rw [hc]
  unfold inside;decide
end Fill
end TR
end

section
namespace TR
namespace Fill

lemma run {T : Table} {r x : Bool} (R : Rules T r x) (l h c : ℤ) (g : Tape) (k m : ℕ)
    (hl : l ≤ c) (he : c+k+1+1+m = h)
    (hg : ∀ i, c ≤ i → i < h → g i = true) (hh : g h = false) :
    seg T l h (13,c,pre g c k 0) (12,h-2,g) (k+1+1+m+1+1) := by
  have s := scan13 R l h c g k hl (by omega) (fun i hi hi' => hg i hi (by omega))
  have ht := hg (c+k) (by omega) (by omega)
  have s := s.trans (step R.r13t ht (by omega) (by omega) (by unfold inside;decide))
  simp only [ite_true,write_same ht] at s
  have ht := hg (c+k+1) (by omega) (by omega)
  have s := s.trans (step R.r4t ht (by omega) (by omega) (by unfold inside;decide))
  simp only [ite_true,write_same ht] at s
  have s := s.trans (scan1 R l h (c+k+1+1) g m (by omega) he.le
    (fun i hi hi' => hg i (by omega) (by omega)))
  rw [he] at s
  have s := s.trans (step R.r1f hh (by omega) (by omega) (by unfold inside;decide))
  simp only [Bool.false_eq_true,ite_false,write_same hh] at s
  have ht := hg (h + -1) (by omega) (by omega)
  have s := s.trans (step R.r5t ht (by omega) (by omega) (by unfold inside;decide))
  simp only [Bool.false_eq_true,ite_false,write_same ht] at s
  exact (show h + -1 + -1 = h-2 by omega) ▸
    (show seg T l h (13,c,pre g c k 0) (12,h + -1 + -1,g) (k+1+1+m+1+1) from s)

lemma true_before (b : ℤ) (f : Tape) (n d : ℕ) (i : ℤ)
    (hi : b + ((n-1-d:ℕ):ℤ) < i) (hh : i < b+n+1) : before b f n d i = true := by
  unfold before
  rw [ite_eq_left (by omega : b-1 ≤ i ∧ i ≤ b+n)]
  exact decide_eq_true (by omega)

lemma edge_before (b : ℤ) (f : Tape) (n d : ℕ) (hf : f (b+n+1) = false) :
    before b f n d (b+n+1) = false := by
  unfold before
  rw [ite_eq_right (by omega : ¬(b-1 ≤ b+n+1 ∧ b+n+1 ≤ b+n))]
  exact hf

end Fill
open Fill

lemma entry {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (n : ℕ) (f : Tape)
    (hn : 2 ≤ n) (hf : f (b-1) = false) (hf' : f (b+n+1) = false)
    (h : ∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) :
    seg T (b-2) (b+n+1) (14,b,f) (start b f n (n-1)) (n+3) := by
  have he : write f b false = pre (before b f n (n-1)) (b+1) 0 0 := by
    funext i
    simp only [write,pre,before,Nat.sub_self,Nat.cast_zero,add_zero]
    rw [ite_eq_right (by omega : ¬(b+1 ≤ i ∧ i < b+1))]
    by_cases hi : i = b
    · subst i;simp [show b-1 ≤ b by omega,show b ≤ b+(n:ℤ) by omega]
    rw [ite_eq_right hi]
    split
    · by_cases hi' : i = b-1
      · subst i;simp [hf]
      rw [h i (by omega) (by omega),decide_eq_true ⟨hi',hi⟩]
    rfl
  have s := step R.r14t (h b le_rfl (by omega))
    (by omega : b-2 ≤ b) (by omega : b ≤ b+n+1) (by unfold inside;decide)
  rw [he] at s
  have z := s.trans (run R (b-2) (b+n+1) (b+1) (before b f n (n-1)) 0 (n-2)
    (by omega) (by omega) (fun i hi hi' => true_before b f n (n-1) i (by omega) hi')
    (edge_before b f n (n-1) hf'))
  rw [show 1+(0+1+1+(n-2)+1+1) = n+3 by omega,
      show b+(n:ℤ)+1-2 = b+n-1 by omega] at z
  exact z

end TR
end

section
namespace TR
open Fill

lemma miss {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape) (n d : ℕ)
    (hd : 2 ≤ d) (hdn : d < n) (hf : f (b+n+1) = false)
    (hu : u d (n-1-d) ≠ 0) :
    seg T (b-2) (b+n+1) (stop b f n d) (start b f n (d-1)) (d+3) := by
  let y := b + ((n-1-d:ℕ):ℤ)
  let v := u d (n-1-d)
  have hv : 1 ≤ v ∧ v ≤ d-1 := by
    change v ≠ 0 at hu
    refine ⟨by omega,?_⟩
    unfold v u; omega
  have hread : after b f n d (y+1) = false := by
    unfold after
    rw [ite_eq_left (by unfold y;omega : b-1 ≤ y+1 ∧ y+1 ≤ b+n)]
    apply decide_eq_false
    change ¬ (y+1 < y ∨ y+(v:ℤ) < y+1)
    omega
  have he : after b f n d = pre (before b f n (d-1)) (y+1+1) (v-1) 0 := by
    funext i
    change (if b-1 ≤ i ∧ i ≤ b+n then decide (i < y ∨ y + (v:ℤ) < i) else f i) = _
    have hy : y + 1 = b + ((n-1-(d-1):ℕ):ℤ) := by unfold y;omega
    have hy' : y + d + 1 = b+n := by unfold y;omega
    simp only [pre,before,Nat.cast_zero,add_zero,← hy]
    split_ifs <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp; omega) | omega
  have s := step R.r10f hread (by unfold y;omega : b-2 ≤ y+1)
    (by unfold y;omega : y+1 ≤ b+n+1) (by unfold inside;decide)
  rw [write_same hread] at s
  have z := run R (b-2) (b+n+1) (y+1+1) (before b f n (d-1)) (v-1) (d-1-v)
    (by unfold y;omega) (by unfold y;omega)
    (fun i hi hi' => true_before b f n (d-1) i (by unfold y at hi;omega) hi')
    (edge_before b f n (d-1) hf)
  rw [← he] at z
  have q := s.trans z
  rw [show 1+(v-1+1+1+(d-1-v)+1+1) = d+3 by omega,
    show b+(n:ℤ)+1-2 = b+n-1 by omega] at q
  exact q
end TR
end

section
namespace TR

private lemma one_pair {T : Table} {r x : Bool} (R : Rules T r x)
    (e : ℤ) (he : 5 ≤ e) (f : Tape) (hf : ∀ i, f i = decide ((0 ≤ i ∧ i ≤ 1) ∨ (3 ≤ i ∧ i ≤ e))) :
    let g := fun i : ℤ => decide (i = 1 ∨ (3 ≤ i ∧ i ≤ e))
    seg T (-2) (e+1) (14,0,f) (4,2,g) 2 ∧ ¬ inside 4 (g 2) ∧ tick T (4,2,g) = none := by
  intro g
  have h0 : f 0 = true := by rw [hf,decide_eq_true_eq];omega
  have h1 : g 1 = true := by simp [g]
  have h2 : g 2 = false := by simp [g]
  have w : write f 0 false = g := by
    unfold write
    funext i
    simp only [hf,g]
    split
    · subst i; simp
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega
  have s : seg T (-2) (e+1) (14,0,f) (13,1,g) 1 := by
    have H := step R.r14t h0 (by decide : (-2:ℤ) ≤ 0) (by omega : (0:ℤ) ≤ e+1) (by unfold inside;decide)
    simpa only [w,ite_true,zero_add] using H
  have t : seg T (-2) (e+1) (13,1,g) (4,2,g) 1 := by
    have H := step R.r13t h1 (by decide : (-2:ℤ) ≤ 1) (by omega : (1:ℤ) ≤ e+1) (by unfold inside;decide)
    rw [write_same h1] at H
    exact H
  exact ⟨s.trans t,by rw [h2];unfold inside;decide,by simp [tick,h2,R.r4f]⟩

private lemma port_exit {x : Bool} {b : ℤ} {n : ℕ} {f : Tape} (hd : 1 ≤ dv n)
    (hn : dv n < n) (hp : dv n = 1 ↔ n.Prime) (hb : n.Prime → f (b+n+2) = false) :
    ¬ inside (port x b n f).1 ((port x b n f).2.2 (port x b n f).2.1) := by
  by_cases h : n.Prime
  · rw [port,ite_eq_left h]
    change ¬ inside 14 (out x b n f (b+n+2))
    rw [out,ite_eq_right (by omega),hb h]
    unfold inside;decide
  · have h2 : dv n ≠ 1 := fun he => h (hp.mp he)
    rw [port,ite_eq_right h]
    change ¬ inside 2 (out x b n f (b+n+2-(dv n:ℤ)))
    rw [out,ite_eq_left (by omega),decide_eq_true (by unfold hole;dsimp;omega)]
    unfold inside;decide

lemma pair {T : Table} {r x : Bool} (R : Rules T r x) (h : Law T x) :
    ∀ (p q : ℕ), 1 ≤ p → 2 ≤ q →
      let b : ℤ := (p : ℤ)+2
      let e : ℤ := b+q
      let f := fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ (b ≤ i ∧ i ≤ e))
      let c : Z := (14,0,f)
      let z : Z := if p = 1 then (4,2,fun i => decide (i = 1 ∨ (3 ≤ i ∧ i ≤ e)))
        else if p.Prime then port x b q (out x 0 p f) else port x 0 p f
      let k := if p = 1 then 2 else if p.Prime then time p + time q else time p
      0 < k ∧ seg T (-2) (e+1) c z k ∧ ¬ inside z.1 (z.2.2 z.2.1) ∧
        (p = 1 → tick T z = none) := by
  intro p q hp hq b e f c z k
  by_cases hp1 : p = 1
  · have hf (i : ℤ) : f i = decide ((0 ≤ i ∧ i ≤ 1) ∨ (3 ≤ i ∧ i ≤ e)) := by
      unfold f b
      rw [hp1,Nat.cast_one]
      rfl
    obtain ⟨s,ho,ht⟩ := one_pair R e (by unfold e b;omega) f hf
    unfold k z
    rw [ite_eq_left hp1,ite_eq_left hp1]
    exact ⟨by decide,s,ho,fun _ => ht⟩
  have hp2 : 2 ≤ p := by omega
  have time_pos (n : ℕ) : 0 < time n := by unfold time;dsimp;omega
  have s : seg T (-2) (e+1) c (port x 0 p f) (time p) := by
    apply (h 0 p f hp2 ?_ ?_ ?_ ?_).widen (by omega) (by unfold e b;omega)
    all_goals
      intros
      unfold f e b
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]
      omega
  unfold k z
  rw [ite_eq_right hp1,ite_eq_right hp1]
  by_cases pp : p.Prime
  · rw [ite_eq_left pp,ite_eq_left pp]
    obtain ⟨_,_,hd,_⟩ := factors hp2
    have hd1 := hd.mpr pp
    have hg (i : ℤ) (hi : (p:ℤ) < i) : out x 0 p f i = f i := by
      rw [out,ite_eq_right (by omega)]
    have t : seg T (-2) (e+1) (14,b,out x 0 p f) (port x b q (out x 0 p f)) (time q) := by
      apply (h b q _ hq ?_ ?_ ?_ ?_).widen (by unfold b;omega) (by unfold e;omega)
      · rw [out,ite_eq_left (by unfold b;omega),decide_eq_false_iff_not,not_not]
        unfold hole
        dsimp
        right;left;unfold b;omega
      all_goals
        intros
        rw [hg _ (by unfold b at *;omega)]
        unfold f e b
        simp only [decide_eq_true_eq,decide_eq_false_iff_not]
        omega
    rw [port,ite_eq_left pp,zero_add] at s
    obtain ⟨h1,h2,h3,_⟩ := factors hq
    refine ⟨Nat.add_pos_left (time_pos _) _,s.trans t,port_exit h1 h2 h3 ?_,fun h => (hp1 h).elim⟩
    intro _
    rw [hg _ (by unfold b;omega)]
    unfold f e b
    rw [decide_eq_false_iff_not]
    omega
  · rw [ite_eq_right pp,ite_eq_right pp]
    obtain ⟨h1,h2,h3,_⟩ := factors hp2
    exact ⟨time_pos _,s,port_exit h1 h2 h3 (fun h => (pp h).elim),fun h => (hp1 h).elim⟩

end TR
end

section
theorem Conjectures.Goldbach.TmReservePairFrontier : (by
  classical
  exact
    ∀ (r x : Bool) (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let a := fun (w h : Bool) (s : Fin 18) => some (w,h,s)
    T 0 r = a true true 0 → T 0 (!r) = a false true 10 →
    T 1 false = a false false 5 → T 1 true = a true true 1 →
    T 2 false = a false true 14 → T 3 true = a false true 2 →
    T 4 false = none → T 4 true = a true true 1 →
    T 5 false = a true true 5 → T 5 true = a true false 12 →
    T 6 false = a (!r) false 7 → T 6 true = a false false 6 →
    T 7 false = a r false 8 → T 7 true = a r false 7 →
    T 8 false = a false true 0 → T 8 true = a false true 11 →
    T 10 false = a false true 13 → T 10 true = a x true 3 →
    T 11 r = a true true 11 → T 11 (!r) = a false true 5 →
    T 12 false = a false true 1 → T 12 true = a true false 6 →
    T 13 false = a true true 13 → T 13 true = a true true 4 →
    T 14 true = a false true 13 →
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,h,s) =>
        (s,z.2.1 + (if h then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
    let inside := fun (s : Fin 18) (u : Bool) =>
      s ∈ ([0,1,5,6,7,8,10,11,12,13] : List (Fin 18)) ∨
      ((s = 3 ∨ s = 4 ∨ s = 14) ∧ u = true) ∨ (s = 2 ∧ u = false)
    let segment := fun (l h : ℤ) (c e : Z) (k : ℕ) =>
      ∃ z : ℕ → Z, z 0 = c ∧ z k = e ∧ ∀ j < k,
        let v := z j
        tick v = some (z (j+1)) ∧ l ≤ v.2.1 ∧ v.2.1 ≤ h ∧
          inside v.1 (v.2.2 v.2.1)
    let u := fun (d t : ℕ) => d - 1 - t % d
    let cost := fun (n d : ℕ) =>
      let m := n - 1 - d
      (∑ t ∈ Finset.range m, (2 * (u d t + t) + 7 +
        (if u d t = 0 then d+4 else 0))) + u d m + 2*m + 6
    let roundLaw :=
      ∀ (b : ℤ) (f : ℤ → Bool) (n d : ℕ), 1 ≤ d → d < n →
        f (b-2) = false → f (b+n+1) = false →
        let m := n - 1 - d
        let y := b + (m : ℤ)
        let before := fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
          decide (i ≠ y-1 ∧ i ≠ y) else f i
        let after := fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
          decide (i < y ∨ y + (u d m : ℤ) < i) else f i
        segment (b-2) (b+n+1) (12,b+n-1,before) (10,y+1,after) (cost n d)
    roundLaw →
    let div := fun n : ℕ => n / n.minFac
    let time := fun n : ℕ =>
      let d := div n
      n+3 + (∑ j ∈ Finset.Ico d n, cost n j) +
        (∑ j ∈ Finset.Ico (d+1) n, (j+3)) + 2 + (if d = 1 then 1 else 0)
    let hole := fun (b : ℤ) (n : ℕ) (i : ℤ) =>
      let y := b + (n : ℤ) - 1 - (div n : ℤ)
      i = y ∨ i = y+2 ∨ (i = y+1 ∧ x = false)
    let out := fun (b : ℤ) (n : ℕ) (f : ℤ → Bool) (i : ℤ) =>
      if b-1 ≤ i ∧ i ≤ b+n then decide (¬ hole b n i) else f i
    let port := fun (b : ℤ) (n : ℕ) (f : ℤ → Bool) =>
      if n.Prime then ((14,b+n+2,out b n f) : Z)
      else (2,b+n+2-(div n : ℤ),out b n f)
    (∀ (b : ℤ) (n : ℕ) (f : ℤ → Bool), 2 ≤ n →
      f (b-2) = false → f (b-1) = false → f (b+n+1) = false →
      (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      segment (b-2) (b+n+1) (14,b,f) (port b n f) (time n)) ∧
    (∀ (p q : ℕ), 1 ≤ p → 2 ≤ q →
      let b : ℤ := (p : ℤ)+2
      let e : ℤ := b+q
      let f := fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ (b ≤ i ∧ i ≤ e))
      let c : Z := (14,0,f)
      let z : Z := if p = 1 then (4,2,fun i => decide (i = 1 ∨ (3 ≤ i ∧ i ≤ e)))
        else if p.Prime then port b q (out 0 p f) else port 0 p f
      let k := if p = 1 then 2 else if p.Prime then time p + time q else time p
      0 < k ∧ segment (-2) (e+1) c z k ∧ ¬ inside z.1 (z.2.2 z.2.1) ∧
        (p = 1 → tick z = none))) := by
  intro r x T a h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 Z tick inside segment u cost roundLaw hr div time hole out port
  have R : TR.Rules T r x := ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have h := TR.law (T := T) (x := x) hr (TR.entry R) (TR.miss R) (TR.hit R)
  exact ⟨h,TR.pair R h⟩
end
