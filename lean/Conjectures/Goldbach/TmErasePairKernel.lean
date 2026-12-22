import Mathlib

/- Derived from our TmReserveDivisorRound and TmReservePairFrontier.
   Use determinism on an isolated block to identify the given clock.
   A wrap through state 13 meets the usual scan at the third step.
   On a successful divisor test state 3 instead erases the entire suffix. -/

section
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
    split_ifs <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp; omega)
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
def stage (b : ℤ) (f : Tape) (n : ℕ) (y : ℤ) (t : ℕ) (i : ℤ) :=
  if b-1 ≤ i ∧ i ≤ b+n then decide (i ≠ y-1-t ∧ i ≠ y) else f i
def flagged (b : ℤ) (f : Tape) (n : ℕ) (y : ℤ) (t k : ℕ) (r : Bool) (i : ℤ) :=
  if b-1 ≤ i ∧ i ≤ b+n then
    if i = y then !r else if y-1-t ≤ i ∧ i < y then r else decide (i < y ∨ y+k < i)
  else f i
def ready (b : ℤ) (f : Tape) (n : ℕ) (y : ℤ) (t k : ℕ) (i : ℤ) :=
  if y < i ∧ i ≤ y+k then false else stage b f n y (t+1) i
def cycleTime (d t : ℕ) := 2 * (u d t + t) + 7 + (if u d t = 0 then d+4 else 0)
end TR
end

section
namespace TR
variable {T : Table} {q : Q} {u w : Bool} {l h : ℤ}

lemma right_run (R : T q u = a w true q) (hi : inside q u) (c : ℤ) (k : ℕ) (f g : Tape)
    (hl : l ≤ c) (hh : c+k ≤ h) (hread : ∀ i, c ≤ i → i < c+k → f i = u)
    (hg : ∀ i, g i = if c ≤ i ∧ i < c+k then w else f i) :
    seg T l h (q,c,f) (q,c+k,g) k := by
  let p := fun (j : ℕ) (i : ℤ) => if c ≤ i ∧ i < c+j then w else f i
  refine ⟨fun j => (q,c+j,p j),?_,?_,?_⟩
  · have : p 0 = f := by funext i; unfold p; rw [ite_eq_right (by omega)]
    simp [this]
  · simp only [show p k = g from funext fun i => (hg i).symm]
  intro j hj
  have hr : p j (c+j) = u := by
    rw [show p j (c+j) = f (c+j) from ite_eq_right (by omega),hread _ (by omega) (by omega)]
  have he : (fun i => if i = c + (j:ℤ) then w else p j i) = p (j+1) := by
    funext i
    unfold p
    split_ifs <;> first | rfl | omega
  refine ⟨?_,by dsimp;omega,by dsimp;omega,?_⟩
  · simp only [tick,hr,R,a,Option.map_some,ite_true,he]
    push_cast
    rw [add_assoc]
  change inside q (p j (c+j))
  rwa [hr]

lemma left_run (R : T q u = a w false q) (hi : inside q u) (c : ℤ) (k : ℕ) (f g : Tape)
    (hl : l ≤ c-k) (hh : c ≤ h) (hread : ∀ i, c-k < i → i ≤ c → f i = u)
    (hg : ∀ i, g i = if c-k < i ∧ i ≤ c then w else f i) :
    seg T l h (q,c,f) (q,c-k,g) k := by
  let p := fun (j : ℕ) (i : ℤ) => if c-j < i ∧ i ≤ c then w else f i
  refine ⟨fun j => (q,c-j,p j),?_,?_,?_⟩
  · have : p 0 = f := by funext i; unfold p; rw [ite_eq_right (by omega)]
    simp [this]
  · simp only [show p k = g from funext fun i => (hg i).symm]
  intro j hj
  have hr : p j (c-j) = u := by
    rw [show p j (c-j) = f (c-j) from ite_eq_right (by omega),hread _ (by omega) (by omega)]
  have he : (fun i => if i = c - (j:ℤ) then w else p j i) = p (j+1) := by
    funext i
    unfold p
    split_ifs <;> first | rfl | omega
  refine ⟨?_,by dsimp;omega,by dsimp;omega,?_⟩
  · simp only [tick,hr,R,a,Option.map_some,Bool.false_eq_true,ite_false,he]
    rw [show c-(j:ℤ)+ -1 = c-((j+1:ℕ):ℤ) by omega]
  change inside q (p j (c-j))
  rwa [hr]
end TR
end

section
namespace TR

lemma leftward {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape) (n : ℕ)
    (y : ℤ) (t k : ℕ) (ht : b+t ≤ y) (hk : y+1+k ≤ b+n) :
    seg T (b-2) (b+n+1) (12,y+1+k,stage b f n y t)
      (8,y-2-t,flagged b f n y t k r) (k+t+3) := by
  let F := stage b f n y t
  let G : Tape := fun i => if y < i ∧ i ≤ y+k then false else F i
  let H := write G y (!r)
  let J : Tape := fun i => if y-1-t < i ∧ i ≤ y-1 then r else H i
  have rd (i : ℤ) (hl : y-1-t < i) (hh : i ≤ b+n) (ne : i ≠ y) : F i = true := by
    unfold F stage
    rw [ite_eq_left (by omega),decide_eq_true_iff]
    omega
  have r0 := rd (y+1+k) (by omega) hk (by omega)
  have s0 := step R.r12t r0 (by omega : b-2 ≤ y+1+k) (by omega : y+1+k ≤ b+n+1)
    (by unfold inside;decide)
  simp only [Bool.false_eq_true,ite_false,write_same r0] at s0
  rw [show y+1+(k:ℤ) + -1 = y+k by omega] at s0
  have g := left_run R.r6t (by unfold inside;decide) (y+k) k F G
    (by omega : b-2 ≤ y+(k:ℤ)-k) (by omega : y+(k:ℤ) ≤ b+n+1)
    (by intro i h1 h2;exact rd i (by omega) (by omega) (by omega))
    (by intro i;rw [add_sub_cancel_right])
  rw [add_sub_cancel_right] at g
  have rg : G y = false := by
    unfold G F stage
    rw [ite_eq_right (by omega),ite_eq_left (by omega),decide_eq_false_iff_not]
    omega
  have s1 := (s0.trans g).trans (step R.r6f rg (by omega) (by omega) (by unfold inside;decide))
  simp only [Bool.false_eq_true,ite_false] at s1
  rw [show y + -1 = y-1 by omega] at s1
  have h := left_run R.r7t (by unfold inside;decide) (y-1) t H J
    (by omega : b-2 ≤ y-1-(t:ℤ)) (by omega : y-1 ≤ b+(n:ℤ)+1)
    (by
      intro i h1 h2
      unfold H write G
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact rd i h1 (by omega) (by omega))
    (by intro i;rfl)
  have rh : J (y-1-t) = false := by
    unfold J H write G F stage
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      decide_eq_false_iff_not]
    omega
  have s2 := (s1.trans h).trans (step R.r7f rh (by omega) (by omega) (by unfold inside;decide))
  simp only [Bool.false_eq_true,ite_false] at s2
  have eq : write J (y-1-t) r = flagged b f n y t k r := by
    funext i
    simp only [J,H,G,F,write,stage,flagged]
    split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)
  rw [eq,show y-1-(t:ℤ) + -1 = y-2-t by omega,show 1+k+1+t+1=k+t+3 by omega] at s2
  exact s2

end TR
end

section
namespace TR
lemma rightward {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape)
    (n : ℕ) (y : ℤ) (t k : ℕ) (ht : b+t < y) (hk : y+1+k ≤ b+n) :
    seg T (b-2) (b+n+1) (8,y-2-t,flagged b f n y t k r) (12,y+k,stage b f n y (t+1))
      (t+k+4) := by
  let p := y-2-t
  let g := write (flagged b f n y t k r) p false
  let h := write (ready b f n y t k) y (!r)
  have hp : p = y-2-t := rfl
  have hy : p+1+((t+1:ℕ):ℤ) = y := by omega
  have hw : flagged b f n y t k r p = true := by
    simp only [flagged,ite_eq_left (show b-1 ≤ p ∧ p ≤ b+n by omega),
      ite_eq_right (show p ≠ y by omega),
      ite_eq_right (show ¬(y-1-t ≤ p ∧ p < y) by omega),decide_eq_true_eq]
    omega
  have s₁ : seg T (b-2) (b+n+1) (8,p,flagged b f n y t k r) (11,p+1,g) 1 :=
    step R.r8t hw (show b-2 ≤ p by omega) (show p ≤ b+n+1 by omega) (by unfold inside;decide)
  have s₂ : seg T (b-2) (b+n+1) (11,p+1,g) (11,y,h) (t+1) := by
    have s := right_run R.r11t (Or.inl (by decide)) (p+1) (t+1) g h
      (show b-2 ≤ p+1 by omega) (show p+1+((t+1:ℕ):ℤ) ≤ b+n+1 by omega)
    rw [hy] at s
    apply s
    · intro i hi hj
      simp only [g,write,flagged,ite_eq_right (show i ≠ p by omega),
        ite_eq_left (show b-1 ≤ i ∧ i ≤ b+n by omega),
        ite_eq_right (show i ≠ y by omega),
        ite_eq_left (show y-1-t ≤ i ∧ i < y by omega)]
    · intro i
      apply Bool.eq_iff_iff.mpr
      simp only [h,g,write,ready,stage,flagged]
      split_ifs <;> simp <;> omega
  have s₃ : seg T (b-2) (b+n+1) (11,y,h) (5,y+1,ready b f n y t k) 1 := by
    have hread : h y = !r := by simp [h,write]
    have hwrite : write h y false = ready b f n y t k := by
      funext i
      by_cases hi : i = y
      · subst i
        simp [write,ready,stage,show b-1 ≤ y by omega,show y ≤ b+n by omega]
      simp [write,h,hi]
    rw [← hwrite]
    exact step R.r11f hread (show b-2 ≤ y by omega) (show y ≤ b+n+1 by omega) (Or.inl (by decide))
  have s₄ : seg T (b-2) (b+n+1) (5,y+1,ready b f n y t k)
      (5,y+1+k,stage b f n y (t+1)) k := by
    refine right_run R.r5f (Or.inl (by decide)) (y+1) k _ _ (by omega) (by omega) ?_ ?_
    · intro i hi hj
      exact ite_eq_left (by omega : y < i ∧ i ≤ y+k)
    · intro i
      unfold ready stage
      split_ifs <;> (try simp) <;> omega
  have s₅ : seg T (b-2) (b+n+1) (5,y+1+k,stage b f n y (t+1))
      (12,y+k,stage b f n y (t+1)) 1 := by
    have he : stage b f n y (t+1) (y+1+k) = true := by
      simp only [stage,ite_eq_left (show b-1 ≤ y+1+k ∧ y+1+k ≤ b+n by omega),decide_eq_true_eq]
      omega
    have sr := step R.r5t he (show b-2 ≤ y+1+k by omega)
      (show y+1+k ≤ b+n+1 by omega) (Or.inl (by decide))
    rw [write_same he,ite_eq_right (by decide : false ≠ true), show y+1+k+(-1) = y+k by omega] at sr
    exact sr
  rw [show t+k+4 = 1+(t+1)+1+k+1 by omega]
  exact (((s₁.trans s₂).trans s₃).trans s₄).trans s₅
end TR
end

section
namespace TR

lemma finish {T : Table} {r x : Bool} (R : Rules T r x)
    (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) (hf : f (b-2) = false) :
    let m := n-1-d
    let y := b + (m:ℤ)
    seg T (b-2) (b+n+1) (8,y-2-m,flagged b f n y m (u d m) r) (stop b f n d) (m+3) := by
  intro m y
  let F := flagged b f n y m (u d m) r
  let G : Tape := fun i => if i = y then !r else after b f n d i
  have hy : b ≤ y ∧ y ≤ b+n := by unfold y m;omega
  have h0 : y-2-m = b-2 := by unfold y;omega
  have h1 : b-1+((m+1:ℕ):ℤ) = y := by unfold y;omega
  have hF : F (b-2) = false := by unfold F flagged;rw [ite_eq_right (by omega),hf]
  have hs : seg T (b-2) (b+n+1) (8,b-2,F) (0,b-1,F) 1 := by
    have h := step R.r8f hF (le_refl _) (by omega : b-2 ≤ b+n+1) (by unfold inside;decide)
    rw [write_same hF,ite_eq_left rfl,show b-2+1 = b-1 by omega] at h
    exact h
  have ht : seg T (b-2) (b+n+1) (0,b-1,F) (0,y,G) (m+1) := by
    rw [← h1]
    apply right_run R.r0t (Or.inl (by decide)) _ _ _ _ (by omega) (by omega)
    · intro i hi hj
      unfold F flagged
      rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    · intro i
      unfold G F flagged after
      dsimp only
      change (if i = y then !r else if b-1 ≤ i ∧ i ≤ b+n then
        decide (i < y ∨ y + (u d m : ℤ) < i) else f i) = _
      by_cases hh : b-1 ≤ i ∧ i ≤ b+n
      · rw [ite_eq_left hh,ite_eq_left hh]
        by_cases he : i = y
        · rw [ite_eq_left he,ite_eq_right (by omega),ite_eq_left he]
        rw [ite_eq_right he,ite_eq_right he]
        by_cases hl : i < y
        · rw [ite_eq_left (by omega),decide_eq_true (Or.inl hl)]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      · rw [ite_eq_right hh,ite_eq_right hh,ite_eq_right (by omega),ite_eq_right (by omega)]
  have hG : G y = !r := by simp [G]
  have hw : write G y false = after b f n d := by
    funext i
    unfold write G
    by_cases he : i = y
    · subst i
      rw [ite_eq_left rfl]
      unfold after
      dsimp only
      rw [ite_eq_left (by omega)]
      rw [eq_comm,decide_eq_false_iff_not]
      unfold y m
      omega
    rw [ite_eq_right he,ite_eq_right he]
  have hu := step R.r0f hG (by omega : b-2 ≤ y) (by omega : y ≤ b+n+1)
    (Or.inl (by decide))
  rw [hw,ite_eq_left rfl] at hu
  rw [h0,show m+3 = 1+(m+1)+1 by omega]
  exact (hs.trans ht).trans hu

lemma wrap {T : Table} {r x : Bool} (R : Rules T r x)
    (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) (hf : f (b+n+1) = false)
    (t : ℕ) (ht : t ≤ n-1-d) :
    let y := b + ((n-1-d:ℕ):ℤ)
    seg T (b-2) (b+n+1) (12,y,stage b f n y t) (12,b+n-1,stage b f n y t) (d+4) := by
  intro y
  let F := stage b f n y t
  have hy : y+1+((d+1:ℕ):ℤ) = b+n+1 ∧ b ≤ y := by unfold y;omega
  have h0 : F y = false := by
    unfold F stage
    rw [ite_eq_left (by omega),decide_eq_false_iff_not]
    omega
  have h1 (i : ℤ) (hi : y < i) (hj : i ≤ b+n) : F i = true := by
    unfold F stage
    rw [ite_eq_left (by omega),decide_eq_true_eq]
    omega
  have h2 : F (b+n+1) = false := by
    unfold F stage
    rw [ite_eq_right (by omega),hf]
  have hs := step R.r12f h0 (by omega : b-2 ≤ y) (by omega : y ≤ b+n+1) (by unfold inside;decide)
  rw [write_same h0,ite_eq_left rfl] at hs
  have hr : seg T (b-2) (b+n+1) (1,y+1,F) (1,b+n+1,F) (d+1) := by
    have h := right_run R.r1t (by unfold inside;decide) (y+1) (d+1) F F
      (by omega : b-2 ≤ y+1) (by omega : y+1+((d+1:ℕ):ℤ) ≤ b+n+1)
      (fun i hi hj => h1 i (by omega) (by omega))
      (fun i => by split;exact h1 i (by omega) (by omega);rfl)
    rw [hy.1] at h
    exact h
  have hu := step R.r1f h2 (by omega : b-2 ≤ b+n+1) (le_refl _) (by unfold inside;decide)
  have h3 := h1 (b+n) (by omega) (le_refl _)
  have hv := step R.r5t h3 (by omega : b-2 ≤ b+n) (by omega : b+n ≤ b+n+1) (by unfold inside;decide)
  simp only [write_same h2,write_same h3,Bool.false_eq_true,ite_false,
    show b+n+1+(-1) = b+n by omega,show b+n+(-1) = b+n-1 by omega] at hu hv
  rw [show d+4 = 1+(d+1)+1+1 by omega]
  exact ((hs.trans hr).trans hu).trans hv
end TR
end

section
namespace TR
open Finset
variable {T : Table} {r x : Bool}
lemma rem {d t : ℕ} (hd : 1 ≤ d) :
    (u d t = 0 → u d (t+1) = d-1) ∧ (u d t ≠ 0 → u d (t+1)+1 = u d t) := by
  have h := Nat.mod_lt t (show 0 < d by omega)
  unfold u
  rw [← Nat.mod_add_mod]
  constructor
  · intro hm
    rw [show t % d + 1 = d by omega,Nat.mod_self]
    omega
  · intro hm
    rw [Nat.mod_eq_of_lt (by omega : t % d + 1 < d)]
    omega

def pos (b : ℤ) (f : Tape) (n d t : ℕ) : Z :=
  let y := b + ((n-1-d:ℕ):ℤ)
  (12,y+1+(u d t:ℤ),stage b f n y t)

lemma zpos (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) :
    pos b f n d 0 = start b f n d := by
  simp only [pos,start,u,Nat.zero_mod,Nat.sub_zero]
  rw [show b+((n-1-d:ℕ):ℤ)+1+((d-1:ℕ):ℤ) = b+n-1 by omega]
  simp only [Prod.mk.injEq,true_and]
  funext i
  simp [stage,before]

lemma bound (b : ℤ) (n d t : ℕ) (hd : 1 ≤ d) (hn : d < n) :
    b + ((n-1-d:ℕ):ℤ) + 1 + (u d t:ℤ) ≤ b+n := by
  unfold u
  omega

lemma chain (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n)
    (h : ∀ t < n-1-d, seg T (b-2) (b+n+1) (pos b f n d t)
      (pos b f n d (t+1)) (cycleTime d t)) :
    seg T (b-2) (b+n+1) (start b f n d) (pos b f n d (n-1-d))
      (∑ t ∈ range (n-1-d), cycleTime d t) := by
  suffices hh : ∀ k ≤ n-1-d, seg T (b-2) (b+n+1) (start b f n d) (pos b f n d k)
      (∑ t ∈ range k, cycleTime d t) from hh _ le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [zpos _ _ _ _ hd hn,sum_range_zero]
    exact seg.refl _ _ _ _
  | succ k ih =>
    rw [sum_range_succ]
    exact (ih (by omega)).trans (h _ hk)

end TR
end

section
namespace TR
open Finset

theorem round {T : Table} {r x : Bool} (R : Rules T r x) : Round T := by
  intro b f n d hd hn h₀ h₁
  let m := n-1-d
  let y := b + (m:ℤ)
  have path : seg T (b-2) (b+n+1) (start b f n d) (pos b f n d m)
      (∑ t ∈ range m, cycleTime d t) := by
    apply chain b f n d hd hn
    intro t ht
    have ht' : b+t < y := by unfold y m;omega
    have hk := bound b n d t hd hn
    have s := (leftward R b f n y t (u d t) ht'.le hk).trans
      (rightward R b f n y t (u d t) ht' hk)
    have tm : u d t+t+3+(t+u d t+4) = 2 * (u d t + t) + 7 := by omega
    rw [tm] at s
    change seg _ _ _ (12,y+1+(u d t:ℤ),stage b f n y t)
      (12,y+1+(u d (t+1):ℤ),stage b f n y (t+1)) _
    unfold cycleTime
    by_cases hu : u d t = 0
    · rw [ite_eq_left hu,(rem hd).1 hu,show y+1+((d-1:ℕ):ℤ) = b+n-1 by unfold y m;omega]
      have hs : y + (u d t:ℤ) = y := by omega
      rw [hs] at s
      exact s.trans (wrap R b f n d hd hn h₁ (t+1) ht)
    rw [ite_eq_right hu,Nat.add_zero,show y+1+(u d (t+1):ℤ) = y+u d t by
      have := (rem hd).2 hu
      omega]
    exact s
  have s := (path.trans (leftward R b f n y m (u d m) le_rfl (bound b n d m hd hn))).trans
    (finish R b f n d hd hn h₀)
  rw [show (∑ t ∈ range m, cycleTime d t) + (u d m + m + 3) + (m+3) =
        (∑ t ∈ range m, cycleTime d t) + u d m + 2*m + 6 by omega] at s
  exact s
end TR

end
end

section
namespace ME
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
  r3f : T 3 false = a false true 14
  r3t : T 3 true = a false true 3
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
  r12f : T 12 false = a false true 1 ∨ T 12 false = a false true 13
  r12t : T 12 true = a true false 6
  r13f : T 13 false = a true true 13
  r13t : T 13 true = a true true 4
  r14t : T 14 true = a false true 13
def tick (T : Table) (z : Z) :=
      (T z.1 (z.2.2 z.2.1)).map fun (w,h,s) =>
        (s,z.2.1 + (if h then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
def inside (s : Q) (u : Bool) :=
      (s ∈ ([0,1,5,6,7,8,10,11,12,13] : List (Fin 18)) ∨
      ((s = 3 ∨ s = 4 ∨ s = 14) ∧ u = true)) ∨ (s = 3 ∧ u = false)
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
      (14,b+n+2,fun i => if b-1 ≤ i ∧ i ≤ b+n then decide
        (i < b+(n:ℤ)-1-(dv n:ℤ) ∨ (i = b+(n:ℤ)-(dv n:ℤ) ∧ x = true)) else f i)
def how (n : ℕ) : ℕ := time n + (if n.Prime then 0 else dv n)
def Law (T : Table) (x : Bool) := ∀ (b : ℤ) (n : ℕ) (f : Tape), 2 ≤ n →
      f (b-2) = false → f (b-1) = false → f (b+n+1) = false →
      (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      seg T (b-2) (b+n+1) (14,b,f) (port x b n f) (how n)
end ME
end

section
namespace ME
lemma unique {U : TR.Table} {l h : ℤ} {c e : TR.Z} {n k : ℕ}
    (s : TR.seg U l h c e n) (t : TR.seg U l h c e k)
    (stop : ¬ TR.inside e.1 (e.2.2 e.2.1)) : n = k := by
  obtain ⟨z,hz,hn,sz⟩ := s
  obtain ⟨y,hy,hk,sy⟩ := t
  have det (j : ℕ) (hjn : j ≤ n) (hjk : j ≤ k) : z j = y j := by
    induction j with
    | zero => rw [hz,hy]
    | succ j ih =>
      have a := (sz j hjn).1
      rw [ih (by omega) (by omega),(sy j hjk).1] at a
      exact (Option.some.inj a).symm
  rcases lt_trichotomy n k with h|h|h
  · have hi := (sy n h).2.2.2
    rw [← det n le_rfl h.le,hn] at hi
    contradiction
  · exact h
  · have hi := (sz k h).2.2.2
    rw [det k h.le le_rfl,hk] at hi
    contradiction

def V (T : Table) (s : Q) (u : Bool) :=
      if s = 3 ∧ u = true then a false true 2 else
      if s = 2 ∧ u = false then a false true 14 else
      if s = 12 ∧ u = false then a false true 1 else T s u

lemma vref {T : Table} {r x : Bool} (h : Rules T r x) : TR.Rules (V T) r x := by
  exact ⟨h.r0t,h.r0f,h.r1f,h.r1t,rfl,rfl,h.r4f,h.r4t,h.r5f,h.r5t,h.r6f,h.r6t,h.r7f,h.r7t,h.r8f,h.r8t,h.r10f,h.r10t,h.r11t,h.r11f,rfl,h.r12t,h.r13f,h.r13t,h.r14t⟩

lemma same {T : Table} {r x : Bool} (R : Rules T r x) {τ : ℕ → ℕ}
    (proven : ∀ (b : ℤ) (n : ℕ) (f : Tape), 2 ≤ n →
      f (b-2) = false → f (b-1) = false → f (b+n+1) = false →
      (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      TR.seg (V T) (b-2) (b+n+1) (14,b,f) (TR.port x b n f) (τ n))
    (n : ℕ) (hn : 2 ≤ n) : τ n = time n := by
  have hv := vref R
  have H := TR.law (TR.round hv) (TR.entry hv) (TR.miss hv) (TR.hit hv)
  let f : Tape := fun i => decide (0 ≤ i ∧ i ≤ n)
  have h0 : f (0-2) = false := by simp [f]
  have h1 : f (0-1) = false := by simp [f]
  have h2 : f (0+n+1) = false := by simp [f]
  have h3 (i : ℤ) (hi : 0 ≤ i) (hj : i ≤ 0+n) : f i = true := by simp only [f,decide_eq_true_eq];omega
  refine unique (proven 0 n f hn h0 h1 h2 h3) (H 0 n f hn h0 h1 h2 h3) ?_
  obtain ⟨hd,hd',hp,_⟩ := TR.factors hn
  by_cases h : n.Prime
  · rw [TR.port,ite_eq_left h]
    change ¬ TR.inside 14 (TR.out x 0 n f (0+n+2))
    rw [TR.out,ite_eq_right (by omega),show f (0+n+2) = false by simp [f]]
    unfold TR.inside;decide
  · have h2 : TR.dv n ≠ 1 := fun he => h (hp.mp he)
    rw [TR.port,ite_eq_right h]
    change ¬ TR.inside 2 (TR.out x 0 n f (0+n+2-(TR.dv n:ℤ)))
    rw [TR.out,ite_eq_left (by omega),decide_eq_true (by unfold TR.hole;dsimp;omega)]
    unfold TR.inside;decide
end ME
end

section
namespace ME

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
end ME
end

section
namespace ME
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
end ME
end

section
namespace ME
def stage (b : ℤ) (f : Tape) (n : ℕ) (y : ℤ) (t : ℕ) (i : ℤ) :=
  if b-1 ≤ i ∧ i ≤ b+n then decide (i ≠ y-1-t ∧ i ≠ y) else f i
def flagged (b : ℤ) (f : Tape) (n : ℕ) (y : ℤ) (t k : ℕ) (r : Bool) (i : ℤ) :=
  if b-1 ≤ i ∧ i ≤ b+n then
    if i = y then !r else if y-1-t ≤ i ∧ i < y then r else decide (i < y ∨ y+k < i)
  else f i
def ready (b : ℤ) (f : Tape) (n : ℕ) (y : ℤ) (t k : ℕ) (i : ℤ) :=
  if y < i ∧ i ≤ y+k then false else stage b f n y (t+1) i
def cycleTime (d t : ℕ) := 2 * (u d t + t) + 7 + (if u d t = 0 then d+4 else 0)
end ME
end

section
namespace ME
variable {T : Table} {q : Q} {u w : Bool} {l h : ℤ}

lemma right_run (R : T q u = a w true q) (hi : inside q u) (c : ℤ) (k : ℕ) (f g : Tape)
    (hl : l ≤ c) (hh : c+k ≤ h) (hread : ∀ i, c ≤ i → i < c+k → f i = u)
    (hg : ∀ i, g i = if c ≤ i ∧ i < c+k then w else f i) :
    seg T l h (q,c,f) (q,c+k,g) k := by
  let p := fun (j : ℕ) (i : ℤ) => if c ≤ i ∧ i < c+j then w else f i
  refine ⟨fun j => (q,c+j,p j),?_,?_,?_⟩
  · have : p 0 = f := by funext i; unfold p; rw [ite_eq_right (by omega)]
    simp [this]
  · simp only [show p k = g from funext fun i => (hg i).symm]
  intro j hj
  have hr : p j (c+j) = u := by
    rw [show p j (c+j) = f (c+j) from ite_eq_right (by omega),hread _ (by omega) (by omega)]
  have he : (fun i => if i = c + (j:ℤ) then w else p j i) = p (j+1) := by
    funext i
    unfold p
    split_ifs <;> first | rfl | omega
  refine ⟨?_,by dsimp;omega,by dsimp;omega,?_⟩
  · simp only [tick,hr,R,a,Option.map_some,ite_true,he]
    push_cast
    rw [add_assoc]
  change inside q (p j (c+j))
  rwa [hr]

lemma left_run (R : T q u = a w false q) (hi : inside q u) (c : ℤ) (k : ℕ) (f g : Tape)
    (hl : l ≤ c-k) (hh : c ≤ h) (hread : ∀ i, c-k < i → i ≤ c → f i = u)
    (hg : ∀ i, g i = if c-k < i ∧ i ≤ c then w else f i) :
    seg T l h (q,c,f) (q,c-k,g) k := by
  let p := fun (j : ℕ) (i : ℤ) => if c-j < i ∧ i ≤ c then w else f i
  refine ⟨fun j => (q,c-j,p j),?_,?_,?_⟩
  · have : p 0 = f := by funext i; unfold p; rw [ite_eq_right (by omega)]
    simp [this]
  · simp only [show p k = g from funext fun i => (hg i).symm]
  intro j hj
  have hr : p j (c-j) = u := by
    rw [show p j (c-j) = f (c-j) from ite_eq_right (by omega),hread _ (by omega) (by omega)]
  have he : (fun i => if i = c - (j:ℤ) then w else p j i) = p (j+1) := by
    funext i
    unfold p
    split_ifs <;> first | rfl | omega
  refine ⟨?_,by dsimp;omega,by dsimp;omega,?_⟩
  · simp only [tick,hr,R,a,Option.map_some,Bool.false_eq_true,ite_false,he]
    rw [show c-(j:ℤ)+ -1 = c-((j+1:ℕ):ℤ) by omega]
  change inside q (p j (c-j))
  rwa [hr]
end ME
end

section
namespace ME
lemma hit {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape)
    (n : ℕ) (hn : 2 ≤ n) (hf : f (b+n+1) = false) :
    seg T (b-2) (b+n+1) (stop b f n (dv n)) (port x b n f)
      ((2 + if dv n = 1 then 1 else 0) + (if n.Prime then 0 else dv n)) := by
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
  have s₁ : seg T (b-2) (b+n+1) (stop b f n (dv n)) (3,y+2,mid) 1 := by
    have h := step R.r10t (ha (y+1) (by omega) (by omega))
      (show b-2 ≤ y+1 by omega) (show y+1 ≤ b+n+1 by omega) (by unfold inside; decide)
    rw [ite_eq_left (show true = true from rfl), show y+1+1 = y+2 by omega] at h
    exact h
  let out' := (port x b n f).2.2
  have endpos : y+2+(dv n : ℤ) = b+n+1 := by omega
  have s₂ : seg T (b-2) (b+n+1) (3,y+2,mid) (3,b+n+1,out') (dv n) := by
    have h := right_run R.r3t (by unfold inside;decide) (y+2) (dv n) mid out'
      (show b-2 ≤ y+2 by omega) (show y+2+(dv n:ℤ) ≤ b+n+1 by omega)
    rw [endpos] at h
    apply h
    · intro i hi hi'
      unfold mid
      rw [write,ite_eq_right (show i ≠ y+1 by omega)]
      exact ha i (by omega) (by omega)
    · intro i
      simp only [out',port,mid,write,after,hu,Nat.cast_zero,add_zero,hy]
      change (if b-1 ≤ i ∧ i ≤ b+n then
        decide (i < y ∨ i = b+(n:ℤ)-(dv n:ℤ) ∧ x = true) else f i) =
        if y+2 ≤ i ∧ i < b+n+1 then false else if i = y+1 then x else
          if b-1 ≤ i ∧ i ≤ b+n then decide (i < y ∨ y < i) else f i
      split_ifs <;> first | omega | rfl | (apply Bool.eq_iff_iff.mpr; cases x <;> simp <;> omega)
  have s₃ : seg T (b-2) (b+n+1) (3,b+n+1,out') (port x b n f) 1 := by
    have hr : out' (b+n+1) = false := by simp [out',port,hf]
    have h := step R.r3f hr (show b-2 ≤ b+n+1 by omega) le_rfl (by unfold inside;decide)
    rw [write_same hr,ite_eq_left rfl,show b+(n:ℤ)+1+1 = b+n+2 by omega] at h
    exact h
  have hc : (2 + if dv n = 1 then 1 else 0) + (if n.Prime then 0 else dv n) =
      1 + dv n + 1 := by
    by_cases hd1 : dv n = 1
    · rw [ite_eq_left hd1,ite_eq_left (he.mp hd1)];omega
    rw [ite_eq_right hd1,ite_eq_right (mt he.mpr hd1)];omega
  rw [hc]
  exact (s₁.trans s₂).trans s₃
end ME
end

section
namespace ME
open Finset
variable {T : Table} {r x : Bool}

def tailTime (n d : ℕ) :=
    (∑ j ∈ Ico (dv n) (d+1), cost n j) +
    (∑ j ∈ Ico (dv n + 1) (d+1), (j+3)) + 2 + (if dv n = 1 then 1 else 0) + (if n.Prime then 0 else dv n)

theorem law (hround : Round T)
    (hentry : ∀ (b : ℤ) (n : ℕ) (f : Tape), 2 ≤ n → f (b-1) = false →
      f (b+n+1) = false → (∀ i : ℤ, b ≤ i → i ≤ b+n → f i = true) →
      seg T (b-2) (b+n+1) (14,b,f) (start b f n (n-1)) (n+3))
    (hmiss : ∀ (b : ℤ) (f : Tape) (n d : ℕ), 2 ≤ d → d < n → f (b+n+1) = false →
      u d (n-1-d) ≠ 0 →
      seg T (b-2) (b+n+1) (stop b f n d) (start b f n (d-1)) (d+3))
    (hhit : ∀ (b : ℤ) (f : Tape) (n : ℕ), 2 ≤ n → f (b+n+1) = false →
      seg T (b-2) (b+n+1) (stop b f n (dv n)) (port x b n f)
        ((2 + if dv n = 1 then 1 else 0) + (if n.Prime then 0 else dv n))) : Law T x := by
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
  simpa only [how,time,tailTime,Nat.sub_add_cancel (by omega : 1 ≤ n),add_assoc] using h
end ME
end

section
namespace ME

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

def W (x : Bool) (a d b _f : ℕ) (i : ℤ) :=
  let p : ℤ := (a:ℤ)+d
  decide ((-1 ≤ i ∧ i < (a:ℤ)-1) ∨ (x = true ∧ i = (a:ℤ)) ∨
    (p+1 ≤ i ∧ i < p+1+b) ∨ (x = true ∧ i = p+2+b))

lemma pair {T : Table} {r x : Bool} (R : Rules T r x) (law : Law T x) :
    ∀ (p q : ℕ), 1 ≤ p → 2 ≤ q →
      let b : ℤ := (p : ℤ)+2
      let e : ℤ := b+q
      let c : Z := (14,0,fun i => decide
        ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨ (b ≤ i ∧ i ≤ e)))
      let h : Z := if p = 1 then (4,2,fun i => decide (i = 1 ∨ (3 ≤ i ∧ i ≤ e)))
        else (14,e+2,W x (p-dv p) (dv p) (q-dv q) (dv q))
      let k := if p = 1 then 2 else how p + how q
      0 < k ∧ seg T (-2) (e+1) c h k ∧ ¬ inside h.1 (h.2.2 h.2.1) ∧
        (p = 1 → tick T h = none) := by
  intro p q hp hq b e c h k
  let f := fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨ (b ≤ i ∧ i ≤ e))
  by_cases hp1 : p = 1
  · have hf (i : ℤ) : f i = decide ((0 ≤ i ∧ i ≤ 1) ∨ (3 ≤ i ∧ i ≤ e)) := by
      unfold f b
      rw [hp1,Nat.cast_one]
      rfl
    obtain ⟨s,ho,ht⟩ := one_pair R e (by unfold e b;omega) f hf
    unfold k h
    rw [ite_eq_left hp1,ite_eq_left hp1]
    exact ⟨by decide,s,ho,fun _ => ht⟩
  have hp2 : 2 ≤ p := by omega
  obtain ⟨hpd,hpd',_⟩ := factors hp2
  obtain ⟨hqd,hqd',_⟩ := factors hq
  have hpos : 0 < how p := by unfold how time;dsimp;omega
  have s : seg T (-2) (e+1) c (port x 0 p f) (how p) := by
    apply (law 0 p f hp2 ?_ ?_ ?_ ?_).widen (by omega) (by unfold e b;omega)
    all_goals
      intros
      unfold f e b
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]
      omega
  let g := (port x 0 p f).2.2
  have t : seg T (-2) (e+1) (port x 0 p f) (port x b q g) (how q) := by
    rw [show port x 0 p f = (14,b,g) by simp only [port,g,b,zero_add]]
    apply (law b q g hq ?_ ?_ ?_ ?_).widen (by unfold b;omega) (by unfold e;omega)
    all_goals
      intros
      simp only [g,port,zero_add,f,e,b]
      split <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have endp : port x b q g = (14,e+2,W x (p-dv p) (dv p) (q-dv q) (dv q)) := by
    unfold port
    congr 1
    congr 1
    funext i
    simp only [W,e,b,g,port,f,zero_add]
    rw [Nat.cast_sub hpd'.le,Nat.cast_sub hqd'.le]
    split_ifs <;> apply Bool.eq_iff_iff.mpr <;> cases x <;> simp <;> omega
  have hh : W x (p-dv p) (dv p) (q-dv q) (dv q) (e+2) = false := by
    simp only [W,e,b,decide_eq_false_iff_not]
    omega
  unfold k h
  rw [ite_eq_right hp1,ite_eq_right hp1]
  rw [endp] at t
  refine ⟨Nat.add_pos_left hpos _,s.trans t,?_,fun he => (hp1 he).elim⟩
  change ¬ inside 14 (W x (p-dv p) (dv p) (q-dv q) (dv q) (e+2))
  rw [hh]
  unfold inside
  decide

end ME
end

section
namespace ME

lemma lead {T : Table} (a : T 11 true = ME.a false true 5) (b : T 5 true = ME.a true false 12)
    (c : T 12 false = ME.a false true 13) (d : T 14 true = ME.a false true 13)
    {f : Tape} (h0 : f 0 = true) (h1 : f 1 = true) {e : ℤ} (he : 1 ≤ e)
    {h : Z} {k : ℕ} (hk : 0 < k) (s : seg T (-2) e (14,0,f) h k) :
    seg T (-2) e (11,0,f) h (2+k) := by
  let F := write f 0 false
  have h0' : F 0 = false := by simp [F,write]
  have h1' : F 1 = true := by simp [F,write,h1]
  have s₀ : seg T (-2) e (11,0,f) (5,1,F) 1 := by
    have t := step a h0 (by decide : (-2:ℤ) ≤ 0) (by omega : (0:ℤ) ≤ e) (by unfold inside;decide)
    rw [ite_eq_left rfl,zero_add] at t
    exact t
  have s₁ : seg T (-2) e (5,1,F) (12,0,F) 1 := by
    have t := step b h1' (by decide : (-2:ℤ) ≤ 1) he (by unfold inside;decide)
    rw [write_same h1',ite_eq_right (by decide),show (1:ℤ)+ -1 = 0 by decide] at t
    exact t
  have s₂ : seg T (-2) e (12,0,F) (13,1,F) 1 := by
    have t := step c h0' (by decide : (-2:ℤ) ≤ 0) (by omega : (0:ℤ) ≤ e) (by unfold inside;decide)
    rw [write_same h0',ite_eq_left rfl,zero_add] at t
    exact t
  obtain ⟨z,hz,hk',hs⟩ := s
  have ht := (hs 0 hk).1
  have ht' : tick T (14,0,f) = some (13,1,F) := by
    simp [tick,h0,d,ME.a]
    funext i
    simp [F,write]
  change tick T (z 0) = some (z 1) at ht
  rw [hz,ht'] at ht
  have sr : seg T (-2) e (13,1,F) h (k-1) := by
    refine ⟨fun j => z (j+1),(Option.some.inj ht).symm,?_,fun j hj => hs (j+1) (by omega)⟩
    simpa only [Nat.sub_add_cancel hk] using hk'
  rw [show 2+k = 1+1+1+(k-1) by omega]
  exact ((s₀.trans s₁).trans s₂).trans sr

end ME
end

section
namespace ME
open Finset
variable {T : Table} {r x : Bool}
lemma rem {d t : ℕ} (hd : 1 ≤ d) :
    (u d t = 0 → u d (t+1) = d-1) ∧ (u d t ≠ 0 → u d (t+1)+1 = u d t) := by
  have h := Nat.mod_lt t (show 0 < d by omega)
  unfold u
  rw [← Nat.mod_add_mod]
  constructor
  · intro hm
    rw [show t % d + 1 = d by omega,Nat.mod_self]
    omega
  · intro hm
    rw [Nat.mod_eq_of_lt (by omega : t % d + 1 < d)]
    omega

def pos (b : ℤ) (f : Tape) (n d t : ℕ) : Z :=
  let y := b + ((n-1-d:ℕ):ℤ)
  (12,y+1+(u d t:ℤ),stage b f n y t)

lemma zpos (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) :
    pos b f n d 0 = start b f n d := by
  simp only [pos,start,u,Nat.zero_mod,Nat.sub_zero]
  rw [show b+((n-1-d:ℕ):ℤ)+1+((d-1:ℕ):ℤ) = b+n-1 by omega]
  simp only [Prod.mk.injEq,true_and]
  funext i
  simp [stage,before]

lemma bound (b : ℤ) (n d t : ℕ) (hd : 1 ≤ d) (hn : d < n) :
    b + ((n-1-d:ℕ):ℤ) + 1 + (u d t:ℤ) ≤ b+n := by
  unfold u
  omega

lemma chain (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n)
    (h : ∀ t < n-1-d, seg T (b-2) (b+n+1) (pos b f n d t)
      (pos b f n d (t+1)) (cycleTime d t)) :
    seg T (b-2) (b+n+1) (start b f n d) (pos b f n d (n-1-d))
      (∑ t ∈ range (n-1-d), cycleTime d t) := by
  suffices hh : ∀ k ≤ n-1-d, seg T (b-2) (b+n+1) (start b f n d) (pos b f n d k)
      (∑ t ∈ range k, cycleTime d t) from hh _ le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [zpos _ _ _ _ hd hn,sum_range_zero]
    exact seg.refl _ _ _ _
  | succ k ih =>
    rw [sum_range_succ]
    exact (ih (by omega)).trans (h _ hk)

end ME
end

section
namespace ME

lemma leftward {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape) (n : ℕ)
    (y : ℤ) (t k : ℕ) (ht : b+t ≤ y) (hk : y+1+k ≤ b+n) :
    seg T (b-2) (b+n+1) (12,y+1+k,stage b f n y t)
      (8,y-2-t,flagged b f n y t k r) (k+t+3) := by
  let F := stage b f n y t
  let G : Tape := fun i => if y < i ∧ i ≤ y+k then false else F i
  let H := write G y (!r)
  let J : Tape := fun i => if y-1-t < i ∧ i ≤ y-1 then r else H i
  have rd (i : ℤ) (hl : y-1-t < i) (hh : i ≤ b+n) (ne : i ≠ y) : F i = true := by
    unfold F stage
    rw [ite_eq_left (by omega),decide_eq_true_iff]
    omega
  have r0 := rd (y+1+k) (by omega) hk (by omega)
  have s0 := step R.r12t r0 (by omega : b-2 ≤ y+1+k) (by omega : y+1+k ≤ b+n+1)
    (by unfold inside;decide)
  simp only [Bool.false_eq_true,ite_false,write_same r0] at s0
  rw [show y+1+(k:ℤ) + -1 = y+k by omega] at s0
  have g := left_run R.r6t (by unfold inside;decide) (y+k) k F G
    (by omega : b-2 ≤ y+(k:ℤ)-k) (by omega : y+(k:ℤ) ≤ b+n+1)
    (by intro i h1 h2;exact rd i (by omega) (by omega) (by omega))
    (by intro i;rw [add_sub_cancel_right])
  rw [add_sub_cancel_right] at g
  have rg : G y = false := by
    unfold G F stage
    rw [ite_eq_right (by omega),ite_eq_left (by omega),decide_eq_false_iff_not]
    omega
  have s1 := (s0.trans g).trans (step R.r6f rg (by omega) (by omega) (by unfold inside;decide))
  simp only [Bool.false_eq_true,ite_false] at s1
  rw [show y + -1 = y-1 by omega] at s1
  have h := left_run R.r7t (by unfold inside;decide) (y-1) t H J
    (by omega : b-2 ≤ y-1-(t:ℤ)) (by omega : y-1 ≤ b+(n:ℤ)+1)
    (by
      intro i h1 h2
      unfold H write G
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact rd i h1 (by omega) (by omega))
    (by intro i;rfl)
  have rh : J (y-1-t) = false := by
    unfold J H write G F stage
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      decide_eq_false_iff_not]
    omega
  have s2 := (s1.trans h).trans (step R.r7f rh (by omega) (by omega) (by unfold inside;decide))
  simp only [Bool.false_eq_true,ite_false] at s2
  have eq : write J (y-1-t) r = flagged b f n y t k r := by
    funext i
    simp only [J,H,G,F,write,stage,flagged]
    split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)
  rw [eq,show y-1-(t:ℤ) + -1 = y-2-t by omega,show 1+k+1+t+1=k+t+3 by omega] at s2
  exact s2

end ME
end

section
namespace ME
lemma rightward {T : Table} {r x : Bool} (R : Rules T r x) (b : ℤ) (f : Tape)
    (n : ℕ) (y : ℤ) (t k : ℕ) (ht : b+t < y) (hk : y+1+k ≤ b+n) :
    seg T (b-2) (b+n+1) (8,y-2-t,flagged b f n y t k r) (12,y+k,stage b f n y (t+1))
      (t+k+4) := by
  let p := y-2-t
  let g := write (flagged b f n y t k r) p false
  let h := write (ready b f n y t k) y (!r)
  have hp : p = y-2-t := rfl
  have hy : p+1+((t+1:ℕ):ℤ) = y := by omega
  have hw : flagged b f n y t k r p = true := by
    simp only [flagged,ite_eq_left (show b-1 ≤ p ∧ p ≤ b+n by omega),
      ite_eq_right (show p ≠ y by omega),
      ite_eq_right (show ¬(y-1-t ≤ p ∧ p < y) by omega),decide_eq_true_eq]
    omega
  have s₁ : seg T (b-2) (b+n+1) (8,p,flagged b f n y t k r) (11,p+1,g) 1 :=
    step R.r8t hw (show b-2 ≤ p by omega) (show p ≤ b+n+1 by omega) (by unfold inside;decide)
  have s₂ : seg T (b-2) (b+n+1) (11,p+1,g) (11,y,h) (t+1) := by
    have s := right_run R.r11t (Or.inl (Or.inl (by decide))) (p+1) (t+1) g h
      (show b-2 ≤ p+1 by omega) (show p+1+((t+1:ℕ):ℤ) ≤ b+n+1 by omega)
    rw [hy] at s
    apply s
    · intro i hi hj
      simp only [g,write,flagged,ite_eq_right (show i ≠ p by omega),
        ite_eq_left (show b-1 ≤ i ∧ i ≤ b+n by omega),
        ite_eq_right (show i ≠ y by omega),
        ite_eq_left (show y-1-t ≤ i ∧ i < y by omega)]
    · intro i
      apply Bool.eq_iff_iff.mpr
      simp only [h,g,write,ready,stage,flagged]
      split_ifs <;> simp <;> omega
  have s₃ : seg T (b-2) (b+n+1) (11,y,h) (5,y+1,ready b f n y t k) 1 := by
    have hread : h y = !r := by simp [h,write]
    have hwrite : write h y false = ready b f n y t k := by
      funext i
      by_cases hi : i = y
      · subst i
        simp [write,ready,stage,show b-1 ≤ y by omega,show y ≤ b+n by omega]
      simp [write,h,hi]
    rw [← hwrite]
    exact step R.r11f hread (show b-2 ≤ y by omega) (show y ≤ b+n+1 by omega) (Or.inl (Or.inl (by decide)))
  have s₄ : seg T (b-2) (b+n+1) (5,y+1,ready b f n y t k)
      (5,y+1+k,stage b f n y (t+1)) k := by
    refine right_run R.r5f (Or.inl (Or.inl (by decide))) (y+1) k _ _ (by omega) (by omega) ?_ ?_
    · intro i hi hj
      exact ite_eq_left (by omega : y < i ∧ i ≤ y+k)
    · intro i
      unfold ready stage
      split_ifs <;> (try simp) <;> omega
  have s₅ : seg T (b-2) (b+n+1) (5,y+1+k,stage b f n y (t+1))
      (12,y+k,stage b f n y (t+1)) 1 := by
    have he : stage b f n y (t+1) (y+1+k) = true := by
      simp only [stage,ite_eq_left (show b-1 ≤ y+1+k ∧ y+1+k ≤ b+n by omega),decide_eq_true_eq]
      omega
    have sr := step R.r5t he (show b-2 ≤ y+1+k by omega)
      (show y+1+k ≤ b+n+1 by omega) (Or.inl (Or.inl (by decide)))
    rw [write_same he,ite_eq_right (by decide : false ≠ true), show y+1+k+(-1) = y+k by omega] at sr
    exact sr
  rw [show t+k+4 = 1+(t+1)+1+k+1 by omega]
  exact (((s₁.trans s₂).trans s₃).trans s₄).trans s₅
end ME
end

section
namespace ME

lemma finish {T : Table} {r x : Bool} (R : Rules T r x)
    (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) (hf : f (b-2) = false) :
    let m := n-1-d
    let y := b + (m:ℤ)
    seg T (b-2) (b+n+1) (8,y-2-m,flagged b f n y m (u d m) r) (stop b f n d) (m+3) := by
  intro m y
  let F := flagged b f n y m (u d m) r
  let G : Tape := fun i => if i = y then !r else after b f n d i
  have hy : b ≤ y ∧ y ≤ b+n := by unfold y m;omega
  have h0 : y-2-m = b-2 := by unfold y;omega
  have h1 : b-1+((m+1:ℕ):ℤ) = y := by unfold y;omega
  have hF : F (b-2) = false := by unfold F flagged;rw [ite_eq_right (by omega),hf]
  have hs : seg T (b-2) (b+n+1) (8,b-2,F) (0,b-1,F) 1 := by
    have h := step R.r8f hF (le_refl _) (by omega : b-2 ≤ b+n+1) (by unfold inside;decide)
    rw [write_same hF,ite_eq_left rfl,show b-2+1 = b-1 by omega] at h
    exact h
  have ht : seg T (b-2) (b+n+1) (0,b-1,F) (0,y,G) (m+1) := by
    rw [← h1]
    apply right_run R.r0t (Or.inl (Or.inl (by decide))) _ _ _ _ (by omega) (by omega)
    · intro i hi hj
      unfold F flagged
      rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    · intro i
      unfold G F flagged after
      dsimp only
      change (if i = y then !r else if b-1 ≤ i ∧ i ≤ b+n then
        decide (i < y ∨ y + (u d m : ℤ) < i) else f i) = _
      by_cases hh : b-1 ≤ i ∧ i ≤ b+n
      · rw [ite_eq_left hh,ite_eq_left hh]
        by_cases he : i = y
        · rw [ite_eq_left he,ite_eq_right (by omega),ite_eq_left he]
        rw [ite_eq_right he,ite_eq_right he]
        by_cases hl : i < y
        · rw [ite_eq_left (by omega),decide_eq_true (Or.inl hl)]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      · rw [ite_eq_right hh,ite_eq_right hh,ite_eq_right (by omega),ite_eq_right (by omega)]
  have hG : G y = !r := by simp [G]
  have hw : write G y false = after b f n d := by
    funext i
    unfold write G
    by_cases he : i = y
    · subst i
      rw [ite_eq_left rfl]
      unfold after
      dsimp only
      rw [ite_eq_left (by omega)]
      rw [eq_comm,decide_eq_false_iff_not]
      unfold y m
      omega
    rw [ite_eq_right he,ite_eq_right he]
  have hu := step R.r0f hG (by omega : b-2 ≤ y) (by omega : y ≤ b+n+1)
    (Or.inl (Or.inl (by decide)))
  rw [hw,ite_eq_left rfl] at hu
  rw [h0,show m+3 = 1+(m+1)+1 by omega]
  exact (hs.trans ht).trans hu

lemma wrap {T : Table} {r x : Bool} (R : Rules T r x)
    (b : ℤ) (f : Tape) (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) (hf : f (b+n+1) = false)
    (t : ℕ) (ht : t ≤ n-1-d) :
    let y := b + ((n-1-d:ℕ):ℤ)
    seg T (b-2) (b+n+1) (12,y,stage b f n y t) (12,b+n-1,stage b f n y t) (d+4) := by
  intro y
  let F := stage b f n y t
  have hy : y+1+((d+1:ℕ):ℤ) = b+n+1 ∧ b ≤ y := by unfold y;omega
  have h0 : F y = false := by
    unfold F stage
    rw [ite_eq_left (by omega),decide_eq_false_iff_not]
    omega
  have h1 (i : ℤ) (hi : y < i) (hj : i ≤ b+n) : F i = true := by
    unfold F stage
    rw [ite_eq_left (by omega),decide_eq_true_eq]
    omega
  have h2 : F (b+n+1) = false := by
    unfold F stage
    rw [ite_eq_right (by omega),hf]
  have h₁ := h1 (y+1) (by omega) (by omega)
  have h₂ := h1 (y+1+1) (by omega) (by omega)
  have hs : seg T (b-2) (b+n+1) (12,y,F) (1,y+1+1+1,F) 3 := by
    rcases R.r12f with H|H
    · have s := step H h0 (by omega : b-2 ≤ y) (by omega : y ≤ b+n+1) (by unfold inside;decide)
      have s₁ := step R.r1t h₁ (by omega : b-2 ≤ y+1) (by omega : y+1 ≤ b+n+1) (by unfold inside;decide)
      have s₂ := step R.r1t h₂ (by omega : b-2 ≤ y+1+1) (by omega : y+1+1 ≤ b+n+1) (by unfold inside;decide)
      simp only [write_same h0,write_same h₁,write_same h₂,ite_true] at s s₁ s₂
      exact (s.trans s₁).trans s₂
    · have s := step H h0 (by omega : b-2 ≤ y) (by omega : y ≤ b+n+1) (by unfold inside;decide)
      have s₁ := step R.r13t h₁ (by omega : b-2 ≤ y+1) (by omega : y+1 ≤ b+n+1) (by unfold inside;decide)
      have s₂ := step R.r4t h₂ (by omega : b-2 ≤ y+1+1) (by omega : y+1+1 ≤ b+n+1) (by unfold inside;decide)
      simp only [write_same h0,write_same h₁,write_same h₂,ite_true] at s s₁ s₂
      exact (s.trans s₁).trans s₂
  have hr : seg T (b-2) (b+n+1) (1,y+1+1+1,F) (1,b+n+1,F) (d-1) := by
    have h := right_run R.r1t (by unfold inside;decide) (y+1+1+1) (d-1) F F
      (by omega : b-2 ≤ y+1+1+1) (by omega : y+1+1+1+((d-1:ℕ):ℤ) ≤ b+n+1)
      (fun i hi hj => h1 i (by omega) (by omega))
      (fun i => by split;exact h1 i (by omega) (by omega);rfl)
    rw [show y+1+1+1+((d-1:ℕ):ℤ) = b+n+1 by omega] at h
    exact h
  have hu := step R.r1f h2 (by omega : b-2 ≤ b+n+1) (le_refl _) (by unfold inside;decide)
  have h3 := h1 (b+n) (by omega) (le_refl _)
  have hv := step R.r5t h3 (by omega : b-2 ≤ b+n) (by omega : b+n ≤ b+n+1) (by unfold inside;decide)
  simp only [write_same h2,write_same h3,Bool.false_eq_true,ite_false,
    show b+n+1+(-1) = b+n by omega,show b+n+(-1) = b+n-1 by omega] at hu hv
  rw [show d+4 = 3+(d-1)+1+1 by omega]
  exact ((hs.trans hr).trans hu).trans hv
end ME
end

section
namespace ME
open Finset

theorem round {T : Table} {r x : Bool} (R : Rules T r x) : Round T := by
  intro b f n d hd hn h₀ h₁
  let m := n-1-d
  let y := b + (m:ℤ)
  have path : seg T (b-2) (b+n+1) (start b f n d) (pos b f n d m)
      (∑ t ∈ range m, cycleTime d t) := by
    apply chain b f n d hd hn
    intro t ht
    have ht' : b+t < y := by unfold y m;omega
    have hk := bound b n d t hd hn
    have s := (leftward R b f n y t (u d t) ht'.le hk).trans
      (rightward R b f n y t (u d t) ht' hk)
    have tm : u d t+t+3+(t+u d t+4) = 2 * (u d t + t) + 7 := by omega
    rw [tm] at s
    change seg _ _ _ (12,y+1+(u d t:ℤ),stage b f n y t)
      (12,y+1+(u d (t+1):ℤ),stage b f n y (t+1)) _
    unfold cycleTime
    by_cases hu : u d t = 0
    · rw [ite_eq_left hu,(rem hd).1 hu,show y+1+((d-1:ℕ):ℤ) = b+n-1 by unfold y m;omega]
      have hs : y + (u d t:ℤ) = y := by omega
      rw [hs] at s
      exact s.trans (wrap R b f n d hd hn h₁ (t+1) ht)
    rw [ite_eq_right hu,Nat.add_zero,show y+1+(u d (t+1):ℤ) = y+u d t by
      have := (rem hd).2 hu
      omega]
    exact s
  have s := (path.trans (leftward R b f n y m (u d m) le_rfl (bound b n d m hd hn))).trans
    (finish R b f n d hd hn h₀)
  rw [show (∑ t ∈ range m, cycleTime d t) + (u d m + m + 3) + (m+3) =
        (∑ t ∈ range m, cycleTime d t) + u d m + 2*m + 6 by omega] at s
  exact s
end ME
end

section
namespace ME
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
end ME
end

section
namespace ME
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

end ME
end

section
namespace ME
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
    split_ifs <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp; omega)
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
end ME
end

section
theorem Conjectures.Goldbach.TmErasePairKernel : (by
  classical
  exact
    ∀ (r x m l : Bool) (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let a := fun (w h : Bool) (s : Fin 18) => some (w,h,s)
    T 0 r = a true true 0 → T 0 (!r) = a false true 10 →
    T 1 false = a false false 5 → T 1 true = a true true 1 →
    T 3 false = a false true 14 → T 3 true = a false true 3 →
    T 4 false = none → T 4 true = a true true 1 →
    T 5 false = a true true 5 → T 5 true = a true false 12 →
    T 6 false = a (!r) false 7 → T 6 true = a false false 6 →
    T 7 false = a r false 8 → T 7 true = a r false 7 →
    T 8 false = a false true 0 → T 8 true = a false true 11 →
    T 10 false = a false true 13 → T 10 true = a x true 3 →
    T 11 r = a true true 11 → T 11 (!r) = a false true 5 →
    T 12 false = a false true (if m then 13 else 1) → T 12 true = a true false 6 →
    T 13 false = a true true 13 → T 13 true = a true true 4 →
    T 14 true = a false true 13 →
    (l = true → r = false ∧ m = true) →
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let tick := fun (U : Fin 18 → Bool → Option (Bool × Bool × Fin 18)) (z : Z) =>
      (U z.1 (z.2.2 z.2.1)).map fun (w,h,s) =>
        (s,z.2.1 + (if h then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
    let V := fun (s : Fin 18) (u : Bool) =>
      if s = 3 ∧ u = true then a false true 2 else
      if s = 2 ∧ u = false then a false true 14 else
      if s = 12 ∧ u = false then a false true 1 else T s u
    let core := fun (s : Fin 18) (u : Bool) =>
      s ∈ ([0,1,5,6,7,8,10,11,12,13] : List (Fin 18)) ∨
      ((s = 3 ∨ s = 4 ∨ s = 14) ∧ u = true)
    let div := fun n : ℕ => n / n.minFac
    let port := fun (b : ℤ) (n : ℕ) (g : ℤ → Bool) =>
      let y := b + n - 1 - (div n : ℤ)
      let w := fun i => if b-1 ≤ i ∧ i ≤ b+n then
        decide (¬ (i = y ∨ i = y+2 ∨ (i = y+1 ∧ x = false))) else g i
      if n.Prime then ((14,b+n+2,w) : Z) else (2,b+n+2-(div n : ℤ),w)
    ∀ τ : ℕ → ℕ,
    (∀ (b : ℤ) (n : ℕ) (g : ℤ → Bool), 2 ≤ n →
      g (b-2) = false → g (b-1) = false → g (b+n+1) = false →
      (∀ i : ℤ, b ≤ i → i ≤ b+n → g i = true) →
      ∃ z : ℕ → Z, z 0 = (14,b,g) ∧ z (τ n) = port b n g ∧ ∀ j < τ n,
        let v := z j
        let u := v.2.2 v.2.1
        tick V v = some (z (j+1)) ∧ b-2 ≤ v.2.1 ∧ v.2.1 ≤ b+n+1 ∧
        (core v.1 u ∨ (v.1 = 2 ∧ u = false))) →
    let W := fun (x : Bool) (a d b f : ℕ) (i : ℤ) =>
      let p : ℤ := (a:ℤ)+d
      decide ((-1 ≤ i ∧ i < (a:ℤ)-1) ∨ (x = true ∧ i = (a:ℤ)) ∨
        (p+1 ≤ i ∧ i < p+1+b) ∨ (x = true ∧ i = p+2+b))
    let duration := fun n => τ n + if Nat.Prime n then 0 else div n
    let active := fun (s : Fin 18) (u : Bool) => core s u ∨ (s = 3 ∧ u = false)
    ∀ p q : ℕ, 1 ≤ p → 2 ≤ q →
      let b : ℤ := (p : ℤ)+2
      let e := b+q
      let c : Z := (if l then 11 else 14,0,fun i => decide
        ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨ (b ≤ i ∧ i ≤ e)))
      let h : Z := if p = 1 then (4,2,fun i => decide (i = 1 ∨ (3 ≤ i ∧ i ≤ e)))
        else (14,e+2,W x (p-div p) (div p) (q-div q) (div q))
      let k := (if l then 2 else 0) +
        (if p = 1 then 2 else duration p + duration q)
      0 < k ∧ (∃ z : ℕ → Z, z 0 = c ∧ z k = h ∧ ∀ j < k,
        let v := z j
        tick T v = some (z (j+1)) ∧ -2 ≤ v.2.1 ∧ v.2.1 ≤ e+1 ∧
          active v.1 (v.2.2 v.2.1)) ∧ ¬ active h.1 (h.2.2 h.2.1) ∧
          (p = 1 → tick T h = none)) := by
  intro r x m l T a h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hl Z tick V core div port τ H W duration active p q hp hq b e c z k
  have ht : T 12 false = a false true 1 ∨ T 12 false = a false true 13 := by
    cases m <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h20 <;> first | exact Or.inl h20 | exact Or.inr h20
  have R : ME.Rules T r x := ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,ht,h21,h22,h23,h24⟩
  have clock (n : ℕ) (hn : 2 ≤ n) : duration n = ME.how n := by
    have hτ : τ n = ME.time n := by
      apply ME.same R (τ:=τ) _ n hn
      intro i t f ht h0 h1 h2 h3
      obtain ⟨w,w0,wk,ws⟩ := H i t f ht h0 h1 h2 h3
      refine ⟨w,w0,wk,fun j hj => ?_⟩
      obtain ⟨a,b,c,h⟩ := ws j hj
      refine ⟨a,b,c,?_⟩
      rcases h with (h|h)|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    unfold duration ME.how
    rw [hτ]
    rfl
  have Hlaw := ME.law (ME.round R) (ME.entry R) (ME.miss R) (ME.hit R)
  obtain ⟨hk,s,exit,halt⟩ := ME.pair R Hlaw p q hp hq
  let t := if p = 1 then 2 else ME.how p + ME.how q
  have htime : k = (if l then 2 else 0) + t := by
    unfold k t
    by_cases h : p = 1
    · simp only [h,ite_true]
    · rw [ite_eq_right h,ite_eq_right h,clock p (by omega),clock q hq]
  rw [htime]
  refine ⟨Nat.add_pos_right _ hk,?_,exit,halt⟩
  let f : ME.Tape := fun i => decide ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨ (b ≤ i ∧ i ≤ e))
  change ME.seg T (-2) (e+1) (if l then 11 else 14,0,f) z ((if l then 2 else 0) + t)
  by_cases h : l = true
  · obtain ⟨hr,hm⟩ := hl h
    rw [hr] at h19
    rw [hm] at h20
    rw [ite_eq_left h,ite_eq_left h]
    exact ME.lead h19 h9 h20 h24 (by unfold f;simp) (by unfold f;rw [decide_eq_true_eq];omega)
      (by unfold e b;omega) hk s
  · rw [ite_eq_right h,ite_eq_right h,zero_add]
    exact s
end
