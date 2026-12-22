import Mathlib

/- At time t the moving zero is t cells to the left of the fixed separator.
   A left sweep encodes this interval in the chosen polarity and a right
   sweep restores it. Reaching the separator triggers an additional d+4
   steps. At the left fence the final restoration exits without wrapping. -/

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

theorem Conjectures.Goldbach.TmReserveDivisorRound : (by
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
    roundLaw) := by
  intro r x T a h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 Z tick inside segment u cost roundLaw
  have R : TR.Rules T r x := ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  exact TR.round R
end
