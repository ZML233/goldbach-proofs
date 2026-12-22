import Mathlib
namespace MWin
abbrev Z := Fin 18 × ℤ × (ℤ → Bool)
abbrev Mach := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def tick (T : Mach) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def seg (T : Mach) (lo hi : ℤ) (x y : Z) (k : ℕ) : Prop :=
  ∃ w : ℕ → Z, w 0 = x ∧ w k = y ∧ ∀ i : ℕ, i < k →
    tick T (w i) = some (w (i+1)) ∧ lo ≤ (w i).2.1 ∧ (w i).2.1 ≤ hi ∧ (w i).1 ≠ 7 ∧
    (0 < i → (w i).1 ≠ 0)
def put (f : ℤ → Bool) (x : ℤ) (b : Bool) := fun i => if i = x then b else f i
def mid (f : ℤ → Bool) (x r y : ℤ) := put (put f x false) y (decide (x ≠ r))
def after (b : Bool) (f : ℤ → Bool) (x r y : ℤ) := put (put (mid f x r y) (y+1) false) x b
variable {T : Mach} {l h : ℤ}
theorem append {a b c : Z} {m n : ℕ} (p : seg T l h a b m) (q : seg T l h b c n) (hb : b.1 ≠ 0) :
    seg T l h a c (m+n) := by
  obtain ⟨f,rfl,hf,p⟩ := p
  obtain ⟨g,hg,rfl,q⟩ := q
  refine ⟨fun i => if i < m then f i else g (i-m), ?_, by simp, ?_⟩
  · by_cases hm : m=0
    · subst m;simpa using hg.trans hf.symm
    · simp [Nat.pos_of_ne_zero hm]
  intro j hj
  dsimp only
  by_cases e : j < m
  · rw [ite_eq_left e]
    have r : (if j+1 < m then f (j+1) else g (j+1-m)) = f (j+1) := by
      split
      · rfl
      · rw [show j+1=m by omega, Nat.sub_self, hg,hf]
    rw [r];exact p j e
  · rw [ite_eq_right e, ite_eq_right (show ¬ j+1 < m by omega),show j+1-m=j-m+1 by omega]
    obtain ⟨a,b,c,d,t⟩ := q (j-m) (by omega)
    refine ⟨a,b,c,d,fun _ => ?_⟩
    by_cases hjm : j=m
    · rw [hjm,Nat.sub_self,hg];exact hb
    exact t (by omega)
theorem step {p : ℤ} {f : ℤ → Bool} {s t : Fin 18} {b r : Bool}
    (ht : T s (f p) = some (b,r,t)) (hl : l ≤ p) (hh : p ≤ h) (hs : s ≠ 7) :
    seg T l h (s,p,f) (t,p+(if r then 1 else -1),put f p b) 1 := by
  refine ⟨fun i => if i=0 then (s,p,f) else (t,p+(if r then 1 else -1),put f p b),rfl,rfl,?_⟩
  intro j hj
  have : j=0 := by omega
  subst j
  exact ⟨by simp [tick,ht];rfl,hl,hh,hs,fun e => (Nat.lt_irrefl _ e).elim⟩
theorem same {f : ℤ → Bool} {x : ℤ} {b : Bool} (h : f x = b) : put f x b = f := by
  funext i
  by_cases e : i=x
  · subst i;simp [put,h]
  · simp [put,e]
theorem right {s : Fin 18} (hs : T s true = some (true,true,s)) (h7 : s ≠ 7) (h0 : s ≠ 0)
    {x y : ℤ} {f : ℤ → Bool} (hl : l ≤ x) (he : x ≤ y) (hh : y ≤ h)
    (hf : ∀ i, x ≤ i → i < y → f i = true) :
    seg T l h (s,x,f) (s,y,f) (y-x).toNat := by
  refine ⟨fun i => (s,x+i,f),by simp,by simp only [show x+↑(y-x).toNat=y by omega],?_⟩
  intro j hj
  have g := hf (x+j) (by omega) (by omega)
  refine ⟨?_,by dsimp;omega,by dsimp;omega,h7,fun _ => h0⟩
  simp only [tick,g,hs,Option.map_some,ite_true,Nat.cast_add,Nat.cast_one]
  rw [← add_assoc]
  exact congrArg (fun w => some (s,x+j+1,w)) (same g)
theorem left {s : Fin 18} (hs : T s true = some (true,false,s)) (h7 : s ≠ 7) (h0 : s ≠ 0)
    {x y : ℤ} {f : ℤ → Bool} (hl : l ≤ x) (he : x ≤ y) (hh : y ≤ h)
    (hf : ∀ i, x < i → i ≤ y → f i = true) :
    seg T l h (s,y,f) (s,x,f) (y-x).toNat := by
  refine ⟨fun i => (s,y-i,f),by simp,by simp only [show y-↑(y-x).toNat=x by omega],?_⟩
  intro j hj
  have g := hf (y-j) (by omega) (by omega)
  refine ⟨?_,by dsimp;omega,by dsimp;omega,h7,fun _ => h0⟩
  simp only [tick,g,hs,Option.map_some,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one]
  rw [show y-↑j + -1=y-(↑j+1) by omega]
  exact congrArg (fun w => some (s,y-(↑j+1),w)) (same g)
set_option maxHeartbeats 600000 in
theorem outward
    (a0 : T 0 false = some (false,true,1)) (a1 : T 0 true = some (false,true,2))
    (b0 : T 1 false = some (false,true,4)) (b1 : T 1 true = some (true,true,1))
    (c0 : T 2 false = some (false,true,3)) (c1 : T 2 true = some (true,true,2))
    (d0 : T 3 false = some (true,true,4)) (d1 : T 3 true = some (true,true,3))
    {x r y : ℤ} {f : ℤ → Bool} (hl : l ≤ x) (hr : x ≤ r) (hy : r < y) (hh : y+1 ≤ h)
    (hf : ∀ i, x ≤ i → i ≤ y → f i = decide (i ≠ r ∧ i ≠ y)) :
    seg T l h (0,x,f) (4,y+1,mid f x r y) ((y-x).toNat+1) := by
  let g := put f x false
  have val (i : ℤ) (a : x < i) (b : i ≤ y) : g i = decide (i ≠ r ∧ i ≠ y) := by
    rw [show g = put f x false from rfl,put,ite_eq_right (by omega),hf i a.le b]
  have gy : g y = false := by simp [val y (by omega) le_rfl]
  by_cases e : x = r
  · subst r
    have fx : f x = false := by simp [hf x le_rfl (by omega)]
    have m : seg T l h (0,x,f) (1,x+1,g) 1 :=
      step (T:=T) (s:=0) (f:=f) (r:=true) (b:=false) (t:=1) (by rw [fx];exact a0) hl (by omega) (by decide)
    have p : seg T l h (1,x+1,g) (1,y,g) (y-(x+1)).toNat :=
      right b1 (by decide) (by decide) (by omega) (by omega) (by omega)
        (fun i a b => by rw [val i (by omega) b.le];simp [show i ≠ x by omega,b.ne])
    have z : seg T l h (1,y,g) (4,y+1,put g y false) 1 :=
      step (T:=T) (s:=1) (t:=4) (f:=g) (b:=false) (r:=true) (p:=y) (by rw [gy];exact b0) (by omega) (by omega) (by decide)
    rw [show mid f x x y = put g y false by simp [mid,g],
      show (y-x).toNat+1=1+(y-(x+1)).toNat+1 by omega]
    exact append (append m p (by dsimp;decide)) z (by dsimp;decide)
  · have fx : f x = true := by simp [hf x le_rfl (by omega),e,show x ≠ y by omega]
    have gr : g r = false := by simp [val r (by omega) hy.le]
    have m : seg T l h (0,x,f) (2,x+1,g) 1 :=
      step (T:=T) (s:=0) (f:=f) (r:=true) (b:=false) (t:=2) (by rw [fx];exact a1) hl (by omega) (by decide)
    have p : seg T l h (2,x+1,g) (2,r,g) (r-(x+1)).toNat :=
      right c1 (by decide) (by decide) (by omega) (by omega) (by omega)
        (fun i a b => by rw [val i (by omega) (by omega)];simp [b.ne,show i ≠ y by omega])
    have q : seg T l h (2,r,g) (3,r+1,g) 1 := by
      have tmp : seg T l h (2,r,g) (3,r+1,put g r false) 1 :=
        step (T:=T) (s:=2) (t:=3) (f:=g) (b:=false) (r:=true) (p:=r) (by rw [gr];exact c0) (by omega) (by omega) (by decide)
      rwa [same gr] at tmp
    have w : seg T l h (3,r+1,g) (3,y,g) (y-(r+1)).toNat :=
      right d1 (by decide) (by decide) (by omega) (by omega) (by omega)
        (fun i a b => by rw [val i (by omega) b.le];simp [b.ne,show i ≠ r by omega])
    have z : seg T l h (3,y,g) (4,y+1,put g y true) 1 :=
      step (T:=T) (s:=3) (t:=4) (f:=g) (b:=true) (r:=true) (p:=y) (by rw [gy];exact d0) (by omega) (by omega) (by decide)
    rw [show mid f x r y = put g y true by simp [mid,g,e],
      show (y-x).toNat+1=1+(r-(x+1)).toNat+1+(y-(r+1)).toNat+1 by omega]
    exact append (append (append (append m p (by dsimp;decide)) q (by dsimp;decide)) w (by dsimp;decide)) z (by dsimp;decide)
set_option maxHeartbeats 600000 in
theorem inward {b : Bool}
    (e1 : T 4 true = some (false,false,5))
    (f0 : T 5 false = some (false,false,6)) (f1 : T 5 true = some (true,false,5))
    (g0 : T 6 false = some (b,true,0)) (g1 : T 6 true = some (true,false,6))
    {x r y : ℤ} {f : ℤ → Bool} (hl : l ≤ x) (hr : x ≤ r) (hy : r < y) (hh : y+1 ≤ h)
    (hf : ∀ i, x ≤ i → i ≤ y → f i = decide (i ≠ r ∧ i ≠ y))
    (hn : f (y+1) = true) :
    seg T l h (4,y+1,mid f x r y) (0,x+1,after b f x r y) ((y-x).toNat+2) := by
  let m := if x=r then y else r
  have ml : x < m := by unfold m;split <;> omega
  have mh : m ≤ y := by unfold m;split <;> omega
  let g := put (mid f x r y) (y+1) false
  have gn : mid f x r y (y+1) = true := by simp [mid,put,hn,show y+1 ≠ x by omega]
  have gx : g x = false := by simp [g,mid,put,show x ≠ y+1 by omega,show x ≠ y by omega]
  have val (i : ℤ) (lo : x < i) (hi : i ≤ y) : g i = decide (i ≠ m) := by
    unfold g mid put m
    rw [ite_eq_right (by omega)]
    by_cases u : i = y
    · subst i
      by_cases v : x=r <;> simp [v,show y ≠ r by omega]
    rw [ite_eq_right u,ite_eq_right lo.ne',hf i lo.le hi]
    by_cases v : x=r <;> simp [v,u,lo.ne'] <;> omega
  have gm : g m = false := by simp [val m ml mh]
  have a : seg T l h (4,y+1,mid f x r y) (5,y,g) 1 := by
    have t := step (T:=T) (s:=4) (p:=y+1) (t:=5) (f:=mid f x r y) (b:=false) (r:=false)
      (by rw [gn];exact e1) (show l ≤ y+1 by omega) hh (by decide)
    simpa [g] using t
  have p : seg T l h (5,y,g) (5,m,g) (y-m).toNat :=
    left f1 (by decide) (by decide) (by omega) mh (by omega)
      (fun i i1 i2 => by rw [val i (by omega) i2];simp [i1.ne'])
  have q : seg T l h (5,m,g) (6,m-1,g) 1 := by
    have t := step (T:=T) (s:=5) (p:=m) (t:=6) (f:=g) (b:=false) (r:=false)
      (by rw [gm];exact f0) (show l ≤ m by omega) (show m ≤ h by omega) (by decide)
    rw [same gm] at t
    exact t
  have w : seg T l h (6,m-1,g) (6,x,g) (m-1-x).toNat :=
    left g1 (by decide) (by decide) hl (by omega) (by omega)
      (fun i i1 i2 => by rw [val i i1 (by omega)];simp [show i ≠ m by omega])
  have z : seg T l h (6,x,g) (0,x+1,after b f x r y) 1 :=
    step (T:=T) (s:=6) (p:=x) (t:=0) (f:=g) (b:=b) (r:=true) (by rw [gx];exact g0) hl (by omega) (by decide)
  rw [show (y-x).toNat+2=1+(y-m).toNat+1+(m-1-x).toNat+1 by omega]
  exact append (append (append (append a p (by dsimp;decide)) q (by dsimp;decide)) w (by dsimp;decide)) z (by dsimp;decide)
theorem join (T : Mach) (lo hi : ℤ) (s N L K : ℕ) (land : ℕ → Z) (fin : Z)
  (hs : s ≤ N) (hl : 0 < L) (hk : K < L) (end7 : fin.1 = 7)
  (start : ∀ i, (land i).1 = 0)
  (step : ∀ i, s ≤ i → i < N → seg T lo hi (land i) (land (i+1)) L)
  (last : seg T lo hi (land N) fin K) :
  ∃ z : ℕ → Z,
    (∀ t, s ≤ t → t ≤ N → z ((t-s)*L) = land t) ∧
    z ((N-s)*L+K) = fin ∧
    (∀ i < (N-s)*L+K, tick T (z i) = some (z (i+1)) ∧
      lo ≤ (z i).2.1 ∧ (z i).2.1 ≤ hi ∧ (z i).1 ≠ 7) ∧
    (∀ i ≤ (N-s)*L+K, (z i).1 = 0 ↔ ∃ u ≤ N-s, i = u*L) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    obtain ⟨w,e,hf,hw⟩ := last
    simp only [Nat.sub_self,Nat.zero_mul,Nat.zero_add]
    refine ⟨w,?_,hf,?_,?_⟩
    · intro t ht ht'
      have : t = N := by omega
      subst t
      simpa using e
    · intro i hi
      obtain ⟨a,b,c,d,_⟩ := hw i hi
      exact ⟨a,b,c,d⟩
    · intro i hi
      have ew : (w 0).1 = 0 := by rw [e,start]
      constructor
      · intro h
        by_cases he : i = K
        · subst i
          rw [hf,end7] at h
          contradiction
        have : i = 0 := by
          by_contra hn
          exact (hw i (by omega)).2.2.2.2 (by omega) h
        exact ⟨0,by omega,by simp [this]⟩
      · rintro ⟨u,hu,hu'⟩
        have : u = 0 := by omega
        subst u
        simpa [hu'] using ew
  | of_succ s hs ih =>
    obtain ⟨z,hz,hf,hz',h0⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨w,ew,el,hw⟩ := step s le_rfl hs
    let y := fun i => if i < L then w i else z (i-L)
    have eq : N-s = N-(s+1)+1 := by omega
    have tot : (N-s)*L+K = (N-(s+1))*L+K+L := by rw [eq,Nat.succ_mul];omega
    have left (i) (hi : i ≤ L) : y i = w i := by
      unfold y
      split
      · rfl
      · have : i = L := by omega
        subst i
        rw [Nat.sub_self,el]
        simpa using hz (s+1) le_rfl hs
    refine ⟨y,?_,?_,?_,?_⟩
    · intro t ht ht'
      by_cases e : t = s
      · subst t;simpa using (left 0 (by omega)).trans ew
      · have et : (t-s)*L = (t-(s+1))*L+L := by rw [show t-s=t-(s+1)+1 by omega,Nat.succ_mul]
        unfold y
        rw [et,if_neg (by omega),Nat.add_sub_cancel_right]
        exact hz t (by omega) ht'
    · unfold y
      rw [tot,if_neg (by omega),Nat.add_sub_cancel_right,hf]
    · intro i hi
      by_cases h : i < L
      · rw [left i (Nat.le_of_lt h),left (i+1) h]
        obtain ⟨a,b,c,d,_⟩ := hw i h
        exact ⟨a,b,c,d⟩
      · unfold y
        rw [if_neg h,if_neg (by omega : ¬ i+1 < L),show i+1-L=i-L+1 by omega]
        exact hz' (i-L) (by omega)
    · intro i hi
      by_cases h : i < L
      · rw [left i (Nat.le_of_lt h)]
        constructor
        · intro e
          have : i = 0 := by
            by_contra hn
            exact (hw i h).2.2.2.2 (by omega) e
          exact ⟨0,by omega,by simp [this]⟩
        · rintro ⟨_|u,_,hu⟩
          · rw [hu,Nat.zero_mul,ew,start]
          · rw [Nat.succ_mul] at hu;omega
      · unfold y
        rw [if_neg h,h0 (i-L) (by omega)]
        constructor
        · rintro ⟨u,hu,e⟩
          exact ⟨u+1,by omega,by rw [Nat.succ_mul];omega⟩
        · rintro ⟨_|u,hu,e⟩
          · rw [Nat.zero_mul] at e;omega
          · exact ⟨u,by omega,by rw [e,Nat.succ_mul,Nat.add_sub_cancel_right]⟩
theorem tapeFacts (b : Bool) (o : ℤ) (n j : ℕ) (f : ℤ → Bool) (hj : 1 ≤ j) (hn : j < n)
  (hf : f (o+n) = false) :
    let N := n-j-1
    let r := fun t : ℕ => o + (↑(t+j-1-t % j : ℕ) : ℤ)
    let y := fun t : ℕ => o + ((t+j:ℕ):ℤ)
    let tape := fun (t : ℕ) (i : ℤ) =>
      if o ≤ i ∧ i < o+n then
        (if i < o+t then b else decide (i ≠ r t ∧ i ≠ y t)) else f i
    let out := fun i : ℤ => if o ≤ i ∧ i < o+n then
      (if i < o+N then b else decide (i ≠ o+N ∧ i ≠
         (if j ∣ n then y N else r N))) else f i
    (∀ t : ℕ, t ≤ N →
      o+t ≤ r t ∧ r t < y t ∧
      (∀ i : ℤ, o+t ≤ i → i ≤ y t → tape t i = decide (i ≠ r t ∧ i ≠ y t))) ∧
    (∀ t : ℕ, t < N → tape t (y t + 1) = true ∧
      after b (tape t) (o+t) (r t) (y t) = tape (t+1)) ∧
    tape N (y N + 1) = false ∧
    mid (tape N) (o+N) (r N) (y N) = out ∧
    (out (y N) = false ↔ j ∣ n) := by
  intro N r y tape out
  have bounds (t : ℕ) : o+t ≤ r t ∧ r t < y t := by
    have := Nat.mod_lt t hj
    unfold r y
    omega
  have nextR (t : ℕ) : r (t+1) = if o+t = r t then y t else r t := by
    have ht := Nat.mod_lt t hj
    unfold r y
    rw [← Nat.mod_add_mod]
    split
    · rw [show t % j+1 = j by omega,Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (show t % j+1 < j by omega)]
      omega
  have last : o+N = r N ↔ j ∣ n := by
    have eq : n=N+1+j := by unfold N; omega
    have h := Nat.mod_lt N hj
    have em : n % j = (N % j+1) % j := by
      conv => lhs; rw [eq,Nat.add_mod_right,← Nat.mod_add_mod]
    rw [Nat.dvd_iff_mod_eq_zero,em]
    unfold r
    by_cases e : N % j+1=j
    · rw [e,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (show N % j+1 < j by omega)]; omega
  have ends : y N + 1 = o+n := by unfold y N; omega
  have inc (t : ℕ) : y (t+1) = y t + 1 := by unfold y; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨(bounds t).1,(bounds t).2,?_⟩
    intro i hi hi'
    have : y t < o+n := by unfold y; unfold N at ht; omega
    unfold tape
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  · intro t ht
    obtain ⟨a,d⟩ := bounds t
    have e : y t + 1 < o+n := by unfold y; unfold N at ht; omega
    constructor
    · unfold tape
      rw [ite_eq_left (by omega),ite_eq_right (by omega)]
      exact decide_eq_true (by constructor <;> omega)
    funext i
    unfold after mid put tape
    rw [nextR,inc]
    by_cases c : i = o+t
    · rw [ite_eq_left c,ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [ite_eq_right c]
    by_cases l : i = y t+1
    · rw [ite_eq_left l, ite_eq_left (by omega),ite_eq_right (by omega)]
      simp [l]
    rw [ite_eq_right l]
    by_cases u : i = y t
    · rw [ite_eq_left u,ite_eq_left (by omega),ite_eq_right (by omega)]
      split <;> congr 1 <;> apply propext <;> omega
    rw [ite_eq_right u,ite_eq_right c]
    split
    · split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
        split <;> congr 1 <;> apply propext <;> omega
    · rfl
  · unfold tape
    rw [ends,ite_eq_right (by omega),hf]
  · obtain ⟨a,d⟩ := bounds N
    funext i
    unfold mid put tape out
    have fix : (if j ∣ n then y N else r N) = (if o+N = r N then y N else r N) := by split <;> split <;> first | rfl | exact False.elim (by tauto)
    rw [fix]
    by_cases u : i = y N
    · rw [ite_eq_left u,ite_eq_left (by omega),ite_eq_right (by omega)]
      split <;> congr 1 <;> apply propext <;> omega
    rw [ite_eq_right u]
    by_cases c : i = o+N
    · rw [ite_eq_left c,ite_eq_left (by omega),ite_eq_right (by omega)]
      simp [c]
    rw [ite_eq_right c]
    split
    · split
      · rfl
      · split <;> congr 1 <;> apply propext <;> omega
    · rfl
  · obtain ⟨a,d⟩ := bounds N
    unfold out
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]
    split <;> simp [*] <;> omega
end MWin
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.TmMovingWindowDivisor : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)) (b : Bool),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (bit dir : Bool) (s : Fin 18) => some (bit,dir,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    T 0 false = a false true 1 → T 0 true = a false true 2 →
    T 1 false = a false true 4 → T 1 true = a true true 1 →
    T 2 false = a false true 3 → T 2 true = a true true 2 →
    T 3 false = a true true 4 → T 3 true = a true true 3 →
    T 4 false = a false false 7 → T 4 true = a false false 5 →
    T 5 false = a false false 6 → T 5 true = a true false 5 →
    T 6 false = a b true 0 → T 6 true = a true false 6 →
    ∀ (o : ℤ) (n j s : ℕ) (f : ℤ → Bool),
    1 ≤ j → j < n → s ≤ n-j-1 → f (o+n) = false →
    let N := n-j-1
    let r := fun t : ℕ => o + (↑(t+j-1-t % j : ℕ) : ℤ)
    let y := fun t : ℕ => o + ((t+j:ℕ):ℤ)
    let tape := fun (t : ℕ) (i : ℤ) =>
      if o ≤ i ∧ i < o+n then
        (if i < o+t then b else decide (i ≠ r t ∧ i ≠ y t)) else f i
    let land := fun t : ℕ => ((0,o+t,tape t) : Z)
    let total := (N-s)*(2*j+3)+j+2
    let out := fun i : ℤ => if o ≤ i ∧ i < o+n then
      (if i < o+N then b else decide (i ≠ o+N ∧ i ≠
         (if j ∣ n then y N else r N))) else f i
    ∃ z : ℕ → Z,
      (∀ t, s ≤ t → t ≤ N → z ((t-s)*(2*j+3)) = land t) ∧
      z total = (7,y N,out) ∧ (out (y N) = false ↔ j ∣ n) ∧
      (∀ i < total, tick (z i) = some (z (i+1)) ∧
        o+s ≤ (z i).2.1 ∧ (z i).2.1 ≤ o+n ∧ (z i).1 ≠ 7) ∧
      (∀ i ≤ total, (z i).1 = 0 ↔ ∃ u ≤ N-s, i = u*(2*j+3))) := by
  classical
  intro T b Z a tick a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 o n j s f hj hn hs hf N r y tape land total out
  obtain ⟨facts,trans,hfalse,hout,divides⟩ := MWin.tapeFacts b o n j f hj hn hf
  change MWin.mid (tape N) (o+N) (r N) (y N) = out at hout
  change tape N (y N+1) = false at hfalse
  have wall (t : ℕ) (ht : t ≤ N) : y t + 1 ≤ o+n := by unfold y;unfold N at ht;omega
  have len (t : ℕ) : (y t - (o+t)).toNat = j := by unfold y;omega
  have phase (t : ℕ) (st : s ≤ t) (ht : t ≤ N) :
      MWin.seg T (o+s) (o+n) (land t) (4,y t+1,MWin.mid (tape t) (o+t) (r t) (y t)) (j+1) := by
    obtain ⟨u,v,w⟩ := facts t ht
    have p := MWin.outward (T:=T) a0 a1 b0 b1 c0 c1 d0 d1 (show o+s ≤ o+t by omega) u v (wall t ht) w
    rwa [len] at p
  have cycle (t : ℕ) (st : s ≤ t) (ht : t < N) :
      MWin.seg T (o+s) (o+n) (land t) (land (t+1)) (2*j+3) := by
    obtain ⟨u,v,w⟩ := facts t ht.le
    obtain ⟨bit,next⟩ := trans t ht
    have p := MWin.inward (T:=T) (b:=b) e1 f0 f1 g0 g1 (show o+s ≤ o+t by omega) u v (wall t ht.le) w bit
    rw [len,next,show o+(t:ℤ)+1=o+((t+1:ℕ):ℤ) by omega] at p
    rw [show 2*j+3=j+1+(j+2) by omega]
    exact MWin.append (phase t st ht.le) p (by dsimp;decide)
  have last : MWin.seg T (o+s) (o+n) (land N) (7,y N,out) (j+2) := by
    have p := phase N hs le_rfl
    rw [hout] at p
    have hbit : out (y N+1) = false := by
      have l := (facts N le_rfl).1
      have h := (facts N le_rfl).2.1
      rw [←hout]
      simp [MWin.mid,MWin.put,hfalse,show y N+1 ≠ o+N by unfold y;omega]
    have q := MWin.step (T:=T) (s:=4) (p:=y N+1) (f:=out) (t:=7) (b:=false) (r:=false)
      (by rw [hbit];exact e0)
      (show o+s ≤ y N+1 by unfold y;omega) (wall N le_rfl) (by decide)
    rw [MWin.same hbit] at q
    have z : MWin.seg T (o+s) (o+n) (4,y N+1,out) (7,y N,out) 1 := by simpa using q
    have doneStep := MWin.append p z (by dsimp;decide)
    exact doneStep
  obtain ⟨w,h1,h2,h3,h4⟩ := MWin.join T (o+s) (o+n) s N (2*j+3) (j+2) land (7,y N,out)
    hs (by omega) (by omega) rfl (fun _ => rfl) cycle last
  exact ⟨w,h1,h2,divides,h3,h4⟩
