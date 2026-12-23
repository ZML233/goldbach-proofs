import Mathlib
namespace AClock
abbrev Z := Fin 18 × ℤ × (ℤ → Bool)
abbrev Mach := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def tick (T : Mach) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def seg (T : Mach) (sp : Bool) (lo hi : ℤ) (x y : Z) (k : ℕ) : Prop :=
  ∃ w : ℕ → Z, w 0 = x ∧ w k = y ∧ ∀ i : ℕ, i < k →
    tick T (w i) = some (w (i+1)) ∧ lo ≤ (w i).2.1 ∧ (w i).2.1 ≤ hi ∧ (w i).1 ≠ 14 ∧ ((w i).1 = (if sp then 10 else 15) → (w i).2.2 (w i).2.1 = true)
def put (f : ℤ → Bool) (x : ℤ) (b : Bool) := fun i => if i = x then b else f i
variable {sp : Bool} {T : Mach} {l h : ℤ}
theorem append {a b c : Z} {m n : ℕ} (p : seg T sp l h a b m) (q : seg T sp l h b c n) :
    seg T sp l h a c (m+n) := by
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
    exact q (j-m) (by omega)
end AClock
open AClock
namespace AClock
variable {sp : Bool} {T : Mach} {l h : ℤ}
theorem step {p : ℤ} {f : ℤ → Bool} {s t : Fin 18} {b r : Bool}
    (ht : T s (f p) = some (b,r,t)) (hl : l ≤ p) (hh : p ≤ h) (hs : s ≠ 14) (hz : s ≠ (if sp then 10 else 15) ∨ f p = true) :
    seg T sp l h (s,p,f) (t,p+(if r then 1 else -1),put f p b) 1 := by
  refine ⟨fun i => if i=0 then (s,p,f) else (t,p+(if r then 1 else -1),put f p b),rfl,rfl,?_⟩
  intro j hj
  have : j=0 := by omega
  subst j
  exact ⟨by simp [tick,ht];rfl,hl,hh,hs,fun e => hz.resolve_left (not_not.mpr e)⟩
def fill (f : ℤ → Bool) (x y : ℤ) (b : Bool) := fun i => if x ≤ i ∧ i ≤ y then b else f i
theorem forward {s : Fin 18} {x y : ℤ} {f : ℤ → Bool} {r w : Bool}
    (ht : T s r = some (w,true,s)) (hs : s ≠ 14) (hz : s ≠ (if sp then 10 else 15))
    (hl : l ≤ x) (hh : y ≤ h) (hx : x ≤ y) (hf : ∀ i, x ≤ i → i ≤ y-1 → f i = r) :
    seg T sp l h (s,x,f) (s,y,fill f (x) (y-1) w) (y-x).toNat := by
  refine ⟨fun j => (s,x+j,fill f (x) (x+j-1) w), ?_, ?_, ?_⟩
  · simp only [Int.natCast_zero,add_zero,sub_zero,Prod.mk.injEq,true_and]
    funext i; unfold fill; split <;> first | rfl | omega
  · dsimp only
    rw [show x+((y-x).toNat : ℤ) = y by omega]
  intro j hj
  refine ⟨?_,by dsimp; omega,by dsimp; omega,hs,fun e => (hz e).elim⟩
  have e : fill f (x) (x+j-1) w (x+j) = r := by
    unfold fill; rw [if_neg (by omega)]; exact hf _ (by omega) (by omega)
  simp only [tick,e,ht,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  refine ⟨by simp; omega, ?_⟩
  funext i; unfold fill; split_ifs <;> first | rfl | omega
theorem back {s : Fin 18} {x y : ℤ} {f : ℤ → Bool} {r w : Bool}
    (ht : T s r = some (w,false,s)) (hs : s ≠ 14) (hz : s ≠ (if sp then 10 else 15))
    (hl : l ≤ x) (hh : y ≤ h) (hx : x ≤ y) (hf : ∀ i, x+1 ≤ i → i ≤ y → f i = r) :
    seg T sp l h (s,y,f) (s,x,fill f (x+1) (y) w) (y-x).toNat := by
  refine ⟨fun j => (s,y-j,fill f (y-j+1) (y) w), ?_, ?_, ?_⟩
  · simp only [Int.natCast_zero,add_zero,sub_zero,Prod.mk.injEq,true_and]
    funext i; unfold fill; split <;> first | rfl | omega
  · dsimp only
    rw [show y-((y-x).toNat : ℤ) = x by omega]
  intro j hj
  refine ⟨?_,by dsimp; omega,by dsimp; omega,hs,fun e => (hz e).elim⟩
  have e : fill f (y-j+1) (y) w (y-j) = r := by
    unfold fill; rw [if_neg (by omega)]; exact hf _ (by omega) (by omega)
  simp only [tick,e,ht,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  refine ⟨by simp; omega, ?_⟩
  funext i; unfold fill; split_ifs <;> first | rfl | omega

theorem branch {p : Prop} [Decidable p] {x y z : Bool} (h : p → x=z) (k : ¬p → y=z) :
    (if p then x else y) = z := by split <;> [apply h; apply k] <;> assumption
end AClock
open AClock
set_option maxHeartbeats 6000000 in
theorem Conjectures.Goldbach.TmDelayedDivisorPorts : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ r sparse mark : Bool,
    T 14 true = a false true 15 → T 15 true = a true true 2 →
    T 2 true = a true true 3 → T 3 false = a mark true 14 →
    T 3 true = a (!r) true 8 → T 8 false = a false false 0 →
    T 0 r = a true false 0 → T 0 (!r) = a sparse false 4 →
    T 4 false = a (!sparse) false 4 → T 4 true = a (!sparse) false 10 →
    T 10 true = a true true (if sparse then 16 else 10) →
    (sparse = true → T 16 false = a true true 16 ∧ T 16 true = a true true 3) →
    (sparse = false → T 10 false = a true false 15) →
    let steps := fun (j x z s : ℕ) => ∑ i ∈ Finset.range s,
      (2*(z+i)+2*((x+i) % j)+7)
    let panel := fun (b : ℤ) (f : ℤ → Bool) (j x z m s : ℕ) =>
      fun i : ℤ => if b ≤ i ∧ i < b+j+z+2+m then
        if i ≤ b+j then decide (b < i ∧ i ≤ b+↑(j-(x+s) % j)) else
        if i=b+j+1 then !r else if i < b+j+z+2+s then r else true
        else f i
    ∀ (b : ℤ) (f : ℤ → Bool) (n : ℕ), 2 ≤ n → f (b+n+1) = false →
    (sparse = false → f (b-1) = false) →
    let band := fun g : ℤ → Bool => fun i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let good := fun (v : ℕ → Z) i =>
      tick (v i) = some (v (i+1)) ∧ b ≤ (v i).2.1 ∧ (v i).2.1 ≤ b+n+1
    let s := fun j : ℕ => n-j-1
    (∀ j : ℕ, 2 ≤ j → j < n →
      ∃ v : ℕ → Z,
        (∀ l ≤ s j, v (steps j 0 0 l) = (8,b+j+2+l,panel b f j 0 0 (s j) l)) ∧
        ∀ i < steps j 0 0 (s j), good v i ∧
          (v i).1 ∈ ({1,5,6,7,8,11,12,16,17} : Finset (Fin 18))) →
    let y := fun j : ℕ => (s j) % j
    let h := fun j : ℕ => j-y j-1
    let fee := fun j : ℕ => 1+steps j 0 0 (s j)+(n-j)+1+y j+1
    let start := fun l : ℕ => 3+∑ j ∈ Finset.Ico 2 l,
      (fee j+y j+(if sparse then 3 else 5))
    let ready := fun j : ℕ => ((3,b+j+1,band (fun i => decide (b < i))) : Z)
    let cut := fun j : ℕ => ((10,b+↑(h j),band (fun i =>
      if sparse then decide (b < i ∧ (i ≤ b+↑(h j) ∨ b+j < i))
      else decide (b < i ∧ i ≠ b+j+1))) : Z)
    let d := n.minFac
    let t := start d+(if d=n then 1 else fee d+(if sparse then 0 else 1))
    let last := if d=n then ((14,b+n+2,fun i =>
        if i=b+n+1 then mark else band (fun k => decide (b < k)) i) : Z)
      else if sparse then ((10,b,band (fun i => decide (b+d < i))) : Z)
      else ((15,b-1,band (fun i => decide (i ≠ b+d+1))) : Z)
    4 ≤ t ∧ ∃ v : ℕ → Z, v 0 = (14,b,band (fun _ => true)) ∧ v t = last ∧
      (∀ j, 2 ≤ j → j ≤ d → v (start j) = ready j ∧
        (j < n → v (start j + fee j) = cut j)) ∧
      ∀ i < t, good v i ∧ ((v i).1 = 14 ↔ i = 0) ∧
        ((v i).1 = (if sparse then 10 else 15) → (v i).2.2 (v i).2.1 = true)) := by
  intro T Z a tick r sparse mark a14 a15 a2 b3 a3 b8 a0 b0 b4 a4 a10 a16 b10 steps panel b f n hn he hf band good s laps y h fee start ready cut d t last
  have trial (j : ℕ) (hj : 2 ≤ j) (jn : j < n) :
      seg T sparse b (b+n+1) (ready j) (cut j) (fee j) := by
    have sy : s j = n-j-1 := rfl
    have hy : y j < j := Nat.mod_lt _ (by omega)
    have hh : h j = j-y j-1 := rfl
    let P := panel b f j 0 0 (s j)
    have pa : seg T sparse b (b+n+1) (ready j) (8,b+j+2,P 0) 1 := by
      let g := band (fun i => decide (b < i))
      have ee : g (b+j+1) = true := by simp only [g,band];split <;> first | omega | (rw [decide_eq_true_eq];omega)
      have st := step (sp:=sparse) (T:=T) (l:=b) (h:=b+n+1) (s:=3) (p:=b+j+1) (f:=g)
        (by rw [ee];exact a3 : T 3 (g (b+j+1)) = some (!r,true,8)) (by omega) (by omega) (by decide) (Or.inr ee)
      have e : P 0 = put g (b+j+1) (!r) := by
        funext i
        simp only [P,panel,put,g,band,zero_add,Nat.zero_mod,Nat.sub_zero,Nat.cast_zero,add_zero]
        (repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      rw [e,show b+↑j+2=b+↑j+1+1 by omega]
      exact st
    obtain ⟨v,checkpoint,ok⟩ := laps j hj jn
    have pb : seg T sparse b (b+n+1) (8,b+j+2,P 0) (8,b+n+1,P (s j)) (steps j 0 0 (s j)) := by
      refine ⟨v,?_,?_,?_⟩
      · simpa [steps] using checkpoint 0 (Nat.zero_le _)
      · rw [checkpoint _ le_rfl,show b+↑j+2+↑(s j)=b+↑n+1 by omega]

      intro i hi
      obtain ⟨⟨t1,t2,t3⟩,mem⟩ := ok i hi
      refine ⟨t1,t2,t3,?_,fun e => ?_⟩
      · intro e;rw [e] at mem;revert mem;decide
      · exfalso;rw [e] at mem;cases sparse <;> revert mem <;> decide
    let g0 := P (s j)
    have ez : (s j) % j = y j := rfl
    have e0 : g0 (b+n+1) = false := by
      dsimp only [g0,P,panel]; rw [ite_eq_right (by omega),he]
    have z0 := step (sp:=sparse) (T:=T) (l:=b) (h:=b+n+1) (p:=b+n+1) (f:=g0) (s:=8) (b:=false) (r:=false) (t:=0)
      (by rw [e0]; exact b8) (by omega) (by omega) (by decide) (Or.inl (by split <;> decide))
    rw [show b+↑n+1+(if false=true then (1:ℤ) else -1)=b+↑n by simp <;> omega] at z0
    let g1 := put g0 (b+n+1) false
    have z1 := back (sp:=sparse) (T:=T) (l:=b) (h:=b+n+1) (x:=b+j+1) (y:=b+n) (f:=g1) a0
      (by decide) (by split <;> decide) (by omega) (by omega) (by omega) (by
        intro i il ir;dsimp only [g1,g0,put,P,panel];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he])))
    let g2 := fill g1 (b+j+1+1) (b+n) true
    have e2 : g2 (b+j+1) = !r := by
      dsimp only [g2,g1,g0,fill,put,P,panel];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
    have z2 := step (sp:=sparse) (T:=T) (l:=b) (h:=b+n+1) (p:=b+j+1) (f:=g2) (s:=0) (b:=sparse) (r:=false) (t:=4)
      (by rw [e2]; exact b0) (by omega) (by omega) (by decide) (Or.inl (by split <;> decide))
    rw [show b+↑j+1+(if false=true then (1:ℤ) else -1)=b+↑j by simp <;> omega] at z2
    let g3 := put g2 (b+j+1) sparse
    have z3 := back (sp:=sparse) (T:=T) (l:=b) (h:=b+n+1) (x:=b+↑(h j)+1) (y:=b+j) (f:=g3) b4
      (by decide) (by split <;> decide) (by omega) (by omega) (by omega) (by
        intro i il ir;simp only [g3,g2,g1,g0,fill,put,P,panel,zero_add,ez];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he])))
    let g4 := fill g3 (b+↑(h j)+1+1) (b+j) (!sparse)
    have e4 : g4 (b+↑(h j)+1) = true := by
      simp only [g4,g3,g2,g1,g0,fill,put,P,panel,zero_add,ez];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
    have z4 := step (sp:=sparse) (T:=T) (l:=b) (h:=b+n+1) (p:=b+↑(h j)+1) (f:=g4) (s:=4) (b:=!sparse) (r:=false) (t:=10)
      (by rw [e4]; exact a4) (by omega) (by omega) (by decide) (Or.inl (by split <;> decide))
    rw [show b+↑(h j)+1+(if false=true then (1:ℤ) else -1)=b+↑(h j) by simp <;> omega] at z4
    have chain := append (append (append (append (append (append pa pb) z0) z1) z2) z3) z4
    have finish : cut j = (10,b+↑(h j),put g4 (b+↑(h j)+1) (!sparse)) := by
      unfold cut
      congr 2
      funext i
      cases sparse <;> simp only [band,g4,g3,g2,g1,g0,fill,put,P,panel,zero_add,ez,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
    rw [finish]
    unfold fee
    convert chain using 1 <;> first | rfl | omega
  have mh (j : ℕ) (hj : 2 ≤ j) (jn : j < n) : h j = 0 ↔ j ∣ n := by
    have e : n = (s j / j + 1)*j + y j + 1 := by
      have r := Nat.mod_add_div (s j) j
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]
      unfold y;unfold s at r ⊢
      omega
    have r := Nat.mod_lt (s j) (by omega : 0 < j)
    have r' : y j < j := r
    rw [e,add_assoc,Nat.dvd_add_right (dvd_mul_left _ _)]
    unfold h
    constructor
    · intro l;rw [show y j+1=j by omega]
    · intro l;have := Nat.le_of_dvd (by omega) l;omega
  have next (j : ℕ) (hj : 2 ≤ j) (jd : j < d) :
      seg T sparse b (b+n+1) (cut j) (ready (j+1)) (y j+(if sparse then 3 else 5)) := by
    have jn := jd.trans_le (Nat.minFac_le (by omega : 0 < n))
    have np : h j ≠ 0 := fun e => (Nat.not_le.mpr jd) (Nat.minFac_le_of_dvd hj ((mh j hj jn).mp e))
    have hh : h j = j-y j-1 := rfl
    cases sp : sparse
    · let g := band (fun i => decide (b < i ∧ i ≠ b+j+1))
      have t0 := forward (sp:=false) (T:=T) (l:=b) (h:=b+n+1) (f:=g) (x:=b+↑(h j)) (y:=b+j+1)
        (show T 10 true = some (true,true,10) by simpa [a,sp] using a10) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by intro i il ir;dsimp only [g,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he])))
      let g1 := fill g (b+↑(h j)) (b+j+1-1) true
      have e1 : g1 (b+j+1) = false := by dsimp only [g1,fill,g,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      have t1 := step (sp:=false) (T:=T) (l:=b) (h:=b+n+1) (p:=b+j+1) (f:=g1) (s:=10) (b:=true) (r:=false) (t:=15)
        (by rw [e1];exact b10 sp) (by omega) (by omega) (by decide) (Or.inl (by decide))
      rw [show b+↑j+1+(if false=true then (1:ℤ) else -1)=b+↑j by simp <;> omega] at t1
      let g2 := put g1 (b+j+1) true
      have e2 : g2 (b+j) = true := by dsimp only [g2,g1,fill,put,g,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      have t2 := step (sp:=false) (T:=T) (l:=b) (h:=b+n+1) (p:=b+j) (f:=g2) (s:=15) (b:=true) (r:=true) (t:=2)
        (by rw [e2];exact a15) (by omega) (by omega) (by decide) (Or.inr e2)
      let g3 := put g2 (b+j) true
      have e3 : g3 (b+j+1) = true := by dsimp only [g3,g2,put];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      have t3 := step (sp:=false) (T:=T) (l:=b) (h:=b+n+1) (p:=b+j+1) (f:=g3) (s:=2) (b:=true) (r:=true) (t:=3)
        (by rw [e3];exact a2) (by omega) (by omega) (by decide) (Or.inr e3)
      have t4 := append (append (append t0 t1) t2) t3
      have z : put g3 (b+j+1) true = band (fun i => decide (b < i)) := by
        funext i;dsimp only [g3,g2,g1,g,fill,put,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      rw [z] at t4
      simp only [cut,ready,sp,Bool.false_eq_true,ite_false,Int.natCast_add,Int.natCast_one,← add_assoc]
      convert t4 using 1 <;> first | rfl | omega | (congr 2 <;> omega)
    · let g := band (fun i => decide (b < i ∧ (i ≤ b+↑(h j) ∨ b+j < i)))
      have e0 : g (b+↑(h j)) = true := by dsimp only [g,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      have t0 := step (sp:=true) (T:=T) (l:=b) (h:=b+n+1) (p:=b+↑(h j)) (f:=g) (s:=10) (b:=true) (r:=true) (t:=16)
        (by rw [e0];simpa [sp,a] using a10) (by omega) (by omega) (by decide) (Or.inr e0)
      let g1 := put g (b+↑(h j)) true
      have t1 := forward (sp:=true) (T:=T) (l:=b) (h:=b+n+1) (f:=g1) (x:=b+↑(h j)+1) (y:=b+j+1)
        (a16 sp).1 (by decide) (by decide)
        (by omega) (by omega) (by omega) (by intro i il ir;dsimp only [g1,g,put,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he])))
      let g2 := fill g1 (b+↑(h j)+1) (b+j+1-1) true
      have e2 : g2 (b+j+1) = true := by dsimp only [g2,g1,fill,put,g,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      have t2 := step (sp:=true) (T:=T) (l:=b) (h:=b+n+1) (p:=b+j+1) (f:=g2) (s:=16) (b:=true) (r:=true) (t:=3)
        (by rw [e2];exact (a16 sp).2) (by omega) (by omega) (by decide) (Or.inr e2)
      have t4 := append (append t0 t1) t2
      have z : put g2 (b+j+1) true = band (fun i => decide (b < i)) := by
        funext i;dsimp only [g2,g1,g,fill,put,band];(repeat' first | (with_reducible rfl) | omega | (apply decide_eq_decide.mpr; omega) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | (rw [show i = b+↑n+1 by omega, he]))
      rw [z] at t4
      simp only [cut,ready,sp,ite_true,Int.natCast_add,Int.natCast_one,← add_assoc]
      convert t4 using 1 <;> first | rfl | omega | (congr 2 <;> omega)
  have finish (hd : d < n) :
      seg T sparse b (b+n+1) (cut d) last (if sparse then 0 else 1) := by
    have hd2 : 2 ≤ d := Nat.minFac_prime (by omega : n ≠ 1) |>.two_le
    have hz : h d = 0 := (mh d hd2 hd).mpr (Nat.minFac_dvd n)
    by_cases sp : sparse = true
    · have eq : cut d = last := by
        simp only [cut,last,sp,hz,Int.natCast_zero,add_zero,if_true,if_neg hd.ne]
        congr 2
        funext i
        dsimp only [band]
        split
        · apply decide_eq_decide.mpr;omega
        · rfl
      rw [eq,if_pos sp]
      exact ⟨fun _ => last,rfl,rfl,by intro i hi;omega⟩
    · have sf : sparse = false := Bool.eq_false_iff.mpr sp
      let g := band (fun i => decide (b < i ∧ i ≠ b+d+1))
      have eg : g b = false := by simp [g,band]
      have st := step (sp:=false) (T:=T) (l:=b) (h:=b+n+1) (p:=b) (f:=g) (s:=10) (b:=true) (r:=false) (t:=15)
        (by rw [eg];exact b10 sf) (by omega) (by omega) (by decide) (Or.inl (by decide))
      have eq : put g b true = band (fun i => decide (i ≠ b+d+1)) := by
        funext i
        dsimp only [g,band,put]
        split
        · rename_i e;subst i
          rw [if_pos (by omega),decide_eq_true (by omega)]
        · split
          · apply decide_eq_decide.mpr;omega
          · rfl
      rw [eq] at st
      simp only [cut,last,hz,Int.natCast_zero,add_zero,if_neg sp,if_neg hd.ne,sf,Bool.false_eq_true,ite_false,sub_eq_add_neg] at st ⊢
      exact st
  have d2 : 2 ≤ d := Nat.minFac_prime (by omega : n ≠ 1) |>.two_le
  have dn : d ≤ n := Nat.minFac_le (by omega : 0 < n)
  let g := band (fun i => decide (b < i))
  let init : AClock.Z := (15,b+1,g)
  have p0 : AClock.tick T (14,b,band (fun _ => true)) = some init := by
    have z : band (fun _ => true) b = true := by simp [band]
    simp only [AClock.tick,z,a14,a,Option.map_some,init,Option.some.injEq,Prod.mk.injEq,ite_true,true_and]
    funext i
    unfold g band
    split_ifs <;> simp <;> omega
  have rd (i : ℤ) (il : b < i) (ir : i ≤ b+n) : g i = true := by simp [g,band,il.le,ir,il]
  have keep (i : ℤ) (il : b < i) (ir : i ≤ b+n) : put g i true = g := by
    funext q
    unfold put;split
    · subst q;exact (rd _ il ir).symm
    rfl
  have p15 : seg T sparse b (b+n+1) init (2,b+2,g) 1 := by
    have e := AClock.step (sp:=sparse) (T:=T) (s:=15) (t:=2) (b:=true) (r:=true)
      (l:=b) (h:=b+n+1) (p:=b+1) (f:=g) (by rw [rd _ (by omega) (by omega)];exact a15)
      (by omega) (by omega) (by decide) (Or.inr (rd _ (by omega) (by omega)))
    rw [keep _ (by omega) (by omega),ite_eq_left (show true=true from rfl),show b+1+1=b+2 by omega] at e
    exact e
  have p2 : seg T sparse b (b+n+1) (2,b+2,g) (ready 2) 1 := by
    have e := AClock.step (sp:=sparse) (T:=T) (s:=2) (t:=3) (b:=true) (r:=true)
      (l:=b) (h:=b+n+1) (p:=b+2) (f:=g) (by rw [rd _ (by omega) (by omega)];exact a2)
      (by omega) (by omega) (by decide) (Or.inr (rd _ (by omega) (by omega)))
    rw [keep _ (by omega) (by omega),ite_eq_left (show true=true from rfl)] at e
    simpa only [ready,Nat.cast_ofNat] using e
  have inc (j : ℕ) (hj : 2 ≤ j) : start (j+1) = start j + (fee j+y j+(if sparse then 3 else 5)) := by
    unfold start
    have a : Finset.Ico 2 (j+1) = insert j (Finset.Ico 2 j) := by
      ext i;simp;omega
    rw [a,Finset.sum_insert (by simp)]
    omega
  have start2 : start 2 = 3 := by simp [start]
  have pre (j : ℕ) (hj : 2 ≤ j) (jd : j ≤ d) :
      seg T sparse b (b+n+1) init (ready j) (start j - 1) := by
    induction j,hj using Nat.le_induction with
    | base => rw [start2];exact AClock.append p15 p2
    | succ j hj ih =>
      have a := AClock.append (AClock.append (ih (by omega)) (trial j hj (by omega))) (next j hj jd)
      have ge : 3 ≤ start j := by unfold start;omega
      rw [inc _ hj,show start j + (fee j+y j+(if sparse then 3 else 5))-1 =
        start j-1+fee j+(y j+(if sparse then 3 else 5)) by omega]
      exact a
  have sd : 3 ≤ start d := by unfold start;omega
  have feeP (j : ℕ) : 1 ≤ fee j := by unfold fee;omega
  have t4 : 4 ≤ t := by unfold t; split <;> have := feeP d <;> omega
  have full : seg T sparse b (b+n+1) init last (t-1) := by
    have aa := pre d d2 le_rfl
    by_cases de : d=n
    · have lastS : seg T sparse b (b+n+1) (ready d) last 1 := by
        have e : g (b+n+1) = false := by simp [g,band,he]
        have e1 := AClock.step (sp:=sparse) (T:=T) (s:=3) (t:=14) (b:=mark) (r:=true)
          (l:=b) (h:=b+n+1) (p:=b+n+1) (f:=g) (by rw [e];exact b3)
          (by omega) le_rfl (by decide) (Or.inl (by split <;> decide))
        unfold last ready
        rw [ite_eq_left de,de]
        rw [ite_eq_left (show true=true from rfl),show b+n+1+1=b+n+2 by omega] at e1
        exact e1
      have et : t-1 = start d-1+1 := by unfold t;rw [ite_eq_left de];omega
      rw [et];exact AClock.append aa lastS
    have lt : d<n := by omega
    have et : t-1 = start d-1 + fee d + (if sparse then 0 else 1) := by
      unfold t;rw [ite_eq_right de];omega
    rw [et]
    exact AClock.append (AClock.append aa (trial d d2 lt)) (finish lt)
  obtain ⟨v,v0,vt,ok⟩ := full
  have stable (z : AClock.Z) (q : ℕ) (h1 : 1 ≤ q) (hq : q ≤ t)
      (hz : seg T sparse b (b+n+1) init z (q-1)) : v (q-1) = z := by
    obtain ⟨w,w0,wq,ok'⟩ := hz
    have same (i : ℕ) (hi : i ≤ q-1) : v i = w i := by
      induction i with
      | zero => exact v0.trans w0.symm
      | succ i ih =>
        have a := (ok i (by omega)).1
        rw [ih (by omega)] at a
        exact Option.some.inj (a.symm.trans (ok' i (by omega)).1)
    exact (same _ le_rfl).trans wq
  have mono (j : ℕ) (hj : 2 ≤ j) (p : ℕ) (jp : j ≤ p) : start j ≤ start p := by
    induction p,jp using Nat.le_induction with
    | base => exact le_rfl
    | succ p hp ih => rw [inc p (by omega)];omega
  refine ⟨t4,fun i => if i=0 then (14,b,band (fun _ => true)) else v (i-1),rfl,?_,?_,?_⟩
  · exact (ite_eq_right (by omega : t ≠ 0)).trans vt
  · intro j hj jd
    have sj : 3 ≤ start j := by unfold start;omega
    have sd' : start d ≤ t := by unfold t;omega
    have u := pre j hj jd
    simp only [ite_eq_right (show start j ≠ 0 by omega),
      ite_eq_right (show start j + fee j ≠ 0 by omega)]
    refine ⟨stable _ _ (by omega) ((mono j hj d jd).trans sd') u,?_⟩
    intro jn
    have l : start j + fee j ≤ t := by
      by_cases e : j=d
      · rw [e];unfold t;rw [ite_eq_right (by omega : d ≠ n)];omega
      have a := mono (j+1) (by omega) d (by omega)
      rw [inc j hj] at a
      omega
    apply stable _ _ (by omega) l
    rw [show start j + fee j -1=start j-1+fee j by omega]
    exact AClock.append u (trial j hj jn)
  · intro i hi
    by_cases iz : i=0
    · subst i
      simp only [good,ite_true,show (0:ℕ)+1≠0 by decide,ite_false,Nat.add_sub_cancel,v0]
      exact ⟨⟨p0,le_rfl,by omega⟩,by simp,fun e => by change (14:Fin 18) = _ at e; split at e <;> contradiction⟩
    simp only [good,ite_eq_right iz,ite_eq_right (show i+1≠0 by omega),Nat.add_sub_cancel]
    obtain ⟨a,c,e,r,u⟩ := ok (i-1) (by omega)
    rw [show i-1+1=i by omega] at a
    exact ⟨⟨a,c,e⟩,iff_of_false r iz,u⟩
