import Mathlib

/- Restart the padded divisor sweep by two bounded machine segments. -/

section
namespace DR
abbrev TM := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
abbrev Z := Fin 18 × ℤ × (ℤ → Bool)
def a (b r : Bool) (s : Fin 18) := some (b,r,s)
def tick (T : TM) (z : Z) :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def seg (T : TM) (inner : Bool) (l h : ℤ) (c z : Z) (k : ℕ) :=
  ∃ w : ℕ → Z, w 0 = c ∧ w k = z ∧ ∀ j : ℕ, j < k →
    let u := w j
    tick T u = some (w (j+1)) ∧ l ≤ u.2.1 ∧ u.2.1 ≤ h ∧
      u.1 ≠ 3 ∧ (inner = true → u.1 ≠ 10)
def m (b : ℤ) (n j : ℕ) := b+((n-j:ℕ):ℤ)
def rem (n j : ℕ) := (n-j) % j
def work (n j s : ℕ) :=
  (∑ t ∈ Finset.Ico s (n-j),
    (2*t+2*(t % j)+7+(if t % j+1=j then j+2 else 0))) + rem n j + 2*(n-j+1) + 3
def band (w : Bool) (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j s : ℕ) (i : ℤ) :=
  if b-1 ≤ i ∧ i ≤ b+n then
    let h := m b n j+1+(s % j:ℕ)
    decide (i ≠ m b n j-s-1 ∧ i ≠ h ∧
      (if w then i ≠ m b n j else i ≤ m b n j ∨ h < i))
  else f i
def enter (w : Bool) (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j s : ℕ) : Z :=
  (6,m b n j+(s % j:ℕ),band w b n f j s)
def exit (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j : ℕ) : Z :=
  (10,m b n j+1,fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
    decide (i ≠ m b n j ∧ i ≠ m b n j+1+(rem n j:ℤ)) else f i)
def done (x : Bool) (b : ℤ) (n : ℕ) (f : ℤ → Bool) (v : ℕ) (i : ℤ) :=
  if b-1 ≤ i ∧ i ≤ b+n then
    (if i = m b n v+1 then x else decide (i ≠ m b n v)) else f i
def mid (w : Bool) (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j : ℕ) : Z :=
  let p := m b n j+1
  (1,p+(rem n j:ℤ)-1,fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
    if i = p then !w else if p < i ∧ i < p+rem n j then w else decide (i ≠ m b n j)
    else f i)
end DR
end

section
namespace DR

private lemma runLeftTick {T : TM} {q q' : Fin 18} {p p' : ℤ} {f g : ℤ → Bool} {v r : Bool}
    (ht : T q (f p) = a v r q') (hp : p + (if r then 1 else -1 : ℤ) = p')
    (hg : ∀ i, (if i = p then v else f i) = g i) :
    tick T (q,p,f) = some (q',p',g) := by
  simp only [tick,ht,a,Option.map_some,hp,funext hg]

theorem left (T : TM) (w : Bool) (h1 : T 1 w = a true false 1)
    (h2 : T 1 (!w) = a (!w) true 12) (h3 : T 12 true = a false false 6)
    (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j : ℕ) (hj : 2 ≤ j) (hjn : j < n) (hr : 0 < rem n j) :
    seg T false (b-2) (b+n+1) (mid w b n f j) (enter w b n f (j-1) 0) (rem n j + 1) := by
  let p := m b n j+1
  let R := rem n j
  have hR : 0 < R := hr
  have hjr : R < j := Nat.mod_lt _ (by omega)
  have hm : p = b+((n-j:ℕ):ℤ)+1 := rfl
  have hm' : m b n (j-1) = p := by unfold m;omega
  let F (t : ℕ) (i : ℤ) := if b-1 ≤ i ∧ i ≤ b+n then
      if i = p then !w else if p < i ∧ i < p+R-t then w else decide (i ≠ m b n j)
    else f i
  let z (t : ℕ) : Z := if t < R then (1,p+R-1-t,F t) else
    if t = R then (12,p+1,F t) else enter w b n f (j-1) 0
  change seg T false _ _ _ _ (R+1)
  refine ⟨z,?_,?_,?_⟩
  · simp [z,F,mid,p,R,hr]
  · simp [z]
  intro t ht
  dsimp only
  by_cases h : t < R
  · rw [show z t = (1,p+R-1-t,F t) from ite_eq_left h]
    refine ⟨?_,by dsimp;omega,by dsimp;omega,by dsimp only;decide,by simp⟩
    by_cases hs : t+1 < R
    · rw [show z (t+1) = (1,p+R-1-(t+1:ℕ),F (t+1)) from ite_eq_left hs]
      refine runLeftTick (v:=true) (r:=false) ?_ (by simp;omega) ?_
      · rw [show F t (p+R-1-t) = w by
          unfold F
          rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]]
        exact h1
      intro i
      have hmp : m b n j = p-1 := by unfold p;omega
      unfold F
      split_ifs <;> first | rfl | omega | exact (decide_eq_true (by omega)).symm
    · have ht' : t+1 = R := by omega
      rw [ht',show z R = (12,p+1,F R) by simp [z]]
      refine runLeftTick (v:=!w) (r:=true) ?_ (by simp;omega) ?_
      · rw [show F t (p+R-1-t) = !w by
          unfold F
          rw [ite_eq_left (by omega),ite_eq_left (by omega)]]
        exact h2
      intro i
      unfold F
      split_ifs <;> first | rfl | omega
  · have ht' : t = R := by omega
    subst t
    rw [show z R = (12,p+1,F R) by simp [z],
      show z (R+1) = enter w b n f (j-1) 0 by simp [z]]
    refine ⟨?_,by dsimp;omega,by dsimp;omega,by dsimp only;decide,by simp⟩
    simp only [enter, Nat.zero_mod,Nat.cast_zero,add_zero,hm']
    refine runLeftTick (v:=false) (r:=false) ?_ (by simp) ?_
    · rw [show F R (p+1) = true by
        unfold F
        rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        exact decide_eq_true (by unfold p;omega)]
      exact h3
    intro i
    have hmp : m b n j = p-1 := by unfold p;omega
    simp only [F,band,Nat.zero_mod,Nat.cast_zero,sub_zero,add_zero,hm',hmp]
    cases w <;> simp only [Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      <;> split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Bool.false_eq_true,true_iff,false_iff]; omega)
end DR
end

section
namespace DR

theorem right (T : TM) (w : Bool) (h1 : T 10 true = a (!w) true 13)
    (h2 : T 13 true = a w true 13) (h3 : T 13 false = a true false 1)
    (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j : ℕ) (hj : 1 ≤ j) (hjn : j < n)
    (hr : 0 < rem n j) :
    seg T false (b-2) (b+n+1) (exit b n f j) (mid w b n f j) (rem n j + 1) := by
  let r := rem n j
  let p := m b n j + 1
  let g (t : ℕ) (i : ℤ) :=
    if p ≤ i ∧ i < p+t then (if i = p then !w else w) else (exit b n f j).2.2 i
  let s (t : ℕ) : Fin 18 := if t = 0 then 10 else 13
  let W (t : ℕ) : Z := if r < t then mid w b n f j else (s t,p+t,g t)
  have hq : r < j := Nat.mod_lt _ hj
  have hp : b ≤ p := by unfold p m; omega
  have hu : p+r ≤ b+n := by unfold p m; omega
  refine ⟨W,?_,?_,?_⟩
  · have hg : g 0 = (exit b n f j).2.2 := by
      funext i
      simp [g]
    simp [W,s,hg,p,exit]
  · exact ite_eq_left (Nat.lt_succ_self r)
  intro t ht
  have ht' : t ≤ r := by omega
  rw [show W t = (s t,p+t,g t) from ite_eq_right (not_lt.mpr ht')]
  dsimp only
  refine ⟨?_,by omega,by omega,by unfold s; split <;> decide,by simp⟩
  have hrw : g t (p+t) = decide (t ≠ r) := by
    have hh : b-1 ≤ p+t ∧ p+t ≤ b+n := by omega
    simp only [g,lt_self_iff_false,and_false,ite_false,exit,ite_eq_left hh,decide_eq_decide]
    omega
  rcases lt_or_eq_of_le ht' with h | rfl
  · have he : T (s t) true = a (if t = 0 then !w else w) true 13 := by
      by_cases h : t = 0 <;> simp [s,h,h1,h2]
    simp only [tick,hrw,decide_eq_true h.ne,he,a,Option.map_some,ite_true,
      W,ite_eq_right (show ¬ r < t+1 by omega)]
    refine congrArg some (Prod.ext (by simp [s]) (Prod.ext (by dsimp; omega) ?_))
    funext i
    dsimp only [g]
    split_ifs <;> first | rfl | omega
  · have hs : s r = 13 := ite_eq_right (by omega)
    simp only [tick,hrw,ne_eq,not_true_eq_false,decide_false,hs,h3,a,Option.map_some,
      W,ite_eq_left (show r < r+1 by omega),Bool.false_eq_true,ite_false,mid]
    refine congrArg some (Prod.ext rfl (Prod.ext rfl ?_))
    funext i
    dsimp only [g,exit]
    split_ifs <;> first | rfl | omega | (symm; apply decide_eq_true; omega) |
      (rw [decide_eq_decide];omega)

end DR
end

section
namespace DR
variable {T : TM} {l h : ℤ} {x y z : Z} {p q : ℕ}
theorem join (hp : seg T false l h x y p) (hq : seg T false l h y z q) :
    seg T false l h x z (p+q) := by
  obtain ⟨u,h0,hu,hs⟩ := hp
  obtain ⟨v,h1,hv,ht⟩ := hq
  let g := fun i => if i < p then u i else v (i-p)
  have ha (i : ℕ) (hi : i ≤ p) : g i = u i := by
    by_cases hh : i = p
    · subst i; simp [g,h1,hu]
    exact ite_eq_left (by omega)
  have hb (i : ℕ) (hi : p ≤ i) : g i = v (i-p) := ite_eq_right (by omega)
  refine ⟨g,(ha _ (by omega)).trans h0,?_,?_⟩
  · rw [hb _ (by omega),Nat.add_sub_cancel_left,hv]
  intro i hi
  by_cases hh : i < p
  · rw [ha _ hh.le,ha _ (by omega)]; exact hs _ hh
  rw [hb _ (by omega),hb _ (by omega),show i+1-p=i-p+1 by omega]
  exact ht _ (by omega)
theorem weaken (hp : seg T true l h x y p) : seg T false l h x y p := by
  obtain ⟨u,h0,hu,hs⟩ := hp
  exact ⟨u,h0,hu,fun i hi => ⟨(hs i hi).1,(hs i hi).2.1,(hs i hi).2.2.1,(hs i hi).2.2.2.1,by simp⟩⟩
theorem lastStep (T : TM) (x : Bool) (hT : T 10 false = a x true 3)
    (b : ℤ) (n : ℕ) (f : ℤ → Bool) (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) (hr : rem n j = 0) :
    seg T false (b-2) (b+n+1) (exit b n f j) (3,m b n j+2,done x b n f j) 1 := by
  refine ⟨fun t => if t = 0 then exit b n f j else (3,m b n j+2,done x b n f j),rfl,rfl,?_⟩
  intro i hi
  have hm : b-1 ≤ m b n j+1 ∧ m b n j+1 ≤ b+n := by unfold m; omega
  have hz : i = 0 := by omega
  subst i
  simp only [ite_true,show ¬0+1=(0:ℕ) by decide,ite_false]
  refine ⟨?_,by simp [exit];omega,by simp [exit];omega,by change (10 : Fin 18) ≠ 3; decide,by simp⟩
  have hread : (exit b n f j).2.2 (m b n j+1) = false := by
    unfold exit
    dsimp only
    rw [ite_eq_left hm,hr]
    simp
  unfold tick
  change (T 10 ((exit b n f j).2.2 (m b n j+1))).map _ = _
  rw [hread,hT]
  apply congrArg some
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change m b n j+1+1=m b n j+2
    omega
  funext i
  dsimp only [exit,done]
  rw [hr,Nat.cast_zero,add_zero]
  by_cases hp : i=m b n j+1
  · subst i; simp only [ite_eq_left hm,ite_true]
  simp only [ite_false,ne_eq,hp,not_false_eq_true,and_true]
theorem rem_iff {n j : ℕ} (hj : j < n) : rem n j = 0 ↔ j ∣ n := by
  rw [rem,← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    simpa [Nat.sub_add_cancel hj.le] using dvd_add h (dvd_refl j)
  · intro h
    exact Nat.dvd_sub h (dvd_refl j)
end DR
end

section
namespace DR
open Finset
theorem chain (T : TM) (w x : Bool) (h0 : T 10 false = a x true 3) (h1 : T 10 true = a (!w) true 13)
    (h2 : T 13 true = a w true 13) (h3 : T 13 false = a true false 1)
    (h4 : T 1 w = a true false 1) (h5 : T 1 (!w) = a (!w) true 12)
    (h6 : T 12 true = a false false 6)
    (b : ℤ) (n : ℕ) (f : ℤ → Bool) (v d s : ℕ) (hv : 1 ≤ v) (hvd : v ∣ n)
    (hl : v ≤ d) (hdn : d < n) (hs : s ≤ n-d)
    (hmax : ∀ j, j ≤ d → j ∣ n → j ≤ v)
    (hin : ∀ j t : ℕ, 1 ≤ j → j ≤ d → t ≤ n-j →
       seg T true (b-2) (b+n+1) (enter w b n f j t) (exit b n f j) (work n j t)) :
    seg T false (b-2) (b+n+1) (enter w b n f d s) (3,m b n v+2,done x b n f v)
      (∑ j ∈ Icc v d, (work n j (if j=d then s else 0) + if j=v then 1 else 2*rem n j+2)) := by
  induction d using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    have hbeg := weaken (hin d s (by omega) le_rfl hs)
    by_cases he : d = v
    · subst d
      rw [Icc_self,sum_singleton,ite_eq_left rfl,ite_eq_left rfl]
      exact DR.join hbeg (lastStep T x h0 b n f v hv hdn ((rem_iff hdn).mpr hvd))
    have hr : 0 < rem n d := Nat.pos_of_ne_zero (fun h => he (le_antisymm
        (hmax d le_rfl ((rem_iff hdn).mp h)) hl))
    have hu := DR.join (right T w h1 h2 h3 b n f d (by omega) hdn hr)
      (left T w h4 h5 h6 b n f d (by omega) hdn hr)
    rw [show rem n d + 1 + (rem n d + 1) = 2*rem n d+2 by omega] at hu
    have ht := ih (d-1) (by omega) 0 (by omega) (by omega) (by omega)
      (fun j hj => hmax j (by omega)) (fun j t hj hjd => hin j t hj (by omega))
    have heq : Icc v d = insert d (Icc v (d-1)) := by
      ext j; simp only [mem_Icc,mem_insert];omega
    rw [heq,sum_insert (by simp only [mem_Icc];omega),ite_eq_left rfl,ite_eq_right he]
    refine DR.join (DR.join hbeg hu) ?_
    convert ht using 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_Icc.mp hj
    rw [ite_eq_right (by omega : j ≠ d),ite_self]
end DR
end

section
namespace DR
open Finset
theorem largest (x : Bool) (b : ℤ) (n : ℕ) (f : ℤ → Bool) (d : ℕ) (hd : 1≤d) (hdn : d<n)
    (hf : f (b+n+1)=false) : ∃ v : ℕ, 1 ≤ v ∧ v ≤ d ∧ v ∣ n ∧ (∀ j, j ≤ d → j ∣ n → j ≤ v) ∧
    (done x b n f v (m b n v+2) = false ↔ v=1) ∧ (d=n-1 → (v=1 ↔ Nat.Prime n)) := by
  let D := (Icc 1 d).filter fun j => j ∣ n
  have h1 : 1 ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hd⟩,one_dvd _⟩
  let v := D.max' ⟨1,h1⟩
  have hv : v ∈ D := max'_mem _ _
  obtain ⟨hm,hvn⟩ := mem_filter.mp hv
  obtain ⟨hv1,hvd⟩ := mem_Icc.mp hm
  have hmax (j : ℕ) (hjd : j ≤ d) (hjn : j ∣ n) : j ≤ v := by
    have hj : 1 ≤ j := Nat.pos_of_dvd_of_pos hjn (by omega)
    exact le_max' D j (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hjd⟩,hjn⟩)
  refine ⟨v,hv1,hvd,hvn,hmax,?_,?_⟩
  · by_cases h : v = 1
    · have e : m b n v+2 = b+n+1 := by unfold m; omega
      have hout : ¬(b-1 ≤ m b n v+2 ∧ m b n v+2 ≤ b+n) := by omega
      rw [done,if_neg hout,e,hf]
      simp [h]
    · have hin : b-1 ≤ m b n v+2 ∧ m b n v+2 ≤ b+n := by unfold m; omega
      rw [done,if_pos hin,if_neg (by omega)]
      simp [h, show m b n v+2 ≠ m b n v by omega]
  · intro hd'
    constructor
    · intro he
      refine Nat.prime_def_lt'.mpr ⟨by omega,?_⟩
      intro j hj hjn hjd
      have := hmax j (by omega) hjd
      omega
    · intro hp
      rcases (Nat.dvd_prime hp).mp hvn with he|he
      · exact he
      omega
end DR
end

section
theorem Conjectures.Goldbach.TmPaddedDivisorRestart : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    let seg := fun (inner : Bool) (l h : ℤ) (c z : Z) (k : ℕ) =>
      ∃ w : ℕ → Z, w 0 = c ∧ w k = z ∧ ∀ j : ℕ, j < k →
        let u := w j
        tick u = some (w (j+1)) ∧ l ≤ u.2.1 ∧ u.2.1 ≤ h ∧
          u.1 ≠ 3 ∧ (inner = true → u.1 ≠ 10)
    ∀ (w x : Bool), T 10 false = a x true 3 → T 10 true = a (!w) true 13 →
    T 13 true = a w true 13 → T 13 false = a true false 1 →
    T 1 w = a true false 1 → T 1 (!w) = a (!w) true 12 →
    T 12 true = a false false 6 →
    ∀ (b : ℤ) (n : ℕ) (f : ℤ → Bool), f (b-2) = false → f (b+n+1) = false →
    let m := fun j : ℕ => b+((n-j:ℕ):ℤ)
    let rem := fun j : ℕ => (n-j) % j
    let work := fun j s : ℕ =>
      (∑ t ∈ Finset.Ico s (n-j),
        (2*t+2*(t % j)+7+(if t % j+1=j then j+2 else 0))) + rem j + 2*(n-j+1) + 3
    let band := fun j s : ℕ => fun i : ℤ =>
      if b-1 ≤ i ∧ i ≤ b+n then
        let h := m j+1+(s % j:ℕ)
        decide (i ≠ m j-s-1 ∧ i ≠ h ∧
          (if w then i ≠ m j else i ≤ m j ∨ h < i))
      else f i
    let enter := fun j s : ℕ => ((6,m j+(s % j:ℕ),band j s) : Z)
    let exit := fun j : ℕ =>
      ((10,m j+1,fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
        decide (i ≠ m j ∧ i ≠ m j+1+(rem j:ℤ)) else f i) : Z)
    ∀ (d s : ℕ), 1 ≤ d → d < n → s ≤ n-d →
    (∀ j t : ℕ, 1 ≤ j → j ≤ d → t ≤ n-j →
       seg true (b-2) (b+n+1) (enter j t) (exit j) (work j t)) →
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ d ∧ v ∣ n ∧ (∀ j, j ≤ d → j ∣ n → j ≤ v) ∧
      let clock := ∑ j ∈ Finset.Icc v d,
        (work j (if j=d then s else 0) + if j=v then 1 else 2*rem j+2)
      let g := fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
        (if i = m v+1 then x else decide (i ≠ m v)) else f i
      seg false (b-2) (b+n+1) (enter d s) (3,m v+2,g) clock ∧
      (g (m v+2) = false ↔ v=1) ∧
      (d=n-1 → (v=1 ↔ Nat.Prime n))) := by
  classical
  intro T Z a tick seg w x h0 h1 h2 h3 h4 h5 h6 b n f _ hf m rem work band enter exit d s hd hdn hs hin
  obtain ⟨v,hv,hl,hvd,hm,hg,hp⟩ := DR.largest x b n f d hd hdn hf
  exact ⟨v,hv,hl,hvd,hm,DR.chain T w x h0 h1 h2 h3 h4 h5 h6 b n f v d s hv hvd hl hdn hs hm hin,hg,hp⟩
end
