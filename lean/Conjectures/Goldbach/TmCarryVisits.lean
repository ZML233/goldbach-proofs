import Mathlib

theorem Conjectures.Goldbach.TmCarryVisits : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18))
      (e p q r j : Fin 18) (late : Bool) (B : ℤ → Bool) (n : ℕ),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let tick := fun (z : Z) =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,d,s) =>
        (s,z.2.1 + (if d then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
    let scene := fun (v : ℕ) =>
      ((e,0,fun i : ℤ => if 0 < i then B i else
        if i ≤ -2 ∧ i % 2 = 0 then v.testBit ((-i / 2 - 1).toNat) else false) : Z)
    let ones := fun (v : ℕ) => (Nat.digits 2 v).sum
    e ≠ p → e ≠ q → e ≠ r → e ≠ j →
    T j false = some (false,true,e) →
    (if late then
      T e false = some (false,false,q) ∧ T q false = some (false,false,r) ∧
      T r true = some (true,false,p) ∧ T p false = some (false,false,r) ∧
      T r false = some (true,true,j) ∧ T e true = some (false,true,j)
    else
      T e false = some (true,false,q) ∧ T q false = some (false,false,p) ∧
      T p true = some (false,false,q) ∧ T p false = some (true,true,r) ∧
      T r false = some (false,true,r) ∧ T r true = some (false,false,j)) →
    ∃ z : ℕ → Z, z 0 = scene n ∧ (∀ t, tick (z t) = some (z (t+1))) ∧
      (∀ t, (z t).2.1 ≤ 0 ∧ (∀ i > 0, (z t).2.2 i = B i) ∧
        ((z t).1 = e → (z t).2.2 (z t).2.1 = true →
          ∃ i < (z t).2.1, (z t).2.2 i = true)) ∧
      (∀ m t : ℕ, z t = scene m ↔
        n ≤ m ∧ t + 4 * ones m = (if late then 8 else 10) * (m-n) + 4 * ones n)) := by
  classical
  intro T e p q r j late B n Z tick scene ones ep eq er ej tj tm
  let rate : ℕ := if late then 8 else 10
  have carry (v : ℕ) : ∃ c : ℕ, ones (v+1) + c = ones v + 1 ∧
      v.testBit c = false ∧ (v+1).testBit c = true ∧
      (∀ i < c, v.testBit i = true ∧ (v+1).testBit i = false) ∧
      (∀ i > c, v.testBit i = (v+1).testBit i) := by
    have dig (x) : ones x = x % 2 + ones (x/2) := by
      by_cases hx : x = 0
      · simp [hx]
      unfold ones
      rw [Nat.digits_of_two_le_of_pos (by decide) (show 0 < x by omega),List.sum_cons]
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      by_cases h : v % 2 = 0
      · refine ⟨0,?_,by simp [Nat.testBit_zero,h],by simp [Nat.testBit_zero];omega,by intros;omega,?_⟩
        · rw [dig (v+1),dig v,show (v+1)/2 = v/2 by omega]
          omega
        rintro (_|i) hi
        · omega
        rw [Nat.testBit_succ,Nat.testBit_succ,show (v+1)/2 = v/2 by omega]
      obtain ⟨c,hc,hl,hr,ha,hb⟩ := ih (v/2) (by omega)
      have dv : (v+1)/2 = v/2+1 := by omega
      refine ⟨c+1,?_,by rwa [Nat.testBit_succ],by rwa [Nat.testBit_succ,dv],?_,?_⟩
      · rw [dig (v+1),dig v,dv]
        omega
      · rintro (_|i) hi
        · simp [Nat.testBit_zero];omega
        rw [Nat.testBit_succ,Nat.testBit_succ,dv]
        exact ha i (by omega)
      rintro (_|i) hi
      · omega
      rw [Nat.testBit_succ,Nat.testBit_succ,dv]
      exact hb i (by omega)
  let x := fun i : ℕ => -2*(i:ℤ)
  let A := fun (v l : ℕ) (b : Bool) (i : ℤ) =>
    if i = 0 then b else if 0 < i then B i else
    if i ≤ -2 ∧ i % 2 = 0 then
      let a := (-i/2-1).toNat
      if a < l then late else v.testBit a
    else false
  have origin (v l b) : A v l b 0 = b := by simp [A]
  have blank (v l b i) : A v l b (x i - 1) = false := by
    unfold A x
    split_ifs <;> first | rfl | omega
  have bit (v l b i) : A v l b (x (i+1)) =
      if i < l then late else Nat.testBit v i := by
    dsimp only [A,x]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [show ((-(-2 * ((i+1:ℕ):ℤ)))/2-1).toNat = i by omega]
  have diff (v l b) (i : ℤ) (hi : i ≠ x (l+1)) : A v l b i = A v (l+1) b i := by
    unfold x at hi
    dsimp only [A]
    split_ifs <;> first | rfl | omega
  have frame (v) : scene v = (e,0,A v 0 false) := by
    dsimp [scene]
    congr 2
    funext i
    by_cases h : i = 0 <;> simp [A,h]
  have inj : Function.Injective scene := by
    intro v w h
    rw [frame,frame] at h
    apply Nat.eq_of_testBit_eq
    intro i
    have ht : A v 0 false (x (i+1)) = A w 0 false (x (i+1)) :=
      congrArg (fun z : Z => z.2.2 (x (i+1))) h
    simpa [bit] using ht
  let z : ℕ → Z := Nat.rec (scene n) (fun _ y => (tick y).getD y)
  let visits := fun (v t : ℕ) => n ≤ v ∧ t + 4*ones v = rate*(v-n)+4*ones n
  let OK := fun (t : ℕ) => tick (z t) = some (z (t+1)) ∧
    ((z t).2.1 ≤ 0 ∧ (∀ i > 0, (z t).2.2 i = B i) ∧
        ((z t).1 = e → (z t).2.2 (z t).2.1 = true →
          ∃ i < (z t).2.1, (z t).2.2 i = true)) ∧
    ∀ v, z t = scene v → visits v t
  let P := fun t (c : Fin 18) (i : ℤ) (f : ℤ → Bool) =>
    z t = (c,i,f) ∧ ∀ b < t, OK b
  have step {t c i m l a v w d u} (h : P t c i (A m l a)) (val : A m l a i = v)
      (tr : T c v = some (w,d,u)) (le : i ≤ 0)
      (he : c = e → (v = true → ∃ j < i, A m l a j = true) ∧
        ∀ y, (c,i,A m l a) = scene y → visits y t)
      {b : ℤ} (hb : b = i + (if d then 1 else -1 : ℤ))
      {f : ℤ → Bool} (fw : f i = w) (fr : ∀ j, j ≠ i → f j = A m l a j) :
      P (t+1) u b f := by
    have htk : tick (z t) = some (u,b,f) := by
      rw [h.1]
      dsimp [tick]
      rw [val,tr]
      dsimp
      rw [hb]
      congr 3
      funext a
      split
      · subst a
        exact fw.symm
      exact (fr a (by assumption)).symm
    have hn : z (t+1) = (u,b,f) := by
      change (tick (z t)).getD (z t) = _
      rw [htk]
      rfl
    refine ⟨hn,fun a ha => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h'|rfl
    · exact h.2 _ h'
    refine ⟨by rw [hn,htk],?_⟩
    rw [h.1]
    refine ⟨⟨le,fun b bl => ?_,fun h1 h2 => (he h1).1 (val.symm.trans h2)⟩,?_⟩
    · dsimp only [A]
      rw [ite_eq_right (by omega),ite_eq_left bl]
    intro y hy
    exact (he (congrArg Prod.fst hy)).2 y hy
  let out := if late then r else p
  let mid := if late then p else q
  let up := if late then j else r
  let inc := if late then e else r
  have ct :
      T e false = some (!late,false,q) ∧
      T q false = some (false,false,out) ∧
      T out true = some (late,false,mid) ∧
      T mid false = some (false,false,out) ∧
      T out false = some (true,true,up) ∧
      T up false = some (false,true,inc) ∧
      T inc late = some (false,true,up) ∧
      (late = false → T r true = some (false,false,j)) := by
    cases late <;> simp [out,mid,up,inc] at tm ⊢ <;> tauto
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩ := ct
  have eo : e ≠ out := by unfold out;split <;> assumption
  have em : e ≠ mid := by unfold mid;split <;> assumption
  have eu : e ≠ up := by unfold up;split <;> assumption
  have cycle (v t) (hv : visits v t) (h : P t e 0 (A v 0 false)) :
      ∃ b > t, visits (v+1) b ∧ P b e 0 (A (v+1) 0 false) := by
    obtain ⟨c,hc,hc0,hc1,low,high⟩ := carry v
    have h0 (b) (i : ℤ) (hi : i ≠ x (c+1)) : A (v+1) c b i = A v c b i := by
      unfold x at hi
      dsimp only [A]
      split_ifs <;> first | rfl | exact (high _ (by omega)).symm
    have h1 : P (t+1) q (x 0 - 1) (A v 0 (!late)) := by
      refine step (t:=t) (b:=x 0 - 1) (f:=A v 0 (!late)) h (origin ..) t1 le_rfl
        (fun _ => ⟨by simp,fun y hy => ?_⟩) (by simp [x]) (origin ..)
        (fun i hi => by simp [A,hi])
      rw [← frame] at hy
      rwa [← inj hy]
    have fall (i) (hi : i ≤ c) : P (t+2*i+2) out (x (i+1)) (A v i (!late)) := by
      induction i with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        exact step (t:=t+1) (b:=x (0+1)) h1 (blank ..) t2 (by simp [x])
          (fun he => (eq he.symm).elim) (by norm_num [x]) (blank ..) (fun _ _ => rfl)
      | succ i ih =>
        have rd : A v i (!late) (x (i+1)) = true := by
          rw [bit];simp [(low i hi).1]
        have h2 : P (t+2*i+2+1) mid (x (i+1)-1) (A v (i+1) (!late)) :=
          step (t:=t+2*i+2) (b:=x (i+1)-1) (f:=A v (i+1) (!late))
            (ih (by omega)) rd t3 (by unfold x;omega) (fun he => (eo he.symm).elim)
            (by simp [sub_eq_add_neg]) (by rw [bit];simp) (fun y hy => (diff v i (!late) y hy).symm)
        rw [show t+2*(i+1)+2 = t+2*i+2+1+1 by omega]
        exact step (t:=t+2*i+2+1) (b:=x (i+1+1)) h2 (blank ..) t4
          (by unfold x;omega) (fun he => (em he.symm).elim) (by simp [x];omega)
          (blank ..) (fun _ _ => rfl)
    have target : P (t+2*c+3) up (x c-1) (A (v+1) c (!late)) :=
      step (t:=t+2*c+2) (b:=x c-1) (f:=A (v+1) c (!late)) (fall c le_rfl)
        (by rw [bit];simp [hc0]) t5 (by unfold x;omega) (fun he => (eo he.symm).elim)
        (by simp [x];omega) (by rw [bit];simp [hc1]) (h0 _)
    let tt := fun i => t+4*c+3-2*i
    have climb (i) (hi : i ≤ c) :
        P (tt i) up (x i-1) (A (v+1) i (!late)) := by
      induction hi using Nat.decreasingInduction with
      | self =>
        rw [show tt c = t+2*c+3 by unfold tt;omega]
        exact target
      | of_succ i hi ih =>
        have h2 : P (tt (i+1)+1) inc (x (i+1)) (A (v+1) (i+1) (!late)) :=
          step (t:=tt (i+1)) (b:=x (i+1)) ih (blank ..) t6 (by unfold x;omega)
            (fun he => (eu he.symm).elim) (by simp) (blank ..) (fun _ _ => rfl)
        rw [show tt i = tt (i+1)+1+1 by unfold tt;omega]
        refine step (t:=tt (i+1)+1) (b:=x i-1) (f:=A (v+1) i (!late)) h2
          (by rw [bit];simp) t7 (by unfold x;omega) (fun _ => ⟨?_,?_⟩)
          (by simp [x];omega) (by rw [bit];simp [(low i hi).2]) (diff (v+1) i (!late))
        · intro _
          exact ⟨x (c+1),by unfold x;omega,by rw [bit];simp [hc1,show ¬ c < i+1 by omega]⟩
        intro y hy
        have ht : x (i+1) = 0 := congrArg (fun z : Z => z.2.1) hy
        unfold x at ht
        omega
    have end0 : P (t+4*c+4) inc 0 (A (v+1) 0 (!late)) := by
      have h3 := climb 0 (Nat.zero_le _)
      rw [show tt 0 = t+4*c+3 by simp [tt]] at h3
      exact step (t:=t+4*c+3) (b:=0) h3 (blank ..) t6 (by simp [x])
        (fun he => (eu he.symm).elim) (by simp [x]) (blank ..) (fun _ _ => rfl)
    have newv : visits (v+1) (t+4*c+(if late then 4 else 6)) := by
      unfold visits rate at hv ⊢
      cases late <;> simp at hv ⊢ <;> omega
    refine ⟨t+4*c+(if late then 4 else 6),by split <;> omega,newv,?_⟩
    cases hl : late
    · rw [hl] at end0
      simp only [Bool.not_false] at end0
      have er' : inc = r := by simp [inc,hl]
      rw [er'] at end0
      have h4 : P (t+4*c+5) j (x 0-1) (A (v+1) 0 false) :=
        step (t:=t+4*c+4) (b:=x 0-1) (f:=A (v+1) 0 false) end0 (origin ..) (t8 hl)
          le_rfl (fun he => (er he.symm).elim) (by simp [x]) (origin ..)
          (fun a ha => by simp [A,ha])
      exact step (t:=t+4*c+5) (b:=0) h4 (blank ..) tj (by simp [x])
        (fun he => (ej he.symm).elim) (by simp [x]) (blank ..) (fun _ _ => rfl)
    · simpa [inc,hl] using end0
  have reach (l : ℕ) : ∃ t, l ≤ t ∧ visits (n+l) t ∧ P t e 0 (A (n+l) 0 false) := by
    induction l with
    | zero =>
      exact ⟨0,le_rfl,by simp [visits],frame n,by intros;omega⟩
    | succ l ih =>
      obtain ⟨t,h1,h2,h3⟩ := ih
      obtain ⟨u,hu,h4,h5⟩ := cycle _ _ h2 h3
      exact ⟨u,by omega,h4,h5⟩
  have allok (t) : OK t := by
    obtain ⟨u,hu,_,h⟩ := reach (t+1)
    exact h.2 t hu
  refine ⟨z,rfl,fun t => (allok t).1,fun t => (allok t).2.1,
    fun m t => ⟨(allok t).2.2 m,?_⟩⟩
  intro h
  obtain ⟨u,_,hv,hu⟩ := reach (m-n)
  rw [Nat.add_sub_of_le h.1] at hv hu
  have e : t = u := Nat.add_right_cancel (h.2.trans hv.2.symm)
  rw [e,hu.1,frame]
