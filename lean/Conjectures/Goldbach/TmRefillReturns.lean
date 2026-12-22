import Mathlib

theorem Conjectures.Goldbach.TmRefillReturns : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18))
      (e p q r j s : Fin 18) (B : ℤ → Bool) (F : ℕ → Bool) (g : ℕ → ℕ),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let tick := fun (z : Z) =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,d,a) =>
        (a,z.2.1 + (if d then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
    let tape := fun (m : ℕ) (low : Bool) (i : ℤ) =>
      if 1 < i then B i else if i = 1 then true else
      if i < 0 ∧ i % 2 = 1 then
        let a := ((-i-1)/2).toNat
        if a = 0 ∧ low = false then false else if a < g m then true else F a
      else false
    let time := fun (m : ℕ) => ∑ u ∈ Finset.range m, (6 * g u + 4)
    StrictMono g → (∀ a : ℕ, F a = false ↔ ∃ u, g u = a) →
    e ≠ p → e ≠ r → e ≠ j → (s = e ∨ s = q) →
    T e false = some (false,false,p) → T p true = some (false,false,q) →
    T q false = some (false,false,p) → T p false = some (true,true,j) →
    T j false = some (false,true,r) → T r false = some (false,true,e) →
    T r true = some (true,false,s) →
    ∃ z : ℕ → Z, (∀ t, tick (z t) = some (z (t+1))) ∧
      (∀ m, z (time m) = (s,0,tape m true) ∧
        (0 < g m → z (time m + 6 * g m) = (e,0,tape (m+1) false))) ∧
      ∀ t, (z t).2.1 ≤ 1 ∧ (∀ i ≥ 1, (z t).2.2 i = tape 0 true i) ∧
        ((z t).1 = e → (z t).2.2 (z t).2.1 = false) ∧
        ((z t).2.1 = 1 ↔ ∃ m, t+1 = time (m+1))) := by
  classical
  intro T e p q r j s B F g Z tick tape time mg hf ep er ej ss te pt tq pf tj rf rt
  let A := fun (m l : ℕ) (i : ℤ) =>
    if i < 0 ∧ i % 2 = 1 then
      let a := ((-i-1)/2).toNat
      if a < l then false else if a < g m then true else F a
    else tape 0 true i
  have base (m) : A m 0 = tape m true := by
    funext i
    simp only [A,tape,Bool.true_eq_false, and_false,↓reduceIte]
    split_ifs <;> first | rfl | omega
  have low (m) : A m 1 = tape m false := by
    funext i
    simp only [A,tape,Bool.true_eq_false, and_false, and_true,↓reduceIte]
    split_ifs <;> first | rfl | omega
  let x := fun (a : ℕ) => -2 * (a:ℤ)
  have ev (m l a) : A m l (x a) = false := by
    unfold A tape x
    split_ifs <;> first | rfl | omega
  have one (m l) : A m l 1 = true := by simp [A,tape]
  have odd (m l a) : A m l (x a - 1) =
      if a < l then false else if a < g m then true else F a := by
    unfold A x
    rw [ite_eq_left (by omega)]
    dsimp only
    rw [show ((-(-2 * (a:ℤ) - 1) - 1) / 2).toNat = a by omega]
  have diff (m a) (i : ℤ) (hi : i ≠ x a - 1) : A m a i = A m (a+1) i := by
    unfold x at hi
    dsimp only [A]
    split_ifs <;> first | rfl | omega
  have link (m) : A m (g m) = A (m+1) (g m + 1) := by
    have g0 := mg (Nat.lt_succ_self m)
    funext i
    unfold A
    split
    · let a := ((-i-1)/2).toNat
      change (if a < g m then false else if a < g m then true else F a) =
        if a < g m + 1 then false else if a < g (m+1) then true else F a
      rcases lt_trichotomy a (g m) with h|h|h
      · simp [h,show a < g m + 1 by omega]
      · rw [h]
        simp [(hf _).mpr ⟨m,rfl⟩]
      simp only [show ¬ a < g m by omega,show ¬ a < g m+1 by omega,↓reduceIte]
      split
      · by_contra! ne
        obtain ⟨u,hu⟩ := (hf a).mp (by cases hx : F a <;> simp [hx] at ne ⊢)
        have := mg.lt_iff_lt.mp (show g m < g u by omega)
        have := mg.lt_iff_lt.mp (show g u < g (m+1) by omega)
        omega
      rfl
    · rfl
  have tim (m) : time (m+1) = time m + 6*g m + 4 := by
    simp [time,Finset.sum_range_succ,Nat.add_assoc]
  let z : ℕ → Z := Nat.rec (s,0,tape 0 true) (fun _ y => (tick y).getD y)
  let OK := fun t => tick (z t) = some (z (t+1)) ∧
    (z t).2.1 ≤ 1 ∧ (∀ i ≥ 1, (z t).2.2 i = tape 0 true i) ∧
    ((z t).1 = e → (z t).2.2 (z t).2.1 = false) ∧
    ((z t).2.1 = 1 → ∃ m, t+1 = time (m+1))
  let P := fun t (c : Fin 18) (i : ℤ) (f : ℤ → Bool) =>
    z t = (c,i,f) ∧ ∀ b < t, OK b
  have step {t c i m l v w d u} (h : P t c i (A m l)) (val : A m l i = v)
      (eq : T c v = some (w,d,u)) (le : i ≤ 1) (he : c = e → v = false)
      (endpt : i = 1 → ∃ m, t+1 = time (m+1))
      {b : ℤ} (hb : b = i + (if d then 1 else -1 : ℤ))
      {f : ℤ → Bool} (fw : f i = w) (fr : ∀ a, a ≠ i → f a = A m l a) :
      P (t+1) u b f := by
    have htk : tick (z t) = some (u,b,f) := by
      rw [h.1]
      dsimp [tick]
      rw [val,eq]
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
    exact ⟨le,fun b bl => by dsimp only [A]; rw [ite_eq_right (by omega)],fun hh => val.trans (he hh),endpt⟩
  have start {m a t c l} (h : P t c (x a) (A m l)) (hc : c = e ∨ c = q) :
      P (t+1) p (x a - 1) (A m l) :=
    step h (ev m l a) (show T c false = some (false,false,p) by
      rcases hc with rfl|rfl <;> assumption) (by unfold x;omega) (fun _ => rfl)
      (by unfold x;omega) (by simp [sub_eq_add_neg]) (ev m l a) (fun _ _ => rfl)
  have scan (m) (h : P (time m) s (x 0) (A m 0)) (a) (ha : a ≤ g m) :
      ∃ c, P (time m+2*a) c (x a) (A m a) ∧ (c = e ∨ c = q) := by
    induction a with
    | zero => exact ⟨s,by simpa using h,ss⟩
    | succ a ih =>
      obtain ⟨c,hc,hp⟩ := ih (by omega)
      have go := start hc hp
      have rd : A m a (x a-1) = true := by rw [odd];simp [show a < g m by omega]
      refine ⟨q,?_,.inr rfl⟩
      rw [show time m + 2*(a+1) = time m+2*a+1+1 by omega]
      exact step (t:=time m+2*a+1) (b:=x (a+1)) (f:=A m (a+1)) go rd pt (by unfold x;omega) (fun he => (ep he.symm).elim)
        (by unfold x;omega) (by simp [x];omega) (by rw [odd];simp)
        (fun i hi => (diff m a i hi).symm)
  let phase := fun m a => time m + 6*g m - 4*a
  have fill (m) (a) (ha : a ≤ g m) {c}
      (h : P (phase m a) c (x a) (A (m+1) (a+1))) (hc : c = e ∨ c = q) :
      P (phase m a + 3) r (x a + 1) (A (m+1) a) := by
    have go := start h hc
    have rd : A (m+1) (a+1) (x a-1) = false := by rw [odd];simp
    have wr : A (m+1) a (x a-1) = true := by
      rw [odd];simp [ha.trans_lt (mg (Nat.lt_succ_self m))]
    have h2 : P (phase m a+2) j (x a) (A (m+1) a) :=
      step (t:=phase m a+1) (b:=x a) go rd pf (by unfold x;omega) (fun he => (ep he.symm).elim) (by unfold x;omega)
        (by simp) wr (diff _ _)
    exact step (t:=phase m a+2) (b:=x a+1) h2 (ev (m+1) a a) tj (by unfold x;omega) (fun he => (ej he.symm).elim)
      (by unfold x;omega) rfl (ev ..) (fun _ _ => rfl)
  have block (m) (h : P (time m) s (x 0) (A m 0)) :
      P (time (m+1)) s (x 0) (A (m+1) 0) ∧
      (0 < g m → z (time m + 6*g m) = (e,0,tape (m+1) false)) ∧
      (z (time m + 6*g m + 3)).2.1 = 1 := by
    have climb (a) (ha : a ≤ g m) :
        ∃ c, P (phase m a) c (x a) (A (m+1) (a+1)) ∧ (c=e ∨ c=q) ∧ (a < g m → c=e) := by
      induction ha using Nat.decreasingInduction with
      | self =>
        obtain ⟨c,hc,he⟩ := scan m h _ le_rfl
        rw [link] at hc
        exact ⟨c,by rw [show phase m (g m) = time m + 2*g m by unfold phase;omega]; exact hc,
          he,by omega⟩
      | of_succ a lt ih =>
        obtain ⟨c,hs,he,_⟩ := ih
        have h3 := fill m (a+1) lt hs he
        have ei : x (a+1)+1 = x a-1 := by unfold x;omega
        rw [ei] at h3
        have rd : A (m+1) (a+1) (x a-1) = false := by rw [odd];simp
        refine ⟨e,?_,.inl rfl,fun _ => rfl⟩
        rw [show phase m a = phase m (a+1) + 3 + 1 by unfold phase;omega]
        exact step (t:=phase m (a+1)+3) (b:=x a) h3 rd rf (by unfold x;omega) (fun _ => rfl) (by unfold x;omega)
          (by simp) rd (fun _ _ => rfl)
    obtain ⟨c,hc,he,hg⟩ := climb 0 (Nat.zero_le _)
    have h3 := fill m 0 (Nat.zero_le _) hc he
    have hz : x 0 = 0 := by simp [x]
    have hp : phase m 0 = time m + 6*g m := by simp [phase]
    rw [hp,hz,zero_add] at h3
    rw [hp,hz,low] at hc
    refine ⟨?_,fun h => by rw [← hg h];exact hc.1,by rw [h3.1]⟩
    rw [tim,hz]
    exact step (b:=0) h3 (one ..) rt le_rfl (fun h => (er h.symm).elim)
      (fun _ => ⟨m,by rw [tim]⟩) (by simp) (one ..) (fun _ _ => rfl)
  have allm (m) : P (time m) s (x 0) (A m 0) := by
    induction m with
    | zero =>
      rw [base,show x 0 = 0 by simp [x],show time 0 = 0 by simp [time]]
      exact ⟨rfl,by intros;omega⟩
    | succ m ih => exact (block m ih).1
  have allok (t) : OK t := by
    have lt (m) : m ≤ time m := by
      induction m with
      | zero => omega
      | succ m ih => rw [tim];omega
    exact (allm (t+1)).2 t (lt _)
  refine ⟨z,fun t => (allok t).1,fun m => ⟨?_,(block m (allm m)).2.1⟩,fun t => ?_⟩
  · rw [← base,← show x 0 = 0 by simp [x]]
    exact (allm m).1
  obtain ⟨_,h1,h2,h3,h4⟩ := allok t
  refine ⟨h1,h2,h3,h4,?_⟩
  rintro ⟨m,hm⟩
  rw [tim] at hm
  rw [show t = time m + 6*g m + 3 by omega]
  exact (block m (allm m)).2.2
