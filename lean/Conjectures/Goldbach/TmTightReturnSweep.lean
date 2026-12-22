import Mathlib.Algebra.Order.Ring.Int

namespace Tight
variable {k : ℕ}
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev TM (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
def tick (T : TM k) (z : Z k) : Option (Z k) :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def run (T : TM k) (z : Z k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option (Z k)) (some z) (fun _ y => y.bind (tick T)) t
def Path (T : TM k) (x : ℕ → Z k) (t : ℕ) := ∀ i, i < t → tick T (x i) = some (x (i+1))
variable {T : TM k} {x : ℕ → Z k} {t : ℕ}

lemma obtainPath {q e : Z k} (h : run T q t = some e) :
    ∃ x : ℕ → Z k, Path T x t ∧ x 0 = q ∧ x t = e ∧ ∀ i, i ≤ t → run T q i = some (x i) := by
  have aux (i : ℕ) (hi : i ≤ t) : ∃ s, run T q i = some s := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨e,h⟩
    | of_succ i _ ih =>
      obtain ⟨s,hs⟩ := ih
      change (run T q i).bind (tick T) = some s at hs
      obtain ⟨w,hw,_⟩ := Option.bind_eq_some_iff.mp hs
      exact ⟨w,hw⟩
  let z (i : ℕ) := (run T q i).getD q
  have eq (i : ℕ) (hi : i ≤ t) : run T q i = some (z i) := by
    obtain ⟨s,hs⟩ := aux i hi
    simp [z,hs]
  refine ⟨z,?_,rfl,Option.some.inj ((eq t le_rfl).symm.trans h),eq⟩
  intro i hi
  have E := eq (i+1) hi
  change (run T q i).bind (tick T) = some (z (i+1)) at E
  rw [eq i (by omega)] at E
  exact E

lemma speed (h : Path T x t) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ t) :
    (x i).2.1 - (x j).2.1 ≤ (j:ℤ) - i ∧ (x j).2.1 - (x i).2.1 ≤ (j:ℤ) - i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨⟨w,d,p⟩,_,hm⟩ := Option.map_eq_some_iff.mp (h j hj)
    have hpos : (x (j+1)).2.1 = (x j).2.1 + (if d then (1:ℤ) else -1) :=
      congrArg (fun a : Z k => a.2.1) hm.symm
    obtain ⟨h1,h2⟩ := ih (by omega)
    split at hpos <;> omega

lemma keep (h : Path T x t) (u : ℤ) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ t)
    (hm : ∀ m, i ≤ m → m < j → u ≠ (x m).2.1) :
    (x j).2.2 u = (x i).2.2 u := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    obtain ⟨⟨w,d,p⟩,_,he⟩ := Option.map_eq_some_iff.mp (h j hj)
    rw [← he]
    exact (ite_eq_right (hm j hij (by omega))).trans
      (ih (by omega) (fun m ht ht' => hm m ht (by omega)))

lemma neg {a e : Fin k} {r l v : ℕ} {f g F : ℤ → Bool} {y : ℕ → Z k}
    (hl : 0 < l) (hF : ∀ i : ℤ, 0 ≤ i → F (i+l) = f i)
    (hg : g 0 = true) (hg' : g 1 = true)
    (ht : ∃ (b c : Bool) (u w : Fin k), T e true = some (b,true,u) ∧ T u true = some (c,true,w))
    (hx : Path T x t) (hx0 : x 0 = (a,(r:ℤ),f)) (hxt : x t = (e,0,g))
    (hy : Path T y v) (hy0 : y 0 = (a,(r:ℤ)+l,F)) (hyv : (y v).2.1 = 0)
    (hv : v < t+l+4) : ∃ i ≤ t, (x i).2.1 < 0 := by
  by_contra no
  have nonneg (i : ℕ) (hi : i ≤ t) : 0 ≤ (x i).2.1 :=
    by by_contra h; exact no ⟨i,hi,by omega⟩
  have sim (i : ℕ) (hi : i ≤ t) : i < v ∧ (y i).1 = (x i).1 ∧
      (y i).2.1 = (x i).2.1 + l ∧
      ∀ j : ℤ, 0 ≤ j → (y i).2.2 (j+l) = (x i).2.2 j := by
    induction i with
    | zero =>
      have h0 : (y 0).2.1 = (r:ℤ)+l := by rw [hy0]
      have hv0 : 0 < v := by by_contra H; rw [show v = 0 by omega] at hyv; omega
      rw [hy0,hx0]
      exact ⟨hv0,rfl,rfl,hF⟩
    | succ i ih =>
      obtain ⟨hv',hq,hp,hf⟩ := ih (by omega)
      obtain ⟨⟨b,d,s⟩,hw,he⟩ := Option.map_eq_some_iff.mp (hx i hi)
      have h1 := hy i hv'
      unfold tick at h1
      simp only [hp,hq,hf _ (nonneg i (by omega)),hw,Option.map_some,Option.some.injEq] at h1
      have pos : (y (i+1)).2.1 = (x (i+1)).2.1 + l := by
        rw [← he,← h1]
        dsimp only
        omega
      have lt : i + 1 < v := by
        have := nonneg _ hi
        by_contra h
        rw [show v = i+1 by omega] at hyv
        omega
      refine ⟨lt,?_,pos,?_⟩
      · rw [← he,← h1]
      intro j hj
      rw [← he,← h1]
      dsimp only
      simp only [add_left_inj, hf j hj]
  obtain ⟨b,c,u,w,hb,hc⟩ := ht
  obtain ⟨lt,hq,hp,hf⟩ := sim t le_rfl
  rw [hxt] at hq hp hf
  change (y t).1 = e at hq
  change (y t).2.1 = 0+l at hp
  change ∀ j : ℤ, 0 ≤ j → (y t).2.2 (j+l) = g j at hf
  have step := hy t lt
  unfold tick at step
  simp only [hq,hp,hf 0 le_rfl,hg,hb,Option.map_some,ite_true,Option.some.injEq] at step
  have p1 : (y (t+1)).2.1 = (l:ℤ)+1 := by rw [← step]; simp
  have lt1 : t+1 < v := by by_contra h; rw [show v=t+1 by omega] at hyv; omega
  have step' := hy (t+1) lt1
  rw [← step] at step'
  have read : (y t).2.2 (0+(l:ℤ)+1) = true := by
    rw [show 0+(l:ℤ)+1 = 1+l by omega,hf _ (by decide),hg']
  simp only [tick,ite_eq_right (show 0+(l:ℤ)+1 ≠ 0+l by omega),read,hc,Option.map_some,
    ite_true,Option.some.injEq] at step'
  have p2 : (y (t+1+1)).2.1 = (l:ℤ)+2 := by rw [← step']; dsimp only; omega
  have := speed hy (t+1+1) v lt1 le_rfl
  omega

end Tight


theorem Conjectures.Goldbach.TmTightReturnSweep : (by
  classical
  exact
    ∀ (k : ℕ) (T : Fin k → Bool → Option (Bool × Bool × Fin k)),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    let run := fun (z : Z) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option Z) (some z) (fun _ y => y.bind tick) t
    let sweep := fun (a e : Fin k) (r : ℕ) (f g : ℤ → Bool) (s : ℕ → Fin k) =>
      s 0 = a ∧
      (∀ i : ℕ, i ≤ r →
        let j := (r:ℤ) - i
        T (s i) (f j) = some (g j,false,s (i+1))) ∧
      T (s (r+1)) (f (-1)) = some (g (-1),true,e)
    ∀ (a e : Fin k) (r l t v : ℕ) (f g F G : ℤ → Bool) (z : Fin k),
    0 < l → (∀ i : ℤ, 0 ≤ i → F (i+l) = f i) →
    g 0 = true → g 1 = true →
    (∃ (b c : Bool) (u w : Fin k), T e true = some (b,true,u) ∧
      T u true = some (c,true,w)) →
    run (a,r,f) t = some (e,0,g) → t ≤ r+2 →
    run (a,(r:ℤ)+l,F) v = some (z,0,G) → v < t+l+4 →
    t = r+2 ∧
    (∀ i : ℤ, i < -1 ∨ (r:ℤ) < i → g i = f i) ∧
    ∃ s : ℕ → Fin k, sweep a e r f g s ∧
      ∀ i : ℕ, i ≤ r+1 →
        let h := (r:ℤ)-i
        run (a,r,f) i = some (s i,h,fun j : ℤ => if h < j ∧ j ≤ r then g j else f j)) := by
  intro k T Z tick run sweep a e r l t v f g F G z hl hF hg hg' ht h hr h' hv
  obtain ⟨x,hx,hx0,hxt,xrun⟩ := Tight.obtainPath (T := T) (t := t)
    (q := (a,(r:ℤ),f)) (e := (e,0,g)) h
  obtain ⟨y,hy,hy0,hyv,_⟩ := Tight.obtainPath (T := T) (t := v)
    (q := (a,(r:ℤ)+l,F)) (e := (z,0,G)) h'
  obtain ⟨i,hi,hn⟩ := Tight.neg hl hF hg hg' ht hx hx0 hxt hy hy0 (by rw [hyv]) hv
  have start : (x 0).2.1 = r := by rw [hx0]
  have stop : (x t).2.1 = 0 := by rw [hxt]
  have si := Tight.speed hx 0 i (by omega) hi
  have is' := Tight.speed hx i t hi le_rfl
  have eq : t = r+2 := by omega
  have ie : i = r+1 := by omega
  subst i
  subst t
  have pos (m : ℕ) (hm : m ≤ r+1) : (x m).2.1 = (r:ℤ)-m := by
    have := Tight.speed hx 0 m (by omega) (by omega)
    have := Tight.speed hx m (r+1) hm hi
    omega
  have pre (m : ℕ) (hm : m ≤ r+1) (j : ℤ) (hj : j ≤ (r:ℤ)-m ∨ (r:ℤ) < j) :
      (x m).2.2 j = f j := by
    rw [Tight.keep hx j 0 m (by omega) (by omega) (by
      intro u hu hu'
      rw [pos _ (by omega)]
      omega),hx0]
  have post (m : ℕ) (hm : m ≤ r+2) (j : ℤ) (hj : (r:ℤ)-m < j ∨ (r:ℤ) < j) :
      (x m).2.2 j = g j := by
    rw [← Tight.keep hx j m (r+2) hm le_rfl (by
      intro u hu hu'
      rw [pos _ (by omega)]
      omega),hxt]
  have step (m : ℕ) (hm : m ≤ r+1) :
      T (x m).1 (f ((r:ℤ)-m)) = some (g ((r:ℤ)-m),decide (m = r+1),(x (m+1)).1) := by
    obtain ⟨⟨b,d,s⟩,he,hw⟩ := Option.map_eq_some_iff.mp (hx m (by omega))
    have hp : (x (m+1)).2.1 = (x m).2.1 + (if d then (1:ℤ) else -1) :=
      congrArg (fun a : Tight.Z k => a.2.1) hw.symm
    have hd : d = decide (m = r+1) := by
      rw [pos m hm] at hp
      by_cases h : m = r+1
      · rw [h,stop] at hp
        cases d <;> simp [h] at hp ⊢ <;> omega
      · rw [pos _ (by omega)] at hp
        cases d <;> simp [h] at hp ⊢ <;> omega
    have hb := post (m+1) (by omega) ((r:ℤ)-m) (by omega)
    rw [← hw] at hb
    simp only [pos _ hm, ite_true] at hb
    rw [pos _ hm,pre _ hm _ (by omega)] at he
    rw [he,hb,hd,← hw]
  refine ⟨rfl,?_,fun m => (x m).1,⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    have he := Tight.keep hx j 0 (r+2) (by omega) le_rfl (by
      intro u hu hu'
      rw [pos _ (by omega)]
      omega)
    rw [hx0,hxt] at he
    exact he
  · exact congrArg Prod.fst hx0
  · intro m hm
    simpa only [decide_eq_false (show m ≠ r+1 by omega)] using step m (by omega)
  · have hh := step (r+1) le_rfl
    rw [hxt, show (r:ℤ)-((r+1:ℕ):ℤ) = -1 by omega] at hh
    simpa using hh
  · intro m hm
    change Tight.run T (a,(r:ℤ),f) m = _
    rw [xrun m (by omega)]
    congr 1
    refine Prod.ext rfl (Prod.ext (pos m hm) ?_)
    funext j
    dsimp only
    split
    · exact post _ (by omega) j (by omega)
    · exact pre _ hm j (by omega)
