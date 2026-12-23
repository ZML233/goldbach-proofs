import Mathlib.Data.Fintype.BigOperators

/- An entering-state word determines the complete work done beyond a cut.
   The lower constructions use a unary counter in each pass. Author 郎海成. -/
namespace TapeSpan

abbrev Tape := ℤ → Bool
abbrev Tab (α : Type) := α → Bool → Option (Bool × Bool × α)

def Run {α : Type} (M : Tab α) (s : α) (T : ℕ)
    (q : ℕ → α) (h : ℕ → ℤ) (a : ℕ → Tape) : Prop :=
  q 0 = s ∧ h 0 = 0 ∧ a 0 = (fun _ => false) ∧ M (q T) (a T (h T)) = none ∧
    ∀ t : ℕ, t < T →
      ∃ w r : Bool, M (q t) (a t (h t)) = some (w,r,q (t+1)) ∧
        h (t+1) = h t + (if r then (1 : ℤ) else -1) ∧
        a (t+1) = (fun i => if i = h t then w else a t i)

def cuts (h : ℕ → ℤ) (T : ℕ) (c : ℤ) :=
  (List.range T).filter (fun t => decide (min (h t) (h (t+1)) = c))

def Span (k r d : ℕ) :=
  ∃ (M : Tab (Fin k)) (s : Fin k) (T : ℕ) (q : ℕ → Fin k)
    (h : ℕ → ℤ) (a : ℕ → Tape), Run M s T q h a ∧
    (∀ c : ℤ, (cuts h T c).length ≤ r) ∧
    ∃ t : ℕ, t ≤ T ∧ d ≤ (h t).natAbs

variable {α : Type} {M : Tab α} {s : α} {q : ℕ → α} {h : ℕ → ℤ}
  {a : ℕ → Tape} {T : ℕ}

def focus (p : α) (x : ℤ) : Option (α × ℤ) := if 0 < x then some (p,x) else none

def clip (v : Tape) (c : ℤ) : Tape := fun i => if 0 < i then v (i+c) else false

inductive Local (M : Tab α) : Option (α × ℤ) → Tape → List α → ℕ → Prop
  | idle {v} : Local M none v [] 0
  | enter {p v l z} : Local M (some (p,1)) v l z → Local M none v (p :: l) z
  | stop {p x v} : M p (v x) = none → Local M (some (p,x)) v [] 1
  | step {p x v w r p' l z} : M p (v x) = some (w,r,p') →
      Local M (focus p' (x + (if r then (1 : ℤ) else -1)))
        (fun i => if i = x then w else v i) l z →
      Local M (some (p,x)) v l (z+1)

theorem Local.unique {u v l n m} (A : Local M u v l n) (B : Local M u v l m) :
    n = m := by
  induction A generalizing m with
  | idle => cases B; rfl
  | enter _ ih => cases B with | enter b => exact ih b
  | stop a => cases B with
    | stop => rfl
    | step b _ => simp [a] at b
  | step a _ ih => cases B with
    | stop b => simp [a] at b
    | step b B =>
      rw [a] at b
      cases b
      exact congrArg Nat.succ (ih B)

def entries (q : ℕ → α) (h : ℕ → ℤ) (c : ℤ) (t n : ℕ) :=
  (List.range' t n).filterMap fun i =>
    if h i ≤ c ∧ c < h (i+1) then some (q (i+1)) else none

def hits (h : ℕ → ℤ) (c : ℤ) (t n : ℕ) :=
  ((List.range' t n).filter fun i => decide (min (h i) (h (i+1)) = c)).length

def spent (h : ℕ → ℤ) (c : ℤ) (t n : ℕ) :=
  ((List.range' t n).filter fun i => decide (c < h i)).length

theorem entries_bound (R : Run M s T q h a) (c : ℤ) (t n : ℕ) (le : t+n ≤ T) :
    2 * (entries q h c t n).length + (if c < h t then 1 else 0) ≤ hits h c t n + 1 := by
  induction n generalizing t with
  | zero => simp [entries,hits]; split <;> omega
  | succ n ih =>
    specialize ih (t+1) (by omega)
    obtain ⟨_,r,_,step,_⟩ := R.2.2.2.2 t (by omega)
    simp only [entries,hits] at ih ⊢
    rw [List.range'_succ, List.filterMap_cons, List.filter_cons]
    simp only [decide_eq_true_eq]
    split_ifs <;> simp only [List.length_cons] <;> split_ifs at ih <;> omega

theorem local_trace (R : Run M s T q h a) (c : ℤ) (t n : ℕ) (ht : t+n = T) :
    Local M (focus (q t) (h t-c)) (clip (a t) c) (entries q h c t n)
      (spent h c t (n+1)) := by
  induction n generalizing t with
  | zero =>
    have eq : t = T := by omega
    by_cases side : c < h t
    · simp [focus,entries, spent,side]
      apply Local.stop
      simpa [clip,side,← eq] using R.2.2.2.1
    · simp [focus,entries,spent,side]
      exact .idle
  | succ n ih =>
    obtain ⟨w,r,go,move,write⟩ := R.2.2.2.2 t (by omega)
    specialize ih (t+1) (by omega)
    unfold entries spent
    rw [List.range'_succ, List.range'_succ, List.filterMap_cons, List.filter_cons]
    by_cases side : c < h t
    · simp only [not_le.mpr side,false_and,ite_false,side,decide_true,ite_true,List.length_cons]
      rw [show focus (q t) (h t-c) = some (q t,h t-c) by simp [focus,side]]
      have read : clip (a t) c (h t-c) = a t (h t) := by simp [clip,side]
      rw [← read] at go
      apply Local.step go
      have upd : clip (a (t+1)) c = (fun i => if i = h t-c then w else clip (a t) c i) := by
        funext i
        simp only [clip,write]
        split_ifs <;> first | rfl | omega
      rw [upd,show h (t+1)-c = (h t-c) + (if r then 1 else -1) by omega] at ih
      exact ih
    · have same : clip (a (t+1)) c = clip (a t) c := by
        funext i
        simp only [clip,write]
        split_ifs <;> first | rfl | omega
      rw [same] at ih
      simp only [focus,show ¬ 0 < h t-c by omega,ite_false,side,decide_false,
        Bool.false_eq_true,le_of_not_gt side,true_and]
      by_cases enters : c < h (t+1)
      · have pos : h (t+1)-c = 1 := by split_ifs at move <;> omega
        simp only [enters,ite_true]
        apply Local.enter
        rw [pos,show focus (q (t+1)) 1 = some (q (t+1),1) by simp [focus]] at ih
        exact ih
      · simp only [enters,ite_false]
        rw [show focus (q (t+1)) (h (t+1)-c) = none by simp [focus,le_of_not_gt enters]] at ih
        exact ih

theorem cut_work (R : Run M s T q h a) (c : ℕ) :
    Local M none (fun _ => false) (entries q h c 0 T) (spent h c 0 (T+1)) := by
  have z := local_trace R c 0 T (by omega)
  rw [R.2.1,R.2.2.1] at z
  rw [show focus (q 0) (0 - c) = none by simp [focus,show ¬ (c:ℤ)<0 by omega],
      show clip (fun _ => false) c = (fun _ => false) by funext i; simp [clip]] at z
  exact z

theorem visit (R : Run M s T q h a) (c : ℕ) (t : ℕ) (ht : t ≤ T) (pos : (c:ℤ) ≤ h t) :
    ∃ i, i ≤ T ∧ h i = c := by
  induction t with
  | zero => exact ⟨0,by omega,by have := R.2.1; omega⟩
  | succ t ih =>
    by_cases eq : h (t+1) = c
    · exact ⟨t+1,ht,eq⟩
    obtain ⟨_,r,_,step,_⟩ := R.2.2.2.2 t ht
    apply ih (by omega)
    split_ifs at step <;> omega

theorem less_work {c d : ℤ} (cd : c < d) (i : ℕ) (e : h i = d) (l : List ℕ) :
    (l.filter (fun t => decide (d < h t))).length + (if i ∈ l then 1 else 0) ≤
      (l.filter (fun t => decide (c < h t))).length := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases ht : i = t
    · subst t
      simp only [List.filter_cons, List.mem_cons, true_or, ite_true, decide_eq_true_eq,
        e,lt_irrefl,ite_false,cd,List.length_cons]
      omega
    · simp only [List.filter_cons,List.mem_cons,ht,false_or,decide_eq_true_eq]
      split_ifs <;> (try simp only [List.length_cons]) <;> split_ifs at ih <;> omega

theorem right_bound {k j : ℕ} {M : Tab (Fin k)} {s q}
    (R : Run M s T q h a) (bound : ∀ c, (cuts h T c).length ≤ 2*j-1)
    (t : ℕ) (ht : t ≤ T) (d : ℕ) (hd : (d:ℤ) ≤ h t) : d ≤ (k+1)^j := by
  let word (c : Fin d) := entries q h c.val 0 T
  have short (c : Fin d) : (word c).length ≤ j := by
    have A := entries_bound R c.val 0 T (by omega)
    have B := bound c.val
    unfold cuts at B
    rw [List.range_eq_range'] at B
    unfold hits at A
    unfold word
    omega
  have separate (x y : Fin d) (lt : x.val < y.val) (same : word x = word y) : False := by
    have X := cut_work R x.val
    have Y := cut_work R y.val
    unfold word at same
    rw [same] at X
    have equal := Local.unique X Y
    obtain ⟨i,hi,he⟩ := visit R y.val t ht (by omega)
    have strict := less_work (show (x.val:ℤ) < y.val by omega) i he (List.range (T+1))
    rw [ite_eq_left (List.mem_range.mpr (by omega)),List.range_eq_range'] at strict
    unfold spent at equal
    omega
  let enc (c : Fin d) (i : Fin j) := (word c)[i.val]?
  have inj : Function.Injective enc := by
    intro x y eq
    have same : word x = word y := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < j
      · exact congrFun eq ⟨i,hi⟩
      · rw [List.getElem?_eq_none (le_trans (short x) (by omega)),
            List.getElem?_eq_none (le_trans (short y) (by omega))]
    rcases lt_trichotomy x.val y.val with lt | e | gt
    · exact (separate x y lt same).elim
    · exact Fin.ext e
    · exact (separate y x gt same.symm).elim
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc inj

def reflect (M : Tab α) : Tab α := fun p b =>
  (M p b).map fun (w,r,p') => (w,!r,p')

theorem reflect_run (R : Run M s T q h a) :
    Run (reflect M) s T q (fun t => -h t) (fun t i => a t (-i)) := by
  obtain ⟨s0,h0,a0,last,step⟩ := R
  refine ⟨s0,by simp [h0],by simp [a0],by simp [reflect,last],?_⟩
  intro t ht
  obtain ⟨w,r,go,move,write⟩ := step t ht
  refine ⟨w,!r,by simp [reflect,go],?_,?_⟩
  · cases r <;> simp at move ⊢ <;> omega
  · funext i
    simp only [write]
    split_ifs <;> first | rfl | omega

theorem reflect_cuts (R : Run M s T q h a) (c : ℤ) :
    cuts (fun t => -h t) T c = cuts h T (-c-1) := by
  unfold cuts
  apply List.filter_congr
  intro t ht
  obtain ⟨_,r,_,step,_⟩ := R.2.2.2.2 t (List.mem_range.mp ht)
  apply decide_eq_decide.mpr
  change min (-h t) (-h (t+1)) = c ↔ min (h t) (h (t+1)) = -c-1
  split_ifs at step <;> omega

theorem upper {k j d : ℕ} (S : Span k (2*j-1) d) : d ≤ (k+1)^j := by
  obtain ⟨M,s,T,q,h,a,R,b,t,ht,hd⟩ := S
  by_cases pos : 0 ≤ h t
  · exact right_bound R b t ht d (by omega)
  · apply right_bound (reflect_run R) _ t ht d (by omega)
    intro c
    rw [reflect_cuts R]
    exact b _

end TapeSpan

namespace TapeSpan

variable {α : Type} {M : Tab α}

structure Config (α : Type) where
  q : α
  p : ℤ
  a : Tape

abbrev Budget := ℤ → ℕ

def Accept (M : Tab α) (u : Config α) (z : ℤ) (g : Budget) :=
  ∃ (T : ℕ) (q : ℕ → α) (h : ℕ → ℤ) (a : ℕ → Tape),
    q 0 = u.q ∧ h 0 = u.p ∧ a 0 = u.a ∧ h T = z ∧ M (q T) (a T (h T)) = none ∧
    (∀ t : ℕ, t < T →
      ∃ w r : Bool, M (q t) (a t (h t)) = some (w,r,q (t+1)) ∧
        h (t+1) = h t + (if r then (1 : ℤ) else -1) ∧
        a (t+1) = (fun i => if i = h t then w else a t i)) ∧
    ∀ c, hits h c 0 T ≤ g c

def Walk (M : Tab α) (u v : Config α) (g : Budget) :=
  ∀ (z : ℤ) (a b : Budget), (∀ c, g c + a c ≤ b c) →
    Accept M v z a → Accept M u z b

def band (x y : ℤ) (n : ℕ) : Budget := fun c => if x ≤ c ∧ c < y then n else 0

variable {u v w : Config α} {a b g : Budget}

theorem Walk.join (P : Walk M u v a) (Q : Walk M v w b)
    (le : ∀ c, a c + b c ≤ g c) : Walk M u w g := by
  intro z d e h A
  apply P z (fun c => b c + d c) e
  · intro c
    exact le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
      (le_trans (Nat.add_le_add_right (le c) _) (h c))
  exact Q z d _ (fun _ => le_rfl) A

theorem Walk.empty (M : Tab α) (u : Config α) (g : Budget) : Walk M u u g := by
  intro z d e h A
  obtain ⟨T,q,p,vv,eq,hp,ev,hz,stop,step,cost⟩ := A
  exact ⟨T,q,p,vv,eq,hp,ev,hz,stop,step,fun c =>
    le_trans (cost c) (le_trans (Nat.le_add_left _ _) (h c))⟩

def front (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => f i

theorem hits_next (h : ℕ → ℤ) (c : ℤ) (t n : ℕ) :
    hits h c t (n+1) = (if min (h t) (h (t+1)) = c then 1 else 0) + hits h c (t+1) n := by
  unfold hits
  rw [List.range'_succ,List.filter_cons]
  simp only [decide_eq_true_eq]
  split <;> simp [Nat.add_comm]

theorem hits_front (x : ℤ) (h : ℕ → ℤ) (c : ℤ) (t n : ℕ) :
    hits (front x h) c (t+1) n = hits h c t n := by
  induction n generalizing t with
  | zero => simp [hits]
  | succ n ih => rw [hits_next,hits_next,ih]; rfl

theorem Walk.step {b r : Bool} (go : M u.q (u.a u.p) = some (b,r,v.q))
    (hp : v.p = u.p + (if r then 1 else -1))
    (write : v.a = fun i => if i = u.p then b else u.a i)
    (cost : ∀ c, (if min u.p v.p = c then 1 else 0) ≤ g c) : Walk M u v g := by
  intro z d e le A
  obtain ⟨T,q,h,a,hq,he,ha,hz,stop,step,bd⟩ := A
  refine ⟨T+1,front u.q q,front u.p h,front u.a a,rfl,rfl,rfl,hz,stop,?_,?_⟩
  · intro t ht
    cases t with
    | zero =>
      refine ⟨b,r,?_,?_,?_⟩
      · simpa only [front,hq] using go
      · simpa only [front,he] using hp
      · exact ha.trans write
    | succ t => exact step t (by omega)
  · intro c
    rw [hits_next,hits_front]
    change (if min u.p (h 0) = c then 1 else 0) + hits h c 0 T ≤ e c
    rw [he]
    exact le_trans (Nat.add_le_add (cost c) (bd c)) (le c)

abbrev Bits := List Bool

def tape (p : ℤ) (L R : Bits) : Tape := fun i =>
  if i < p then L.getD (p-1-i).toNat false else R.getD (i-p).toNat false

def F (q : α) (p : ℤ) (L R : Bits) : Config α := ⟨q,p,tape p L R⟩
def B (q : α) (p : ℤ) (L R : Bits) : Config α := ⟨q,p-1,tape p L R⟩

theorem shift (p : ℤ) (L R : Bits) (b : Bool) :
    tape (p+1) (b::L) R = tape p L (b::R) := by
  funext i
  rcases lt_trichotomy i p with lt|eq|gt
  · simp only [tape,ite_eq_left lt,ite_eq_left (show i < p+1 by omega)]
    rw [show (p+1-1-i).toNat = (p-1-i).toNat + 1 by omega,List.getD_cons_succ]
  · subst i; simp [tape]
  · simp only [tape,ite_eq_right (show ¬i<p by omega),ite_eq_right (show ¬i<p+1 by omega)]
    rw [show (i-p).toNat = (i-(p+1)).toNat + 1 by omega,List.getD_cons_succ]

theorem update_R (p : ℤ) (L R : Bits) (b : Bool) :
    tape p L (b::R.tail) = fun i => if i = p then b else tape p L R i := by
  funext i
  rcases lt_trichotomy i p with lt|eq|gt
  · simp only [tape,ite_eq_left lt,ite_eq_right (ne_of_lt lt)]
  · subst i; simp [tape]
  · simp only [tape,ite_eq_right (not_lt.mpr gt.le),ite_eq_right (ne_of_gt gt)]
    generalize he : (i-p).toNat = n
    cases n with
    | zero => omega
    | succ n => rw [List.getD_cons_succ];simp [List.getD_eq_getElem?_getD]

theorem update_L (p : ℤ) (L R : Bits) (b : Bool) :
    tape p (b::L.tail) R = fun i => if i = p-1 then b else tape p L R i := by
  funext i
  rcases lt_trichotomy i (p-1) with lt|eq|gt
  · simp only [tape,ite_eq_left (show i<p by omega),ite_eq_right (ne_of_lt lt)]
    generalize he : (p-1-i).toNat = n
    cases n with
    | zero => omega
    | succ n => rw [List.getD_cons_succ];simp [List.getD_eq_getElem?_getD]
  · subst i; simp [tape,show p-1 < p by omega]
  · simp only [tape,ite_eq_right (show ¬i<p by omega),ite_eq_right (ne_of_gt gt)]

variable {q s : α} {L R : Bits} {b : Bool}

theorem one_cost (x y a d : ℤ) (lo : min x y = a) (hi : d = a+1) (c : ℤ) :
    (if min x y = c then 1 else 0) ≤ band a d 1 c := by
  unfold band
  split_ifs <;> omega

theorem FF (p : ℤ) (go : M q (R.getD 0 false) = some (b,true,s)) :
    Walk M (F q p L R) (F s (p+1) (b::L) R.tail) (band p (p+1) 1) := by
  apply Walk.step (b:=b) (r:=true)
  · simpa [F,B,tape] using go
  · rfl
  · exact (shift _ _ _ _).trans (update_R _ _ _ _)
  · exact one_cost p (p+1) p (p+1) (by omega) rfl

theorem FB (p : ℤ) (go : M q (R.getD 0 false) = some (b,false,s)) :
    Walk M (F q p L R) (B s p L (b::R.tail)) (band (p-1) p 1) := by
  apply Walk.step (b:=b) (r:=false)
  · simpa [F,B,tape] using go
  · dsimp [F,B]; omega
  · exact update_R _ _ _ _
  · exact one_cost p (p-1) (p-1) p (by omega) (by omega)

theorem BF (p : ℤ) (go : M q (L.getD 0 false) = some (b,true,s)) :
    Walk M (B q p L R) (F s p (b::L.tail) R) (band (p-1) p 1) := by
  apply Walk.step (b:=b) (r:=true)
  · simpa [F,B,tape,show p-1 < p by omega] using go
  · dsimp [F,B]; omega
  · exact update_L _ _ _ _
  · exact one_cost (p-1) p (p-1) p (by omega) (by omega)

theorem BB (p : ℤ) (go : M q (L.getD 0 false) = some (b,false,s)) :
    Walk M (B q p L R) (B s (p-1) L.tail (b::R)) (band (p-2) (p-1) 1) := by
  apply Walk.step (b:=b) (r:=false)
  · simpa [F,B,tape,show p-1 < p by omega] using go
  · dsimp [B]; omega
  · have Z := shift (p-1) L.tail R b
    rw [show p-1+1 = p by omega] at Z
    exact Z.symm.trans (update_L _ _ _ _)
  · exact one_cost (p-1) (p-1-1) (p-2) (p-1) (by omega) (by omega)

theorem realizes [Fintype α] {k r : ℕ} (small : Fintype.card α ≤ k) {d : ℕ} {v : Config α}
    (P : Walk M (F q 0 [] []) v g) (whereAt : v.p = d)
    (halt : M v.q (v.a v.p) = none) (bound : ∀ c, g c ≤ r) : Span k r d := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin k) (by simpa using small)
    (α:=α)
  let _ : Nonempty α := ⟨q⟩
  let D : Tab (Fin k) := fun i x =>
    (M (Function.invFun e i) x).map fun (w,r,u) => (w,r,e u)
  have sim (p : α) (x : Bool) : D (e p) x =
      (M p x).map (fun (w,r,u) => (w,r,e u)) := by
    simp [D,Function.leftInverse_invFun e.injective p]
  have fin : Accept M v d (fun _ => 0) := by
    exact ⟨0,fun _ => v.q,fun _ => v.p,fun _ => v.a,rfl,rfl,rfl,whereAt,halt,
      fun _ h => by omega,fun _ => by simp [hits]⟩
  obtain ⟨T,x,h,a,ix,h0,a0,endAt,stop,step,paid⟩ :=
    P d _ (fun _ => r) (by simpa using bound) fin
  refine ⟨D,e q,T,fun t => e (x t),h,a,⟨congrArg e ix,h0,?_,?_,?_⟩,?_,T,le_rfl,?_⟩
  · rw [a0]
    funext i; simp [F,tape,List.getD_eq_getElem?_getD]
  · rw [sim,stop];rfl
  · intro t ht
    obtain ⟨w,r,mv,move,write⟩ := step t ht
    exact ⟨w,r,by rw [sim,mv];rfl,move,write⟩
  · intro c
    unfold cuts
    rw [List.range_eq_range']
    exact paid c
  · omega

end TapeSpan

namespace TapeSpan

variable {α : Type} {M : Tab α} {u v w : Config α} {x y z : ℤ} {r n : ℕ}

theorem Walk.stitch (A : Walk M u v (band x y r)) (B : Walk M v w (band y z r))
    (xy : x ≤ y := by omega) (yz : y ≤ z := by omega) :
    Walk M u w (band x z r) := by
  apply A.join B
  intro c; unfold band; split_ifs <;> omega

theorem Walk.back (A : Walk M u v (band y z r)) (B : Walk M v w (band x y r))
    (xy : x ≤ y := by omega) (yz : y ≤ z := by omega) :
    Walk M u w (band x z r) := by
  apply A.join B
  intro c; unfold band; split_ifs <;> omega

def Z (i : ℕ) (L : Bits) := List.replicate i false ++ L

theorem zs (i : ℕ) (L : Bits) : Z (i+1) L = false :: Z i L := by
  simp [Z,List.replicate_succ]

theorem zz (i j : ℕ) (L : Bits) : Z i (Z j L) = Z (i+j) L := by
  simp only [Z,List.replicate_add,List.append_assoc]

theorem zt (i : ℕ) (L : Bits) : Z i (false::L) = Z (i+1) L := zz i 1 L

theorem zeros_blank (q : α) (p : ℤ) (L : Bits) (i : ℕ) :
    F q p L (Z i []) = F q p L [] := by
  have get (t : ℕ) : (Z i []).getD t false = false := by
    induction i generalizing t with
    | zero => simp [Z,List.getD_eq_getElem?_getD]
    | succ i ih =>
      rw [zs]
      cases t with
      | zero => rfl
      | succ t => exact ih t
  unfold F
  congr 1
  funext c; unfold tape; rw [get]; simp [List.getD_eq_getElem?_getD]

theorem ff_zeros (f : ℕ → α) (i : ℕ)
    (go : ∀ j, j < i → M (f (j+1)) false = some (false,true,f j))
    (p : ℤ) (L R : Bits) :
    Walk M (F (f i) p L (Z i R)) (F (f 0) (p+i) (Z i L) R) (band p (p+i) 1) := by
  induction i generalizing p L with
  | zero => simpa [Z] using Walk.empty M (F (f 0) p L R) (band p p 1)
  | succ i ih =>
    have A := FF (L:=L) (R:=false::Z i R) p (go i (by omega))
    have B := ih (fun j hj => go j (by omega)) (p+1) (false::L)
    rw [zt,show p+1+(i:ℤ) = p+((i+1:ℕ):ℤ) by omega] at B
    rw [zs i R]
    exact A.stitch B

theorem bb_zeros (f : ℕ → α) (i : ℕ)
    (go : ∀ j, j < i → M (f j) false = some (false,false,f (j+1)))
    (p : ℤ) (L R : Bits) :
    Walk M (B (f 0) p (Z i L) R) (B (f i) (p-i) L (Z i R)) (band (p-i-1) (p-1) 1) := by
  induction i generalizing f p R with
  | zero => simpa [Z] using Walk.empty M (B (f 0) p L R) (band (p-1) (p-1) 1)
  | succ i ih =>
    have A := BB (L:=false::Z i L) (R:=R) p (go 0 (by omega))
    have C := ih (fun j => f (j+1)) (fun j hj => go (j+1) (by omega)) (p-1) (false::R)
    rw [zt,show p-1-(i:ℤ) = p-((i+1:ℕ):ℤ) by omega,show p-1-1 = p-2 by omega] at C
    rw [zs i L]
    exact A.back C

abbrev State (n : ℕ) := Fin 8 × Fin (n+1)
def st (n : ℕ) (m : Fin 8) (i : ℕ) : State n := (m,⟨min i n,by omega⟩)

/- Mode 0 starts a group, 1 starts a segment, 2 lays zeros, 3 measures
   the segment, and 4 carries that length to the right. Modes 5 and 6
   count segments while erasing them. Mode 7 carries the group size. -/
def action (n : ℕ) (big : Bool) (m i : ℕ) (b : Bool) : Option (Bool × Bool × State n) :=
  match m, i, b with
  | 0, 0, _ => none
  | 0, j+1, _ => some (true,true,st n 1 (j+1))
  | 1, 0, _ => if big then some (true,false,st n 5 0) else none
  | 1, j+1, _ => some (true,true,st n 2 (j+1))
  | 2, 0, _ => some (true,false,st n 3 0)
  | 2, j+1, _ => some (false,true,st n 2 j)
  | 3, j, false => some (false,false,st n 3 (j+1))
  | 3, j, true => some (true,true,st n 4 j)
  | 4, j, false => some (false,true,st n 4 j)
  | 4, j, true => some (false,true,st n 1 (j-1))
  | 5, j, false => some (false,false,st n 5 j)
  | 5, j, true => some (false,false,st n 6 (j+1))
  | 6, j, false => some (false,false,st n 5 j)
  | 6, j, true => some (false,true,st n 7 j)
  | _, j, false => some (false,true,st n 7 j)
  | _, j, true => some (false,true,st n 0 (j-1))

def machine (n : ℕ) (big : Bool) : Tab (State n) := fun q => action n big q.1.val q.2.val

theorem call {i : ℕ} (m : Fin 8) (big : Bool) (hi : i ≤ n) :
    machine n big (st n m i) = action n big m.val i := by
  simp [machine,st,min_eq_left hi]

theorem segment (big : Bool) (i : ℕ) (hi : i+1 ≤ n) (p : ℤ) (L : Bits) :
    Walk (machine n big) (F (st n 1 (i+1)) p L [])
      (F (st n 1 i) (p+(i+1:ℕ)+2) (Z (i+2) (true::L)) [])
      (band p (p+(i+1:ℕ)+2) 3) := by
  let k := i+1
  let x : ℤ := p+1+k
  have A : Walk (machine n big) (F (st n 1 k) p L [])
      (F (st n 2 k) (p+1) (true::L) []) (band p (p+1) 1) := by
    apply FF (R:=[]) (b:=true)
    rw [call _ _ hi]
    rfl
  have A' := ff_zeros (M:=machine n big) (fun j => st n 2 j) k (by
    intro j hj
    rw [call _ _ (show j+1 ≤ n by omega)]
    rfl) (p+1) (true::L) []
  rw [zeros_blank] at A'
  have out := A.stitch A'
  have C : Walk (machine n big) (F (st n 2 0) x (Z k (true::L)) [])
      (B (st n 3 0) x (Z k (true::L)) [true]) (band (x-1) x 1) := by
    apply FB (R:=[]) (b:=true)
    rw [call _ _ (Nat.zero_le _)]
    rfl
  have D := bb_zeros (M:=machine n big) (fun j => st n 3 j) k (by
    intro j hj
    rw [call _ _ (show j ≤ n by omega)]
    rfl) x (true::L) [true]
  rw [show x-k = p+1 by omega,show p+1-1 = p by omega] at D
  have mid := C.back D
  have E : Walk (machine n big) (B (st n 3 k) (p+1) (true::L) (Z k [true]))
      (F (st n 4 k) (p+1) (true::L) (Z k [true])) (band p (p+1) 1) := by
    have P := BF (M:=machine n big) (L:=true::L) (R:=Z k [true])
      (q:=st n 3 k) (s:=st n 4 k) (b:=true) (p+1) (by rw [call _ _ hi];rfl)
    rw [show p+1-1=p by omega] at P
    exact P
  have J := ff_zeros (M:=machine n big) (fun _ => st n 4 k) k (by
    intro j hj
    rw [call _ _ hi]
    rfl) (p+1) (true::L) [true]
  have K : Walk (machine n big) (F (st n 4 k) x (Z k (true::L)) [true])
      (F (st n 1 i) (x+1) (Z (i+2) (true::L)) []) (band x (x+1) 1) := by
    rw [zs (i+1)]
    apply FF (R:=[true]) (b:=false)
    rw [call _ _ hi]
    rfl
  have ret := (E.stitch J).stitch K
  have both := out.join mid (g:=band p x 2) (by
    intro c; change band p x 1 c + band p x 1 c ≤ _
    unfold band; split_ifs <;> omega)
  rw [show p+((i+1:ℕ):ℤ)+2 = x+1 by omega]
  apply both.join ret
  intro c; unfold band; split_ifs <;> omega

end TapeSpan

namespace TapeSpan

variable {n : ℕ}

def width : ℕ → ℕ
  | 0 => 0
  | i+1 => i+1+2+width i

def volume : ℕ → ℕ
  | 0 => 0
  | i+1 => 1+width (i+1)+1+volume i

def packed : ℕ → Bits → Bits
  | 0,L => L
  | i+1,L => packed i (Z (i+2) (true::L))

theorem segments (big : Bool) (i : ℕ) (hi : i ≤ n) (p : ℤ) (L : Bits) :
    Walk (machine n big) (F (st n 1 i) p L [])
      (F (st n 1 0) (p+width i) (packed i L) []) (band p (p+width i) 3) := by
  induction i generalizing p L with
  | zero => simpa [width,packed] using Walk.empty (machine n big) (F (st n 1 0) p L []) (band p p 3)
  | succ i ih =>
    have P := segment big i hi p L
    have Q := ih (by omega) (p+(i+1:ℕ)+2) (Z (i+2) (true::L))
    rw [packed,width,show p+((i+1+2+width i:ℕ):ℤ) = p+(i+1:ℕ)+2+width i by omega]
    exact P.stitch Q

def scan (n i : ℕ) := if i = 0 then st n 5 0 else st n 6 i

theorem erase_segment (i : ℕ) (hi : i+1 ≤ n) (p : ℤ) (L R : Bits) :
    Walk (machine n true) (B (scan n i) (p+(i+1:ℕ)+2) (Z (i+2) (true::L)) R)
      (B (scan n (i+1)) p L (Z (i+3) R)) (band (p-1) (p+(i+1:ℕ)+2-1) 1) := by
  let x : ℤ := p+(i+1:ℕ)+2
  have A : Walk (machine n true) (B (scan n i) x (Z (i+2) (true::L)) R)
      (B (st n 5 i) (x-1) (Z (i+1) (true::L)) (false::R)) (band (x-2) (x-1) 1) := by
    rw [zs (i+1)]
    apply BB (L:=false::Z (i+1) (true::L)) (b:=false)
    by_cases e : i = 0
    · subst i
      rfl
    · rw [scan,ite_eq_right e,call _ _ (show i ≤ n by omega)]
      rfl
  have C := bb_zeros (M:=machine n true) (fun _ => st n 5 i) (i+1) (by
    intro j _
    rw [call _ _ (show i ≤ n by omega)]
    rfl) (x-1) (true::L) (false::R)
  rw [zt,show x-1-(i+1:ℕ) = p+1 by omega,show x-1-1=x-2 by omega,
      show p+1-1=p by omega] at C
  have D := BB (M:=machine n true) (L:=true::L) (R:=Z (i+2) R)
    (q:=st n 5 i) (s:=scan n (i+1)) (b:=false) (p+1) (by
      rw [call _ _ (show i ≤ n by omega)]
      rfl)
  rw [show p+1-1 = p by omega,show p+1-2 = p-1 by omega,← zs] at D
  exact (A.back C).back D

theorem erase_group (i : ℕ) (hi : i ≤ n) (p : ℤ) (L R : Bits) :
    Walk (machine n true) (B (st n 5 0) (p+width i) (packed i L) R)
      (B (scan n i) p L (Z (width i) R)) (band (p-1) (p+width i-1) 1) := by
  induction i generalizing p L with
  | zero =>
    simpa [width,packed,Z,scan] using
      Walk.empty (machine n true) (B (st n 5 0) p L R) (band (p-1) (p-1) 1)
  | succ i ih =>
    have P := ih (by omega) (p+(i+1:ℕ)+2) (Z (i+2) (true::L))
    have Q := erase_segment i hi p L (Z (width i) R)
    rw [zz] at Q
    rw [packed,width,show p+((i+1+2+width i:ℕ):ℤ) = p+(i+1:ℕ)+2+width i by omega]
    exact P.back Q

theorem group (i : ℕ) (hi : i+1 ≤ n) (p : ℤ) (L : Bits) :
    ∃ L' : Bits, Walk (machine n true) (F (st n 0 (i+1)) p L [])
      (F (st n 0 i) (p+1+width (i+1)+1) L' []) (band p (p+1+width (i+1)+1) 5) := by
  let k := i+1
  let x : ℤ := p+1+width k
  have A := FF (M:=machine n true) (q:=st n 0 k) (s:=st n 1 k) (R:=[]) (L:=L)
    (b:=true) p (by rw [call _ _ hi];rfl)
  have D := segments true k hi (p+1) (true::L)
  have out := A.join D (g:=band p x 3) (by
    intro c
    change band p (p+1) 1 c + band (p+1) x 3 c ≤ _
    unfold band; split_ifs <;> omega)
  have T := FB (M:=machine n true) (q:=st n 1 0) (s:=st n 5 0)
    (R:=[]) (L:=packed k (true::L)) (b:=true) x (by rfl)
  have E := erase_group k hi (p+1) (true::L) [true]
  rw [show p+1-1=p by omega] at E
  have mid := T.back E
  have J := BF (M:=machine n true) (L:=true::L) (R:=Z (width k) [true])
    (q:=scan n k) (s:=st n 7 k) (b:=false) (p+1) (by
      rw [scan,ite_eq_right (show k ≠ 0 by omega),call _ _ hi]
      rfl)
  rw [show p+1-1=p by omega] at J
  have G := ff_zeros (M:=machine n true) (fun _ => st n 7 k) (width k) (by
    intro j _
    rw [call _ _ hi]
    rfl) (p+1) (false::L) [true]
  have H := FF (M:=machine n true) (q:=st n 7 k) (s:=st n 0 i)
    (L:=Z (width k) (false::L)) (R:=[true]) (b:=false) x (by rw [call _ _ hi];rfl)
  have ret := (J.stitch G).stitch H
  have both := out.join mid (g:=band p x 4) (by
    intro c; unfold band; split_ifs <;> omega)
  refine ⟨_,both.join ret ?_⟩
  intro c
  change band p x 4 c + band p (x+1) 1 c ≤ band p (x+1) 5 c
  unfold band; split_ifs <;> omega

theorem groups (i : ℕ) (hi : i ≤ n) (p : ℤ) (L : Bits) :
    ∃ L' : Bits, Walk (machine n true) (F (st n 0 i) p L [])
      (F (st n 0 0) (p+volume i) L' []) (band p (p+volume i) 5) := by
  induction i generalizing p L with
  | zero =>
    refine ⟨L,?_⟩
    simpa [volume] using Walk.empty (machine n true) (F (st n 0 0) p L []) (band p p 5)
  | succ i ih =>
    obtain ⟨K,A⟩ := group i hi p L
    obtain ⟨J,B⟩ := ih (by omega) (p+1+width (i+1)+1) K
    refine ⟨J,?_⟩
    rw [volume,show p+((1+width (i+1)+1+volume i:ℕ):ℤ) =
        p+1+width (i+1)+1+volume i by omega]
    exact A.stitch B

theorem lower_two {k : ℕ} (size : 8*(n+1) ≤ k) : Span k 3 (width n) := by
  have P := segments false n (le_refl _) 0 []
  apply realizes (by simpa [State] using size) P
  · simp [F]
  · rfl
  · intro c; unfold band;split <;> omega

theorem lower_three {k : ℕ} (size : 8*(n+1) ≤ k) : Span k 5 (volume n) := by
  obtain ⟨L,P⟩ := groups n (le_refl _) 0 []
  apply realizes (by simpa [State] using size) P
  · simp [F]
  · rfl
  · intro c; unfold band;split <;> omega

end TapeSpan

namespace TapeSpan

theorem widths (i : ℕ) : 2 * width i = i^2 + 5*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [width]
    simp only [pow_succ,pow_zero,Nat.one_mul,Nat.mul_one,Nat.mul_add,Nat.add_mul] at ih ⊢
    omega

theorem volumes (i : ℕ) : 6 * volume i = i^3 + 9*i^2 + 20*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := widths (i+1)
    rw [volume]
    simp only [pow_succ,pow_zero,Nat.one_mul,Nat.mul_one,Nat.mul_add,Nat.add_mul] at ih h ⊢
    omega

theorem padded (n : ℕ) (hn : 4 ≤ n) :
    (n+2)^2 ≤ 2 * width n ∧ (n+2)^3 ≤ 6 * volume n := by
  rw [widths,volumes]
  have e : n+2 = n+1+1 := by omega
  rw [e]
  simp only [pow_succ,pow_zero,Nat.one_mul,Nat.mul_one,Nat.mul_add,Nat.add_mul]
  constructor <;> omega

theorem bounds (k : ℕ) (hk : 40 ≤ k) (j : ℕ) (hj : j = 2 ∨ j = 3) :
    (∀ d, Span k (2*j-1) d → d ≤ 3072*k^j) ∧
    (∃ d, Span k (2*j-1) d ∧ k^j ≤ 3072*d) := by
  let n := k/8-1
  have size : 8*(n+1) ≤ k := by omega
  have mul : k ≤ 8*(n+2) := by omega
  constructor
  · intro d S
    have h := le_trans (upper (j:=j) S) (Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) j)
    rw [Nat.mul_pow] at h
    exact le_trans h (Nat.mul_le_mul_right _ (by rcases hj with rfl|rfl <;> decide))
  · have low := Nat.pow_le_pow_left mul j
    rw [Nat.mul_pow] at low
    have pad := padded n (by omega)
    rcases hj with rfl|rfl
    · refine ⟨width n,lower_two size,?_⟩
      change k^2 ≤ 64 * (n+2)^2 at low
      omega
    · refine ⟨volume n,lower_three size,?_⟩
      change k^3 ≤ 512 * (n+2)^3 at low
      omega

end TapeSpan

theorem Conjectures.Goldbach.TmBlankTapeBoundedCrossingSpan : (by
  exact
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (x : ℤ → Bool) (T : ℕ)
        (q : ℕ → Fin k) (h : ℕ → ℤ) (a : ℕ → ℤ → Bool) =>
      q 0 = s ∧ h 0 = 0 ∧ a 0 = x ∧ M (q T) (a T (h T)) = none ∧
      (∀ t : ℕ, t < T →
        ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
          h (t+1) = h t + (if r then (1 : ℤ) else -1) ∧
          a (t+1) = (fun i => if i = h t then w else a t i))
    let cuts := fun (h : ℕ → ℤ) (T : ℕ) (c : ℤ) =>
      (List.range T).filter (fun t => decide (min (h t) (h (t+1)) = c))
    let span := fun (k r d : ℕ) =>
      ∃ (M : Tab k) (s : Fin k) (T : ℕ) (q : ℕ → Fin k)
        (h : ℕ → ℤ) (a : ℕ → ℤ → Bool),
        run k M s (fun _ => false) T q h a ∧
        (∀ c : ℤ, (cuts h T c).length ≤ r) ∧
        (∃ t : ℕ, t ≤ T ∧ d ≤ (h t).natAbs)
    ∃ C K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ k : ℕ, K ≤ k → ∀ j : ℕ, (j = 2 ∨ j = 3) →
        (∀ d : ℕ, span k (2*j-1) d → d ≤ C * k^j) ∧
        (∃ d : ℕ, span k (2*j-1) d ∧ k^j ≤ C * d)) := by
  exact ⟨3072,40,by decide,by decide,TapeSpan.bounds⟩
