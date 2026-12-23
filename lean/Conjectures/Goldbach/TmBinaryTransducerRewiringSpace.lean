import Mathlib

namespace TwinPhase

abbrev Tab := ℕ → Bool → Bool × ℕ
abbrev Test := List (List Bool × List Bool)
def run (M : Tab) (w : List Bool) :=
  w.foldl (fun (z : ℕ × List Bool) (b : Bool) =>
    ((M z.1 b).2, z.2 ++ [(M z.1 b).1])) ((0 : ℕ), ([] : List Bool))
def Ok (S : Test) (n : ℕ) (M : Tab) :=
  (∀ i : ℕ, i < n → ∀ b : Bool, 0 < (M i b).2 ∧ (M i b).2 < n) ∧
  (∀ x y : List Bool, (x,y) ∈ S → (run M x).2 = y)
def Live (S : Test) (n : ℕ) (M : Tab) :=
  Ok S n M ∧ (∀ i : ℕ, i < n →
    ∃ x y z : List Bool, (x ++ y,z) ∈ S ∧ (run M x).1 = i)
def Emb (n N : ℕ) (M A : Tab) :=
  ∃ f : ℕ → ℕ, f 0 = 0 ∧
    (∀ i : ℕ, i < n → f i < N) ∧
    (∀ i j : ℕ, i < n → j < n → f i = f j → i = j) ∧
    (∀ i : ℕ, i < n → ∀ b : Bool,
      A (f i) b = ((M i b).1, f (M i b).2))
def Route (S : Test) (n N : ℕ) (M P : Tab) :=
  ∃ (T : ℕ) (a : ℕ → Tab),
    Emb n N M (a 0) ∧ Emb n N P (a T) ∧
    (∀ t : ℕ, t ≤ T → Ok S N (a t)) ∧
    (∀ t : ℕ, t < T → ∃ (i : ℕ) (b : Bool), i < N ∧
      ∀ j : ℕ, j < N → ∀ c : Bool, (j ≠ i ∨ c ≠ b) → a t j c = a (t+1) j c)

abbrev state (M : Tab) (w : List Bool) := (run M w).1
abbrev out (M : Tab) (w : List Bool) := (run M w).2

lemma snoc (M : Tab) (w : List Bool) (b : Bool) :
    run M (w ++ [b]) = ((M (state M w) b).2, out M w ++ [(M (state M w) b).1]) := by
  simp [state, out, run, List.foldl_append]

lemma part {x y : List Bool} {a b : Bool} (h : x ++ [a] = y ++ [b]) : a = b ∧ x = y := by
  simpa using congrArg List.reverse h

lemma small {S : Test} {N : ℕ} {M : Tab} (ok : Ok S N M) (hn : 0 < N) (x : List Bool) :
    state M x < N := by
  induction x using List.reverseRecOn with
  | nil => exact hn
  | append_singleton w b ih =>
    rw [state, snoc]
    exact (ok.1 _ ih b).2

def twist (z v : Bool) := if z then !v else v
def lane (z h v : Bool) := if h then twist z v else v
def row (k i : ℕ) (v : Bool) := 5 + i + (if v then k else 0)
def head (h : Bool) : ℕ := if h then 2 else 1
def aux (h : Bool) : ℕ := if h then 4 else 3
def size (k : ℕ) := 2*k+5

-- States 1,2 select a row, and 3,4 return the requested bit.
def mach (k : ℕ) (z : Bool) : Tab := fun j b =>
  if j = 0 then (false, head b)
  else if j < 3 then (false, row k 0 (lane z (decide (j=2)) b))
  else if j < 5 then (lane z b (decide (j=4)), 1)
  else
    let v := decide (5+k ≤ j)
    let i := j - 5 - (if v then k else 0)
    if b then (false, aux v)
    else (decide (i=0), row k ((i+1) % k) v)

variable {k : ℕ}

lemma start (k : ℕ) (z h v : Bool) :
    run (mach k z) [h,v] = (row k 0 (lane z h v), [false,false]) := by
  cases h <;> rfl

lemma fromRow (k i : ℕ) (hi : i < k) (z v b : Bool) :
    mach k z (row k i v) b =
    if b then (false, aux v) else (decide (i=0), row k ((i+1) % k) v) := by
  have e : decide (5+k ≤ row k i v) = v := by
    cases v <;> simp [row]
    omega
  have e' : row k i v - 5 - (if v then k else 0) = i := by
    unfold row
    omega
  have hl : 5 ≤ row k i v := by unfold row; omega
  simp only [mach, ite_eq_right (by omega : row k i v ≠ 0), ite_eq_right (by omega : ¬ row k i v < 3),
    ite_eq_right (by omega : ¬ row k i v < 5), e, e']

lemma valid (hk : 0 < k) (z : Bool) (j : ℕ) (_hj : j < size k) (b : Bool) :
    0 < (mach k z j b).2 ∧ (mach k z j b).2 < size k := by
  have hrow (i : ℕ) (hi : i < k) (v : Bool) : 0 < row k i v ∧ row k i v < size k := by
    cases v <;> simp [row, size] <;> omega
  unfold mach
  split
  · cases b <;> simp [head, size]
  split
  · exact hrow _ hk _
  split
  · simp [size]
  dsimp only
  split
  · simp only [aux, size]
    split <;> omega
  · exact hrow _ (Nat.mod_lt _ hk) _

def lead (h v : Bool) : ℕ → List Bool
  | 0 => [h,v]
  | i+1 => lead h v i ++ [false]

def ask (h v : Bool) (i : ℕ) := (lead h v i ++ [true]) ++ [h]
def probe (M : Tab) (x : ℕ) (h : Bool) := (M (M x true).2 h).1
abbrev atRow (M : Tab) (h v : Bool) (i : ℕ) := state M (lead h v i)

lemma onRow (hk : 0 < k) (z h v : Bool) (i : ℕ) :
    atRow (mach k z) h v i = row k (i % k) (lane z h v) := by
  induction i with
  | zero => rw [atRow, state, lead, start, Nat.zero_mod]
  | succ i ih =>
    unfold atRow state
    unfold atRow at ih
    rw [lead, snoc, ih, fromRow _ _ (Nat.mod_lt _ hk)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]

lemma label (hk : 0 < k) (z h v : Bool) (i : ℕ) :
    mach k z (atRow (mach k z) h v i) true = (false, aux (lane z h v)) := by
  rw [onRow hk, fromRow _ _ (Nat.mod_lt _ hk)]
  rfl

lemma mark (hk : 0 < k) (z h v : Bool) (i : ℕ) :
    (mach k z (atRow (mach k z) h v i) false).1 = decide (i % k = 0) := by
  rw [onRow hk, fromRow _ _ (Nat.mod_lt _ hk)]
  rfl

lemma readBit (hk : 0 < k) (z h v b : Bool) (i : ℕ) :
    probe (mach k z) (atRow (mach k z) h v i) b = lane z b (lane z h v) := by
  unfold probe
  rw [label hk]
  cases lane z h v <;> rfl

lemma lead_out (M : Tab) (h v : Bool) (i : ℕ) :
    out M (lead h v (i+1)) =
    out M (lead h v i) ++ [(M (atRow M h v i) false).1] := by
  unfold out
  rw [lead, snoc]

lemma lead_step (M : Tab) (h v : Bool) (i : ℕ) :
    atRow M h v (i+1) = (M (atRow M h v i) false).2 := by
  unfold atRow state
  rw [lead, snoc]

lemma ask_out (M : Tab) (h v : Bool) (i : ℕ) :
    out M (ask h v i) =
    (out M (lead h v i) ++ [(M (atRow M h v i) true).1]) ++
      [probe M (atRow M h v i) h] := by
  unfold ask out
  rw [snoc]
  simp only [out, state, snoc]
  rfl

lemma answer (hk : 0 < k) (z h v : Bool) (i : ℕ) :
    out (mach k z) (ask h v i) = out (mach k false) (ask h v i) := by
  have e : out (mach k z) (lead h v i) = out (mach k false) (lead h v i) := by
    induction i with
    | zero => rw [lead, out, out, start, start]
    | succ i ih => rw [lead_out, lead_out, mark hk, mark hk, ih]
  rw [ask_out, ask_out, e, readBit hk, readBit hk, label hk, label hk]
  cases z <;> cases h <;> cases v <;> rfl

def ex (k : ℕ) (h v : Bool) (i : ℕ) :=
  (ask h v i, out (mach k false) (ask h v i))

def samples (k : ℕ) : Test :=
  [false,true].flatMap fun h =>
    [false,true].flatMap fun v =>
      (List.range (3*k+1)).map (ex k h v)

lemma mem_ex (k : ℕ) (h v : Bool) (i : ℕ) (hi : i ≤ 3*k) :
    ex k h v i ∈ samples k := by
  apply List.mem_flatMap.mpr
  refine ⟨h, by cases h <;> simp, List.mem_flatMap.mpr ?_⟩
  exact ⟨v, by cases v <;> simp, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩

lemma lawful (hk : 0 < k) (z : Bool) : Ok (samples k) (size k) (mach k z) := by
  refine ⟨valid hk z, ?_⟩
  intro x y hm
  obtain ⟨h, _, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, _, hm⟩ := List.mem_map.mp hm
  unfold ex at hm
  cases hm
  exact answer hk z h v i

lemma alive (hk : 0 < k) (z : Bool) : Live (samples k) (size k) (mach k z) := by
  refine ⟨lawful hk z, ?_⟩
  intro j hj
  have use_row (h v : Bool) (i : ℕ) (hi : i ≤ 3*k) (x y : List Bool)
      (he : x ++ y = ask h v i) (hj : state (mach k z) x = j) :
      ∃ x y t : List Bool, (x ++ y,t) ∈ samples k ∧ state (mach k z) x = j := by
    refine ⟨x,y, (ex k h v i).2, ?_, hj⟩
    rw [he]
    exact mem_ex k h v i hi
  by_cases hj5 : j < 5
  · interval_cases j
    · exact use_row false false 0 (by omega) [] (ask false false 0) rfl rfl
    · exact use_row false false 0 (by omega) [false] [false,true,false] rfl rfl
    · exact use_row true false 0 (by omega) [true] [false,true,true] rfl rfl
    · exact use_row false false 0 (by omega) ([false,false] ++ [true]) [false] rfl (by
        change (mach k z (atRow (mach k z) false false 0) true).2 = _
        rw [label hk]; rfl)
    · exact use_row false true 0 (by omega) ([false,true] ++ [true]) [false] rfl (by
        change (mach k z (atRow (mach k z) false true 0) true).2 = _
        rw [label hk]; rfl)
  · unfold size at hj
    obtain ⟨v,i,hi,e⟩ : ∃ (v : Bool) (i : ℕ), i < k ∧ row k i v = j := by
      by_cases h : j < 5+k
      · exact ⟨false, j-5, by omega, by simp [row]; omega⟩
      · exact ⟨true, j-5-k, by omega, by simp [row]; omega⟩
    apply use_row false v i (by omega) (lead false v i) [true,false] (by simp [ask])
    change atRow _ _ _ _ = _
    rw [onRow hk, Nat.mod_eq_of_lt hi]
    exact e

variable {M : Tab} {N : ℕ}

lemma forced (ok : Ok (samples k) N M) (h v : Bool) (i : ℕ) (hi : i ≤ 3*k) :
    out M (lead h v i) = out (mach k false) (lead h v i) ∧
    probe M (atRow M h v i) h = probe (mach k false) (atRow (mach k false) h v i) h := by
  have he : out M (ask h v i) = out (mach k false) (ask h v i) :=
    ok.2 _ _ (mem_ex k h v i hi)
  rw [ask_out, ask_out] at he
  exact ⟨(part (part he).2).2, (part he).1⟩

lemma read_ok (hk : 0 < k) (ok : Ok (samples k) N M) (h v : Bool) (i : ℕ) (hi : i ≤ 3*k) :
    probe M (atRow M h v i) h = v := by
  rw [(forced ok h v i hi).2, readBit hk]
  cases h <;> rfl

lemma mark_ok (hk : 0 < k) (ok : Ok (samples k) N M) (h v : Bool) (i : ℕ) (hi : i < 3*k) :
    (M (atRow M h v i) false).1 = decide (i % k = 0) := by
  have e := (forced ok h v (i+1) hi).1
  rw [lead_out, lead_out, mark hk] at e
  exact (part e).1

lemma follow {u v w y : Bool} {i j : ℕ}
    (he : atRow M u v i = atRow M w y j) (t : ℕ) :
    atRow M u v (i+t) = atRow M w y (j+t) := by
  induction t with
  | zero => exact he
  | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, lead_step, lead_step, ih]

-- Reading up to the next marker recovers the phase.
lemma same_phase (hk : 0 < k) (ok : Ok (samples k) N M)
    {a : ℕ} (ha : a = 0 ∨ a = k) {u v w y : Bool} {i j : Fin k}
    (he : atRow M u v (a+i.val) = atRow M w y (a+j.val)) : i = j := by
  have h₁ := mark_ok hk ok u v (a+i.val+(k-i.val)) (by omega)
  have h₂ := mark_ok hk ok w y (a+j.val+(k-i.val)) (by omega)
  rw [follow he (k-i.val), h₂] at h₁
  have e (x : ℕ) : (a+x) % k = x % k := by
    rcases ha with h|h
    · simp [h]
    · rw [h, Nat.add_mod_left]
  rw [Nat.add_assoc, Nat.add_assoc, e, e,
    show i.val+(k-i.val)=k by omega, Nat.mod_self] at h₁
  have h : (j.val+(k-i.val)) % k = 0 := of_decide_eq_true h₁
  by_cases hlt : j.val + (k-i.val) < k
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : k ≤ j.val + (k-i.val)),
        Nat.mod_eq_of_lt (by omega : j.val + (k-i.val) - k < k)] at h
    omega

def track (M : Tab) (a : ℕ) (h : Bool) (i : Fin k) (v : Bool) :=
  atRow M h v (a+i.val)

lemma unique_track (hk : 0 < k) (ok : Ok (samples k) N M)
    {a : ℕ} (ha : a = 0 ∨ a = k) (h : Bool) (i j : Fin k) (v w : Bool)
    (he : track M a h i v = track M a h j w) : i = j ∧ v = w := by
  refine ⟨same_phase hk ok ha he, ?_⟩
  have hv := read_ok hk ok h v (a+i.val) (by omega)
  unfold track at he
  rw [he, read_ok hk ok _ _ _ (by omega)] at hv
  exact hv.symm

open Finset

-- A family of 2k distinct states plus k more, with at most one shared state.
lemma crowd (A : Fin k → Bool → ℕ) (B : Fin k → ℕ) (q : ℕ)
    (ha : ∀ i j v w, A i v = A j w → i = j ∧ v = w)
    (hb : Function.Injective B) (la : ∀ i v, A i v < N) (lb : ∀ i, B i < N)
    (hx : ∀ i j v, B i = A j v → B i = q) : 3*k ≤ N+1 := by
  let f : Fin k × Bool → ℕ := fun x => A x.1 x.2
  let X := univ.image f
  let Y := univ.image B
  have finj : Function.Injective f := by
    intro i j h
    exact Prod.ext (ha _ _ _ _ h).1 (ha _ _ _ _ h).2
  have cx : X.card = k*2 := by
    unfold X
    rw [card_image_of_injective _ finj]
    simp
  have cy : Y.card = k := by
    unfold Y
    rw [card_image_of_injective _ hb]
    simp
  have c : X ∪ Y ⊆ range N := by
    intro x h
    apply mem_range.mpr
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact la _ _
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact lb _
  have d : X ∩ Y ⊆ {q} := by
    intro x h
    obtain ⟨h1,h2⟩ := mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h2
    obtain ⟨j,_,e⟩ := mem_image.mp h1
    exact mem_singleton.mpr (hx _ _ _ e.symm)
  have h := card_union_add_card_inter X Y
  have g := card_le_card c
  have p := card_le_card d
  rw [card_singleton] at p
  rw [card_range] at g
  omega

-- In the second lap, the two answers are either equal everywhere or opposite everywhere.
def Mode (k : ℕ) (M : Tab) (z : Bool) : Prop :=
  ∀ (i : Fin k) (v : Bool), probe M (track M k false i v) true = twist z v

lemma exists_mode (hk : 0 < k) (hn : 0 < N) (hc : N+1 < 3*k)
    (ok : Ok (samples k) N M) : ∃ z : Bool, Mode k M z := by
  have hp : ∃ i : Fin k, ∀ v : Bool, ∃ w : Bool, track M 0 false i v = track M 0 true i w := by
    by_contra! bad
    choose f hf using bad
    have hc' := crowd (N := N) (track M 0 true) (fun i => track M 0 false i (f i)) 0
      (unique_track hk ok (.inl rfl) true)
      (fun i j he => (unique_track hk ok (.inl rfl) false i j (f i) (f j) he).1)
      (fun i v => small ok hn _) (fun i => small ok hn _) (by
        intro i j v h
        have e : i = j := same_phase hk ok (.inl rfl) h
        subst j
        exact (hf i v h).elim)
    omega
  obtain ⟨i, hh⟩ := hp
  obtain ⟨z,hz⟩ := hh false
  obtain ⟨w,hw⟩ := hh true
  have hne : z ≠ w := by
    rintro rfl
    exact Bool.false_ne_true (unique_track hk ok (.inl rfl) false i i _ _ (hz.trans hw.symm)).2
  have paired (v : Bool) : track M 0 false i v = track M 0 true i (twist z v) := by
    cases v
    · cases z <;> exact hz
    · cases z <;> cases w <;> first | exact hw | contradiction
  refine ⟨z, ?_⟩
  intro j v
  have e := follow (paired v) (k+j.val-i.val)
  rw [show 0 + i.val + (k+j.val-i.val) = k+j.val by omega] at e
  unfold track
  rw [e, read_ok hk ok _ _ _ (by omega)]

lemma twist_eq {z w v : Bool} (e : twist z v = twist w v) : z = w := by
  cases v <;> cases z <;> cases w <;> first | rfl | contradiction

lemma mode_unique {z w : Bool} (hk : 0 < k) (hz : Mode k M z) (hw : Mode k M w) : z = w :=
  twist_eq ((hz ⟨0,hk⟩ false).symm.trans (hw ⟨0,hk⟩ false))

-- One of the two lanes avoids the edited state on its second query.
lemma stable {M' : Tab} {z w : Bool} (hk : 0 < k) (hn : 0 < N) (hc : N+1 < 3*k)
    (ok : Ok (samples k) N M) (ok' : Ok (samples k) N M')
    (hz : Mode k M z) (hw : Mode k M' w) (q : ℕ)
    (edit : ∀ j, j < N → j ≠ q → ∀ b, M j b = M' j b) : z = w := by
  by_contra hzw
  let v := !(M q false).1
  let B : Fin k → ℕ := fun i => track M k false i v
  have hv (i : Fin k) : probe M (B i) false = v := read_ok hk ok _ _ _ (by omega)
  have safe (i : Fin k) : (M (B i) true).2 ≠ q := by
    intro e
    have f := hv i
    unfold probe at f
    rw [e] at f
    unfold v at f
    cases h : (M q false).1 <;> simp [h] at f
  have hc' := crowd (N := N) (track M' k false) B q
    (unique_track hk ok' (.inr rfl) false)
    (fun i j he => (unique_track hk ok (.inr rfl) false i j v v he).1)
    (fun _ _ => small ok' hn _) (fun _ => small ok hn _) (by
      intro i j u h
      by_contra hq
      have hB : B i < N := small ok hn _
      have inv (b : Bool) : probe M (B i) b = probe M' (track M' k false j u) b := by
        rw [← h]
        unfold probe
        rw [← edit _ hB hq true, edit _ (ok.1 _ hB true).2 (safe i) b]
      have vu : v = u := (hv i).symm.trans
        ((inv false).trans (read_ok hk ok' false u (k+j.val) (by omega)))
      subst u
      exact hzw (twist_eq ((hz i v).symm.trans ((inv true).trans (hw j v)))))
  omega

lemma embedded {A : Tab} {z : Bool} (hk : 0 < k) (emb : Emb (size k) N (mach k z) A) :
    Mode k A z := by
  obtain ⟨f, h0, _, _, h⟩ := emb
  have sm (x : List Bool) : state (mach k z) x < size k :=
    small (lawful hk z) (by unfold size; omega) x
  have lift (x : List Bool) : state A x = f (state (mach k z) x) := by
    induction x using List.reverseRecOn with
    | nil => exact h0.symm
    | append_singleton x b ih =>
      unfold state
      rw [snoc, snoc, ih, h _ (sm x)]
  intro i v
  let x := lead false v (k+i.val)
  change probe A (state A x) true = _
  rw [lift]
  have e : probe A (f (state (mach k z) x)) true = probe (mach k z) (state (mach k z) x) true := by
    unfold probe
    rw [h _ (sm x) true]
    have hh := congrArg Prod.fst (h _ (valid hk z _ (sm x) true).2 true)
    exact hh
  rw [e]
  exact readBit hk z false v true (k+i.val)

lemma blocked (hk : 0 < k) (hn : 0 < N) (hc : N+1 < 3*k) :
    ¬ Route (samples k) (size k) N (mach k false) (mach k true) := by
  rintro ⟨T,a,e0,eT,ok,step⟩
  have all_modes (t : ℕ) (ht : t ≤ T) : Mode k (a t) false := by
    induction t with
    | zero => exact embedded hk e0
    | succ t ih =>
      obtain ⟨q,b,_,he⟩ := step t ht
      obtain ⟨w,hw⟩ := exists_mode hk hn hc (ok (t+1) ht)
      have ef := stable hk hn hc (ok t (by omega)) (ok (t+1) ht) (ih (by omega)) hw q
        (fun j hj hq c => he j hj c (.inl hq))
      exact ef.symm ▸ hw
  exact Bool.false_ne_true (mode_unique hk (all_modes T le_rfl) (embedded hk eT))

end TwinPhase

theorem Conjectures.Goldbach.TmBinaryTransducerRewiringSpace : (by
  exact
    let Tab := ℕ → Bool → Bool × ℕ
    let Test := List (List Bool × List Bool)
    let evalW := fun (M : Tab) (w : List Bool) =>
      w.foldl (fun (z : ℕ × List Bool) (b : Bool) =>
        ((M z.1 b).2, z.2 ++ [(M z.1 b).1])) ((0 : ℕ), ([] : List Bool))
    let ok := fun (S : Test) (n : ℕ) (M : Tab) =>
      (∀ i : ℕ, i < n → ∀ b : Bool, 0 < (M i b).2 ∧ (M i b).2 < n) ∧
      (∀ x y : List Bool, (x,y) ∈ S → (evalW M x).2 = y)
    let live := fun (S : Test) (n : ℕ) (M : Tab) =>
      ok S n M ∧ (∀ i : ℕ, i < n →
        ∃ x y z : List Bool, (x ++ y,z) ∈ S ∧ (evalW M x).1 = i)
    let embeds := fun (n N : ℕ) (M A : Tab) =>
      ∃ f : ℕ → ℕ, f 0 = 0 ∧
        (∀ i : ℕ, i < n → f i < N) ∧
        (∀ i j : ℕ, i < n → j < n → f i = f j → i = j) ∧
        (∀ i : ℕ, i < n → ∀ b : Bool,
          A (f i) b = ((M i b).1, f (M i b).2))
    let path := fun (S : Test) (n N : ℕ) (M P : Tab) =>
      ∃ (T : ℕ) (a : ℕ → Tab),
        embeds n N M (a 0) ∧ embeds n N P (a T) ∧
        (∀ t : ℕ, t ≤ T → ok S N (a t)) ∧
        (∀ t : ℕ, t < T → ∃ (i : ℕ) (b : Bool), i < N ∧
          ∀ j : ℕ, j < N → ∀ c : Bool, (j ≠ i ∨ c ≠ b) → a t j c = a (t+1) j c)
    ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ,
      ∃ (n : ℕ) (S : Test) (M P : Tab),
        B < n ∧ live S n M ∧ live S n P ∧
        (∀ r : ℕ, d * r < n → ¬ path S n (n+r) M P)) := by
  change ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ,
    ∃ (n : ℕ) (S : TwinPhase.Test) (M P : TwinPhase.Tab),
      B < n ∧ TwinPhase.Live S n M ∧ TwinPhase.Live S n P ∧
      (∀ r : ℕ, d * r < n → ¬ TwinPhase.Route S n (n+r) M P)
  refine ⟨4, by decide, ?_⟩
  intro B
  let k := B+20
  have hk : 0 < k := by unfold k; omega
  refine ⟨TwinPhase.size k, TwinPhase.samples k, TwinPhase.mach k false, TwinPhase.mach k true,
    by unfold TwinPhase.size k; omega, TwinPhase.alive hk false, TwinPhase.alive hk true, ?_⟩
  intro r hr
  apply TwinPhase.blocked hk
  · unfold TwinPhase.size
    omega
  · unfold TwinPhase.size at *
    unfold k at *
    omega
