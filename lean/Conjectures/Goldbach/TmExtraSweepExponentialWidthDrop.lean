import Mathlib

/- Separate one and two passes by comparing two blocks with a reused register. -/

section
namespace ES
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k
abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def stepAt {k : ℕ} (M : Machine k) (c : State k) : Option (State k) :=
          let x := c.2.1
          let f := c.2.2
          let row := M c.1
          ((if f x then row.2 else row.1)).map fun (w, right, q) =>
            (q, x + (if right then (1 : ℤ) else -1),
              fun i : ℤ => if i = x then w else f i)
def valid {k : ℕ} (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
        (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧
          stepAt M (z T) = none
abbrev Reg (n : ℕ) := (Fin n → Bool) × Bool
def same (n : ℕ) (f : ℤ → Bool) := (List.range (2*n)).all (fun i => f (i : ℤ) == f (↑(2*n+i) : ℤ))
def result (n : ℕ) (f : ℤ → Bool) := if same n f then (fun j : ℤ => if j = (↑(4*n) : ℤ) then decide (f j = false) else f j) else f
def fits (n k T : ℕ) :=
      ∃ (M : Machine k) (q : Fin k), ∀ f : ℤ → Bool,
          ∃ z : ℕ → State k, valid M z T ∧ z 0 = (q,0,f) ∧ (z T).2 = (0,result n f)
end ES
end

section
namespace ES
def trial (n i : ℕ) : ℕ := if i < n then 2*n+i else 10*n+i
def good (n : ℕ) (f : ℤ → Bool) (t : ℕ) : Prop :=
  ∀ i : ℕ, i < 2*n → trial n i < t → f (i:ℤ) = f (↑(2*n+i):ℤ)
def data (n : ℕ) (f : ℤ → Bool) (t : ℕ) (j : Fin n) :=
  if 9*n+j.val < t then f (↑(n+j.val):ℤ) else if j.val < t then f (j.val:ℤ) else false
noncomputable def mem (n : ℕ) (f : ℤ → Bool) (t : ℕ) : Reg n := by
  classical
  exact (data n f t, decide (good n f t))
theorem m0 (n : ℕ) (f g : ℤ → Bool) : mem n f 0 = mem n g 0 := by
  simp [mem,good]
  funext j
  simp [data]
theorem used {n i : ℕ} (hi : i < 2*n) (f g : ℤ → Bool)
    (h : data n f (trial n i) = data n g (trial n i)) : f i = g i := by
  by_cases hn : i < n
  · have e := congrFun h ⟨i,hn⟩
    simp only [data,trial,ite_eq_left hn] at e
    simp [show ¬9*n+i < 2*n+i by omega,show i < 2*n+i by omega] at e
    exact e
  · have e := congrFun h ⟨i-n,by omega⟩
    simp only [data,trial,ite_eq_right hn] at e
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show n+(i-n) = i by omega] at e
    exact e
theorem doneFlag (n : ℕ) (f : ℤ → Bool) : good n f (12*n) ↔ same n f = true := by
  simp only [same,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · exact fun h i hi => h i hi (by unfold trial; split <;> omega)
  · exact fun h i hi _ => h i hi
theorem good_step {n t : ℕ} {f g : ℤ → Bool}
    (h : good n f t → good n g t) (hd : data n f t = data n g t)
    (hr : ∀ i, i < 2*n → trial n i = t → f (↑(2*n+i):ℤ) = g (↑(2*n+i):ℤ))
    (hf : good n f (t+1)) : good n g (t+1) := by
  intro i hi ht
  by_cases a : trial n i = t
  · subst t
    rw [← used hi f g hd,← hr i hi rfl]
    exact hf i hi ht
  exact h (fun j hj tj => hf j hj (by omega)) i hi (by omega)
end ES
end

section
namespace ES

def pos (n t : ℕ) : ℤ :=
  if t ≤ 4*n then (t:ℤ) else if t ≤ 8*n then (8*n:ℤ)-t
  else if t ≤ 12*n then (t:ℤ)-8*n else (16*n:ℤ)-t

def tape (n : ℕ) (f : ℤ → Bool) (t : ℕ) := if 12*n < t then result n f else f

def write (n : ℕ) (f : ℤ → Bool) (t : ℕ) :=
  if t = 12*n then result n f (pos n t) else tape n f t (pos n t)

def right (n t : ℕ) : Bool := decide (t < 4*n ∨ 8*n ≤ t ∧ t < 12*n)

theorem motion {n : ℕ} (hn : 1 ≤ n) :
    pos n 0 = 0 ∧ pos n (16*n) = 0 ∧ (∀ f, tape n f 0 = f) ∧
    (∀ f, tape n f (16*n) = result n f) ∧
    (∀ t, t < 16*n → pos n (t+1) = pos n t + (if right n t then (1 : ℤ) else -1)) ∧
    (∀ f t, t < 16*n → ∀ i,
      tape n f (t+1) i = if i = pos n t then write n f t else tape n f t i) := by
  refine ⟨by simp [pos],?_,fun f => by simp [tape],fun f => ite_eq_left (by omega),?_,?_⟩
  · unfold pos
    split_ifs <;> omega
  · intro t _
    simp only [pos,right,decide_eq_true_eq]
    split_ifs <;> omega
  · intro f t _ i
    by_cases ht : t = 12*n
    · subst t
      have hp : pos n (12*n) = (↑(4*n) : ℤ) := by unfold pos; split_ifs <;> omega
      simp only [write,tape,hp,ite_true,Nat.lt_succ_self,lt_self_iff_false,ite_false]
      by_cases hi : i = (↑(4*n) : ℤ)
      · rw [hi,ite_eq_left rfl]
      · rw [ite_eq_right hi]
        unfold result
        split
        · exact ite_eq_right hi
        · rfl
    · have he : tape n f (t+1) = tape n f t := by
        simp only [tape,show 12*n < t+1 ↔ 12*n < t by omega]
      rw [he,write,ite_eq_right ht]
      split
      · next h => rw [h]
      · rfl

end ES
end

section
namespace ES

theorem compile {n : ℕ} (hn : 1 ≤ n) (mem : (ℤ → Bool) → ℕ → Reg n) (pos : ℕ → ℤ)
    (tape : (ℤ → Bool) → ℕ → ℤ → Bool) (w : (ℤ → Bool) → ℕ → Bool)
    (right : ℕ → Bool) (hm : ∀ f g, mem f 0 = mem g 0) (hp : pos 0 = 0)
    (hp' : pos (16*n) = 0) (ht : ∀ f, tape f 0 = f)
    (ht' : ∀ f, tape f (16*n) = result n f)
    (hs : ∀ t, t < 16*n → pos (t+1) = pos t + (if right t then (1 : ℤ) else -1))
    (hu : ∀ f t, t < 16*n → ∀ i, tape f (t+1) i = if i = pos t then w f t else tape f t i)
    (hc : ∀ f g t, t < 16*n → mem f t = mem g t → tape f t (pos t) = tape g t (pos t) →
      mem f (t+1) = mem g (t+1) ∧ w f t = w g t) :
    fits n (32*n*2^n+2) (16*n) := by
  classical
  let k := 32*n*2^n+2
  let S := Option (Fin (16*n) × Reg n)
  have hcard : Fintype.card S ≤ Fintype.card (Fin k) := by
    simp only [S,k,Reg,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_bool]
    ring_nf
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let code (t : ℕ) (m : Reg n) : S := if h : t < 16*n then some (⟨t,h⟩,m) else none
  let act : S → Bool → Option (Move k) := fun s b => match s with
    | none => none
    | some (t,m) =>
      if h : ∃ f, mem f t = m ∧ tape f t (pos t) = b then
        some (w h.choose t,right t,e (code (t.val+1) (mem h.choose (t.val+1))))
      else none
  let rr (s : S) := (act s false,act s true)
  let M : Machine k := Function.extend e rr (fun _ => (none,none))
  have atE (s : S) (b : Bool) : (if b then (M (e s)).2 else (M (e s)).1) = act s b := by
    rw [show M (e s) = rr s from e.injective.extend_apply _ _ _]
    cases b <;> rfl
  have ha (f : ℤ → Bool) (t : ℕ) (hlt : t < 16*n) :
      act (code t (mem f t)) (tape f t (pos t)) =
      some (w f t,right t,e (code (t+1) (mem f (t+1)))) := by
    have hv : ∃ g, mem g t = mem f t ∧ tape g t (pos t) = tape f t (pos t) := ⟨f,rfl,rfl⟩
    obtain ⟨h1,h2⟩ := hc hv.choose f t hlt hv.choose_spec.1 hv.choose_spec.2
    simp only [show code t (mem f t) = some (⟨t,hlt⟩,mem f t) by simp [code,hlt],
      act, dite_eq_left hv,h1,h2]
  let f₀ : ℤ → Bool := fun _ => false
  have hz : 0 < 16*n := Nat.mul_pos (by decide) hn
  refine ⟨M,e (some (⟨0,hz⟩,mem f₀ 0)),?_⟩
  intro f
  let z : ℕ → State k := fun t => (e (code t (mem f t)),pos t,tape f t)
  refine ⟨z,⟨?_,?_⟩,?_,?_⟩
  · intro t hlt
    simp only [stepAt,z,atE,ha f t hlt,Option.map_some,← hs t hlt,← funext (hu f t hlt)]
  · have he : code (16*n) (mem f (16*n)) = none := by simp [code]
    simp only [stepAt,z,atE,he,act,Option.map_none]
  · simp only [z,hm f f₀,hp,ht,code,dite_eq_left hz]
  · simp only [z,hp',ht']

end ES
end

section
namespace ES
theorem update {n t : ℕ} {f g : ℤ → Bool}
    (he : data n f t = data n g t) (hb : tape n f t (pos n t) = tape n g t (pos n t)) :
    data n f (t+1) = data n g (t+1) := by
  funext j
  have hj := congrFun he j
  unfold data at hj ⊢
  by_cases h : t = 9*n+j.val
  · have u : pos n t = (↑(n+j.val):ℤ) := by unfold pos;split_ifs <;> omega
    rw [show (tape n f t) = f by simp [tape,show ¬12*n < t by omega],
        show (tape n g t) = g by simp [tape,show ¬12*n < t by omega],u] at hb
    rw [ite_eq_left (by omega),ite_eq_left (by omega),hb]
  by_cases h' : t = j.val
  · have u : pos n t = j.val := by unfold pos;split_ifs <;> omega
    rw [show (tape n f t) = f by simp [tape,show ¬12*n < t by omega],
        show (tape n g t) = g by simp [tape,show ¬12*n < t by omega],u] at hb
    simpa only [ite_eq_right (show ¬9*n+j.val < t+1 by omega),ite_eq_left (show j.val < t+1 by omega)] using hb
  simp only [show (9*n+j.val<t+1) = (9*n+j.val<t) by apply propext;omega,
    show (j.val<t+1) = (j.val<t) by apply propext;omega]
  exact hj
theorem upper {n : ℕ} (hn : 1 ≤ n) : fits n (32*n*2^n+2) (16*n) := by
  classical
  obtain ⟨u,v,a,b,c,d⟩ := motion hn
  apply compile hn (mem n) (pos n) (tape n) (write n) (right n) (m0 n) u v a b c d
  intro f g t _ he hb
  simp only [mem, Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨hd, hh⟩ := he
  have hr (i : ℕ) (hi : i < 2*n) (h : trial n i = t) :
      f (↑(2*n+i):ℤ) = g (↑(2*n+i):ℤ) := by
    unfold trial at h
    have u : pos n t = (↑(2*n+i):ℤ) := by unfold pos;split_ifs at * <;> omega
    have l : ¬12*n < t := by split at h <;> omega
    simpa only [tape,ite_eq_right l,u] using hb
  constructor
  · have heq : good n f (t+1) ↔ good n g (t+1) :=
      ⟨good_step hh.mp hd hr,good_step hh.mpr hd.symm (fun i j l => (hr i j l).symm)⟩
    simp only [mem,Prod.mk.injEq,decide_eq_decide]
    exact ⟨update hd hb,heq⟩
  · by_cases e : t = 12*n
    · subst t
      have u : same n f = same n g := Bool.eq_iff_iff.mpr ((doneFlag n f).symm.trans (hh.trans (doneFlag n g)))
      simp only [tape,lt_self_iff_false,ite_false] at hb
      simp only [write,ite_true,result,u]
      split_ifs <;> simp [hb]
    · simpa only [write,ite_eq_right e] using hb
end ES
end

section
namespace ES
namespace LB

variable {k n : ℕ} {M : Machine k} {q : Fin k}
    {z : (ℤ → Bool) → ℕ → State k}

lemma speed {a b : State k} (h : stepAt M a = some b) :
    a.2.1 - 1 ≤ b.2.1 ∧ b.2.1 ≤ a.2.1 + 1 ∧
      ∀ j, j ≠ a.2.1 → b.2.2 j = a.2.2 j := by
  unfold stepAt at h
  obtain ⟨⟨w,d,v⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_,?_,fun j hj => ite_eq_right hj⟩ <;> cases d <;> simp
  omega

lemma sync {a b c d : State k} (ha : stepAt M a = some c) (hb : stepAt M b = some d)
    (hq : a.1 = b.1) (hi : a.2.1 = b.2.1) (hf : a.2.2 a.2.1 = b.2.2 b.2.1) :
    c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ c.2.2 a.2.1 = d.2.2 b.2.1 := by
  dsimp only [stepAt] at ha hb
  obtain ⟨⟨w,r,s⟩,he,rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [hf,hq] at he
  rw [he,Option.map_some,Option.some.injEq] at hb
  subst d
  simp [hi]

def Ready (n : ℕ) (M : Machine k) (q : Fin k) (z : (ℤ → Bool) → ℕ → State k) :=
  ∀ f, valid M (z f) (8*n) ∧ z f 0 = (q,0,f) ∧ (z f (8*n)).2 = (0,result n f)

lemma bound (h : Ready n M q z) (f : ℤ → Bool) (a i : ℕ) (hai : a ≤ i) (hi : i ≤ 8*n) :
    (z f i).2.1 - (z f a).2.1 ≤ (i:ℤ)-a ∧
    (z f a).2.1 - (z f i).2.1 ≤ (i:ℤ)-a := by
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ i hai ih =>
    have := speed ((h f).1.1 i hi)
    specialize ih (by omega)
    omega

lemma unread (h : Ready n M q z) (f : ℤ → Bool) (t : ℕ) (ht : t ≤ 8*n) :
    ∀ i : ℤ, (t:ℤ) ≤ i → (z f t).2.2 i = f i := by
  induction t with
  | zero => intro i _; rw [(h f).2.1]
  | succ t ih =>
    intro i hi
    have h0 : (z f 0).2.1 = 0 := by rw [(h f).2.1]
    have hb := bound h f 0 t (by omega) (by omega)
    exact ((speed ((h f).1.1 t ht)).2.2 i (by omega)).trans (ih (by omega) i (by omega))

lemma last (h : Ready n M q z) (hn : 1 ≤ n) (f : ℤ → Bool) :
    (z f (4*n+1)).2.2 (↑(4*n):ℤ) = result n f (↑(4*n):ℤ) := by
  have hf : (z f (8*n)).2.1 = 0 := by rw [(h f).2.2]
  have eq (t : ℕ) (ht : 4*n+1 ≤ t) (ht' : t ≤ 8*n) :
      (z f t).2.2 (↑(4*n):ℤ) = (z f (4*n+1)).2.2 (↑(4*n):ℤ) := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have hb := bound h f t (8*n) (by omega) le_rfl
      exact ((speed ((h f).1.1 t ht')).2.2 _ (by omega)).trans (ih (by omega))
  have he := eq (8*n) (by omega) le_rfl
  rw [(h f).2.2] at he
  exact he.symm

lemma path (h : Ready n M q z) (hn : 1 ≤ n) (f : ℤ → Bool) (hs : same n f = true)
    (t : ℕ) (ht : t ≤ 4*n) : (z f t).2.1 = (t:ℤ) := by
  have he : (z f (4*n)).2.1 = (↑(4*n):ℤ) := by
    by_contra hh
    have e := (speed ((h f).1.1 (4*n) (by omega))).2.2 _ (Ne.symm hh)
    rw [last h hn f,unread h f _ (by omega) _ le_rfl] at e
    simp only [result,ite_eq_left hs] at e
    cases hv : f (↑(4*n):ℤ) <;> simp at e
  have h0 : (z f 0).2.1 = 0 := by rw [(h f).2.1]
  have h1 := bound h f 0 t (by omega) (by omega)
  have h2 := bound h f t (4*n) ht (by omega)
  omega

lemma agree (h : Ready n M q z) (hn : 1 ≤ n) (f g : ℤ → Bool) (hs : same n f = true)
    (a t : ℕ) (ha : a ≤ t) (ht : t ≤ 4*n)
    (hi : (z f a).1 = (z g a).1 ∧ (z f a).2.1 = (z g a).2.1)
    (hc : ∀ i : ℕ, a ≤ i → i < t → f i = g i) :
    (z f t).1 = (z g t).1 ∧ (z f t).2.1 = (z g t).2.1 := by
  induction t, ha using Nat.le_induction with
  | base => exact hi
  | succ t hat ih =>
    obtain ⟨hq,hp⟩ := ih (by omega) (fun i h1 h2 => hc i h1 (by omega))
    have hf := path h hn f hs t (by omega)
    have hr : (z f t).2.2 (z f t).2.1 = (z g t).2.2 (z g t).2.1 := by
      rw [← hp,hf,unread h f t (by omega) _ le_rfl,unread h g t (by omega) _ le_rfl]
      exact hc t hat (by omega)
    have hw := sync ((h f).1.1 t (by omega)) ((h g).1.1 t (by omega)) hq hp hr
    exact ⟨hw.1,hw.2.1⟩

end LB
end ES
end

section
namespace ES
namespace LB
variable {n : ℕ}

def mix (x y : Fin (2*n) → Bool) (j : ℤ) :=
  if h : j.toNat < 2*n then x ⟨j.toNat,h⟩
  else if h : j.toNat-2*n < 2*n then y ⟨j.toNat-2*n,h⟩ else false

lemma fst (x y : Fin (2*n) → Bool) (i : ℕ) (hi : i < 2*n) :
    mix x y i = x ⟨i,hi⟩ := by simp [mix,hi]

lemma snd (x y : Fin (2*n) → Bool) (i : ℕ) (hi : i < 2*n) :
    mix x y (↑(2*n+i):ℤ) = y ⟨i,hi⟩ := by
  simp only [mix,Int.toNat_natCast]
  simp [hi,show ¬ 2*n+i < 2*n by omega]

lemma edge (x y : Fin (2*n) → Bool) : mix x y (↑(4*n):ℤ) = false := by
  simp only [mix,Int.toNat_natCast]
  simp [show ¬ 4*n < 2*n by omega,show ¬ 4*n-2*n < 2*n by omega]

lemma test (x y : Fin (2*n) → Bool) : same n (mix x y) = true ↔ x = y := by
  rw [same,List.all_eq_true]
  simp only [List.mem_range,beq_iff_eq]
  constructor
  · intro h
    funext i
    have he := h i.val i.isLt
    rw [fst x y _ i.isLt,snd x y _ i.isLt] at he
    exact he
  · rintro rfl i hi
    rw [fst x x i hi,snd x x i hi]

end LB

open LB in
theorem lower {n k : ℕ} (hn : 1 ≤ n) (h : fits n k (8*n)) : 2^(2*n) ≤ k := by
  obtain ⟨M,q,hs⟩ := h
  choose z hz using hs
  have h : Ready n M q z := hz
  let c := fun x : Fin (2*n) → Bool => (z (mix x x) (2*n)).1
  have inj : Function.Injective c := by
    intro x y hc
    have hx := (test x x).mpr rfl
    have hy := (test y y).mpr rfl
    have h1 := agree h hn (mix x x) (mix x y) hx 0 (2*n) (by omega) (by omega)
      (by rw [(hz _).2.1,(hz _).2.1]; exact ⟨rfl,rfl⟩)
      (fun i _ hi => by rw [LB.fst _ _ _ hi, LB.fst _ _ _ hi])
    have hq : (z (mix y y) (2*n)).1 = (z (mix x y) (2*n)).1 :=
      hc.symm.trans h1.1
    have hi : (z (mix y y) (2*n)).2.1 = (z (mix x y) (2*n)).2.1 := by
      rw [← h1.2,path h hn _ hy _ (by omega),path h hn _ hx _ (by omega)]
    have h2 := agree h hn (mix y y) (mix x y) hy (2*n) (4*n) (by omega) le_rfl
      ⟨hq,hi⟩ (by
        intro i hl hu
        simp [mix,not_lt.mpr hl])
    have hpos := path h hn _ hy (4*n) le_rfl
    have hpos' := h2.2.symm.trans hpos
    have hw := sync ((hz (mix y y)).1.1 (4*n) (by omega))
      ((hz (mix x y)).1.1 (4*n) (by omega)) h2.1 h2.2 (by
        rw [hpos,hpos',unread h _ _ (by omega) _ le_rfl,
          unread h _ _ (by omega) _ le_rfl,edge,edge])
    have e := hw.2.2
    rw [hpos,hpos',last h hn,last h hn] at e
    by_contra hne
    have hnm : same n (mix x y) ≠ true := fun he => hne ((test x y).mp he)
    simp only [result,ite_eq_left hy,ite_eq_right hnm,edge] at e
    simp at e
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective c inj

end ES
end

section
theorem Conjectures.Goldbach.TmExtraSweepExponentialWidthDrop : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let fits := fun (n k T : ℕ) =>
      ∃ (M : Machine k) (q : Fin k),
        ∀ f : ℤ → Bool,
          let State := Fin k × ℤ × (ℤ → Bool)
          let stepAt := fun c : State =>
            let x := c.2.1
            let f := c.2.2
            let row := M c.1
            ((if f x then row.2 else row.1)).map fun (w, right, q) =>
              (q, x + (if right then (1 : ℤ) else -1),
                fun i : ℤ => if i = x then w else f i)
          let valid := fun (z : ℕ → State) (T : ℕ) =>
            (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
            stepAt (z T) = none
          let g := fun j : ℤ => if j = (↑(4*n) : ℤ) then decide (f j = false) else f j
          ∃ z : ℕ → State, valid z T ∧ z 0 = (q,0,f) ∧
            (z T).2 = (0,if (List.range (2*n)).all (fun i => f (i : ℤ) == f (↑(2*n+i) : ℤ)) then g else f)
    ∀ n : ℕ, 1 ≤ n →
      (∀ k, fits n k (8*n) → 2^(2*n) ≤ k) ∧ fits n (32*n*2^n+2) (16*n)) := by
  dsimp only
  intro n hn
  exact ⟨fun _ h => ES.lower hn h, ES.upper hn⟩
end
