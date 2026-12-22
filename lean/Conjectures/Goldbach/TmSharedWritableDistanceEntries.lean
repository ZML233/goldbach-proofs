import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

namespace Game44
abbrev Config := fun k : ℕ => Fin k × (ℤ → Bool)
abbrev Move := fun k : ℕ => Bool × Bool × Fin k
abbrev Row := fun k : ℕ => Option (Move k) × Option (Move k)
abbrev Machine := fun k : ℕ => Fin k → Row k

abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def stepAt {k : ℕ} (M : Machine k) (c : State k) :=
  let x := c.2.1
  let f := c.2.2
  let row := M c.1
  ((if f x then row.2 else row.1)).map fun (w, right, q) =>
    (q, x + (if right then (1 : ℤ) else -1),fun i : ℤ => if i = x then w else f i)
def valid {k : ℕ} (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
  (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧ stepAt M (z T) = none

def testTape (r : ℕ) (b : Bool) (x : ℤ) := if x = (r : ℤ) then b else false
def trial {k : ℕ} (M : Machine k) (r : ℕ) (q : Fin k) (ans : Bool → Fin k) (ro : Bool)
    (b : Bool) (z : ℕ → State k) :=
  let f := testTape r b
  valid M z (2*r) ∧ z 0 = (q,0,f) ∧ z (2*r) = (ans b,0,f) ∧
    (ro = true → ∀ t, t ≤ 2*r → (z t).2.2 = f)
def probe (r k : ℕ) (ro : Bool) :=
  ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k), Function.Injective ans ∧
    ∀ b : Bool, ∃ z, trial M r q ans ro b z
end Game44

namespace Game44

private def insertBit {k : ℕ} (r : ℕ) (c : State k) : State k :=
  (c.1,c.2.1,fun x => if x = (r : ℤ) then true else c.2.2 x)

private lemma insertStep {k : ℕ} (r : ℕ) (M : Machine k) (c : State k)
    (h : c.2.1 ≠ (r : ℤ)) :
    stepAt M (insertBit r c) = (stepAt M c).map (insertBit r) := by
  rcases c with ⟨q,x,f⟩
  change x ≠ (r : ℤ) at h
  simp only [stepAt,insertBit,ite_eq_right h]
  cases (if f x then (M q).2 else (M q).1) with
  | none => rfl
  | some m =>
    rcases m with ⟨w,d,p⟩
    simp only [Option.map_some,Option.some.injEq,insertBit,Prod.mk.injEq,true_and]
    funext y
    by_cases hy : y = x
    · subst y
      simp [h]
    · simp [hy]

lemma mustHit (k : ℕ) (M : Machine k) (r s : ℕ) (q : Fin k) (T : Bool → ℕ)
    (z : Bool → ℕ → State k) (_hr : 1 ≤ r)
    (hz : ∀ b, z b 0 = (q,0,fun x : ℤ => if x = (r : ℤ) then b else false) ∧
      valid M (z b) (T b) ∧
      (z b (T b)).2 = (0,fun x : ℤ => if x = (r : ℤ) then b else false))
    (hdiff : (z false (T false)).1 ≠ (z true (T true)).1)
    (_ht : T false ≤ 2 * r + 2 * s) :
    ∃ t ≤ T false, (z false t).2.1 = (r : ℤ) := by
  by_contra h
  have eq (t : ℕ) (hlt : t ≤ T false) :
      t ≤ T true ∧ z true t = insertBit r (z false t) := by
    induction t with
    | zero =>
      refine ⟨Nat.zero_le _,?_⟩
      rw [(hz false).1,(hz true).1]
      simp [insertBit]
    | succ t ih =>
      obtain ⟨le,et⟩ := ih (by omega)
      have next : stepAt M (z true t) = some (insertBit r (z false (t+1))) := by
        rw [et,insertStep r M _ (fun e => h ⟨t,by omega,e⟩),(hz false).2.1.1 t hlt]
        rfl
      have lt : t < T true := by
        by_contra hh
        have e : t = T true := by omega
        rw [e,(hz true).2.1.2] at next
        contradiction
      exact ⟨lt,Option.some.inj (((hz true).2.1.1 t lt).symm.trans next)⟩
  obtain ⟨le,et⟩ := eq (T false) le_rfl
  have halt : stepAt M (z true (T false)) = none := by
    rw [et,insertStep r M _ (fun e => h ⟨_,le_rfl,e⟩),(hz false).2.1.2]
    rfl
  have time : T true = T false := by
    by_contra hh
    rw [(hz true).2.1.1 _ (show T false < T true by omega)] at halt
    contradiction
  apply hdiff
  rw [time,et]
  rfl

lemma pos44 (r k : ℕ) (hr : 1 ≤ r) (M : Machine k) (q : Fin k) (ans : Bool → Fin k)
    (ro : Bool) (z : Bool → ℕ → State k) (ha : Function.Injective ans)
    (hz : ∀ b, trial M r q ans ro b (z b)) :
    (∀ b t, t ≤ r → (z b t).2.1 = (t : ℤ) ∧ (z b t).2.2 t = testTape r b t ∧
      (z b t).1 = (z false t).1) ∧
    (∀ b t, r ≤ t → t ≤ 2*r → (z b t).2.1 = 2 * (r : ℤ) - t) := by
  obtain ⟨u,hu,hit⟩ := mustHit k M r 0 q (fun _ => 2*r) z hr
    (fun b => ⟨(hz b).2.1,(hz b).1, congrArg Prod.snd (hz b).2.2.1⟩)
    (by
      rw [(hz false).2.2.1,(hz true).2.2.1]
      exact ha.ne (by decide)) (by omega)
  have speed (b : Bool) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2*r) :
      (z b i).2.1 - (z b j).2.1 ≤ (j:ℤ) - i ∧ (z b j).2.1 - (z b i).2.1 ≤ (j:ℤ) - i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      obtain ⟨⟨w,d,p⟩,_,hm⟩ := Option.map_eq_some_iff.mp ((hz b).1.1 j hj)
      have hpos : (z b (j+1)).2.1 = (z b j).2.1 + (if d then (1:ℤ) else -1) :=
        congrArg (fun a : State k => a.2.1) hm.symm
      obtain ⟨h1,h2⟩ := ih (by omega)
      split at hpos <;> omega
  have start (b : Bool) : (z b 0).2.1 = 0 := by rw [(hz b).2.1]
  have last (b : Bool) : (z b (2*r)).2.1 = 0 := by rw [(hz b).2.2.1]
  have ur : u = r := by
    have l := (speed false 0 u (Nat.zero_le _) hu).2
    have m := (speed false u (2*r) hu le_rfl).1
    rw [start] at l
    rw [last] at m
    omega
  subst u
  have early (t : ℕ) (ht : t ≤ r) : (z false t).2.1 = t := by
    have l := (speed false 0 t (Nat.zero_le _) (by omega)).2
    have m := (speed false t r ht (by omega)).2
    rw [start] at l
    omega
  have same (t : ℕ) (ht : t ≤ r) : z true t = insertBit r (z false t) := by
    induction t with
    | zero =>
      rw [(hz true).2.1,(hz false).2.1]
      simp [insertBit,testTape]
      funext x
      simp [testTape]
    | succ t ih =>
      have h := (hz true).1.1 t (by omega)
      have ne : (z false t).2.1 ≠ (r : ℤ) := by rw [early t (by omega)]; omega
      rw [ih (by omega),insertStep r M _ ne,(hz false).1.1 t (by omega)] at h
      exact Option.some.inj h.symm
  have out (b : Bool) (t : ℕ) (ht : t ≤ r) : (z b t).2.1 = t := by
    cases b
    · exact early t ht
    · rw [same t ht]
      exact early t ht
  have tape (b : Bool) (t : ℕ) (ht : t ≤ r) (j : ℕ) (hj : t ≤ j) :
      (z b t).2.2 j = testTape r b j := by
    induction t with
    | zero => rw [(hz b).2.1]
    | succ t ih =>
      obtain ⟨⟨w,d,p⟩,_,hm⟩ := Option.map_eq_some_iff.mp ((hz b).1.1 t (by omega))
      have ne : (j : ℤ) ≠ (z b t).2.1 := by rw [out b t (by omega)]; omega
      rw [← hm]
      simp only [ite_eq_right ne]
      exact ih (by omega) (by omega)
  constructor
  · intro b t ht
    refine ⟨out b t ht,tape b t ht t le_rfl,?_⟩
    cases b
    · rfl
    · rw [same t ht]; rfl
  · intro b t ht hT
    have l := (speed b r t ht hT).1
    have m := (speed b t (2*r) hT le_rfl).1
    rw [out b r le_rfl] at l
    rw [last] at m
    omega

end Game44

namespace Game44

def shared8 {n : ℕ} (r : Fin n → ℕ) (k : ℕ) :=
  ∃ (M : Machine k) (entry : Fin n → Fin k) (ans : Bool → Fin k),
    Function.Injective ans ∧ ∀ i b, ∃ z, trial M (r i) (entry i) ans false b z

private lemma copy8 {k : ℕ} (M : Machine k) (x y : ℕ → State k) (a b s : ℕ)
    (hx : valid M x a) (hy : valid M y b) (hs : s ≤ a)
    (h0 : (y 0).2.1 = 0) (h1 : (x a).2.1 = 0)
    (h2 : ∀ t, t ≤ b → 0 ≤ (y t).2.1)
    (h3 : ∀ t, t ≤ s → (x t).2.1 = (t:ℤ))
    (hx0 : ∀ i, (x 0).2.2 i = false) (hy0 : ∀ i, (y 0).2.2 i = false)
    (he : (x s).1 = (y 0).1) : s = 0 ∧ a = b := by
  have init (t : ℕ) (ht : t ≤ s) (i : ℤ) (hi : (t:ℤ) ≤ i) : (x t).2.2 i = false := by
    induction t with
    | zero => exact hx0 i
    | succ t ih =>
      obtain ⟨w,_,hw⟩ := Option.map_eq_some_iff.mp (hx.1 t (by omega))
      have hne : i ≠ (x t).2.1 := by rw [h3 _ (by omega)]; omega
      rw [← hw]
      simp only [ite_eq_right hne]
      exact ih (by omega) (by omega)
  let action (c : State k) := if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1
  have sim (t : ℕ) (ht : s+t ≤ a) (ht' : t ≤ b) :
      (x (s+t)).1 = (y t).1 ∧ (x (s+t)).2.1 = (y t).2.1+s ∧
      (∀ i : ℤ, 0 ≤ i → (x (s+t)).2.2 (i+s) = (y t).2.2 i) ∧
      action (x (s+t)) = action (y t) := by
    have hc : (x (s+t)).1 = (y t).1 ∧ (x (s+t)).2.1 = (y t).2.1+s ∧
        ∀ i : ℤ, 0 ≤ i → (x (s+t)).2.2 (i+s) = (y t).2.2 i := by
      induction t with
      | zero =>
        refine ⟨he,by rw [Nat.add_zero,h0,h3 _ le_rfl];omega,?_⟩
        intro i hi
        exact (init s le_rfl (i+s) (by omega)).trans (hy0 i).symm
      | succ t ih =>
        obtain ⟨hq,hp,hf⟩ := ih (by omega) (by omega)
        have read := hf _ (h2 t (by omega))
        obtain ⟨⟨w,d,c⟩,hw,eq⟩ := Option.map_eq_some_iff.mp (hx.1 (s+t) (by omega))
        obtain ⟨⟨v,l,q⟩,hv,eq'⟩ := Option.map_eq_some_iff.mp (hy.1 t ht')
        simp only [hq,hp,read,hv,Option.some.injEq,Prod.mk.injEq] at hw
        obtain ⟨rfl,rfl,rfl⟩ := hw
        rw [← Nat.add_assoc,← eq,← eq']
        simp only [hp,true_and]
        refine ⟨by omega,?_⟩
        intro i hi
        split <;> split <;> first | rfl | exact hf i hi | omega
    obtain ⟨hq,hp,hf⟩ := hc
    refine ⟨hq,hp,hf,?_⟩
    simp only [action,hq,hp,hf _ (h2 t ht')]
  have eq : s+b = a := by
    rcases lt_trichotomy (s+b) a with h|h|h
    · have e := (sim b h.le le_rfl).2.2.2
      have eb : action (y b) = none := Option.map_eq_none_iff.mp hy.2
      obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp (hx.1 _ h)
      change action (x (s+b)) = some v at hv
      rw [eb,hv] at e
      contradiction
    · exact h
    · have e := (sim (a-s) (by omega) (by omega)).2.2.2
      rw [Nat.add_sub_of_le hs] at e
      have ea : action (x a) = none := Option.map_eq_none_iff.mp hx.2
      obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp (hy.1 (a-s) (by omega))
      change action (y (a-s)) = some v at hv
      rw [ea,hv] at e
      contradiction
  have hp := (sim b eq.le le_rfl).2.1
  rw [eq,h1] at hp
  have := h2 b le_rfl
  omega

lemma lower8 {n k R : ℕ} (r : Fin n → ℕ) (hi : Function.Injective r)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ R) (hm : ∃ i, r i = R) (hs : shared8 r k) :
    R+n+2 ≤ k := by
  obtain ⟨M,entry,ans,ha,hz⟩ := hs
  choose z hz using hz
  have shape (i : Fin n) := pos44 (r i) k (hr i).1 M (entry i) ans false (z i) ha (hz i)
  let Q (i : Fin n) (t : ℕ) := (z i false t).1
  have diff (i j : Fin n) (s : ℕ) (hs : s ≤ r i) (he : Q i s = Q j 0) :
      s = 0 ∧ i = j := by
    have hx := hz i false
    have hy := hz j false
    have eq := copy8 M (z i false) (z j false) (2*r i) (2*r j) s hx.1 hy.1
      (by omega) (by rw [hy.2.1]) (by rw [hx.2.2.1])
      (fun t ht => by
        rcases le_total t (r j) with h|h
        · rw [((shape j).1 false t h).1]; omega
        · rw [(shape j).2 false t h ht]; omega)
      (fun t ht => ((shape i).1 false t (by omega)).1)
      (fun a => by rw [hx.2.1];simp [testTape])
      (fun a => by rw [hy.2.1];simp [testTape]) he
    exact ⟨eq.1,hi (by omega)⟩
  have step (i : Fin n) (t : ℕ) (ht : t ≤ r i) :
      ((M (Q i t)).1).map (fun v => v.2) = some (decide (t < r i), Q i (t+1)) := by
    have hp := (hr i).1
    obtain ⟨⟨w,d,p⟩,hv,eq⟩ := Option.map_eq_some_iff.mp ((hz i false).1.1 t (by omega))
    obtain ⟨px,htape,_⟩ := (shape i).1 false t ht
    have hpos : (z i false (t+1)).2.1 = (z i false t).2.1 + (if d then (1:ℤ) else -1) :=
      congrArg (fun a : State k => a.2.1) eq.symm
    have hd : d = decide (t < r i) := by
      by_cases h : t < r i
      · rw [((shape i).1 false _ h).1] at hpos
        cases d <;> simp [h] at hpos ⊢; omega
      · rw [(shape i).2 false _ (by omega) (by omega)] at hpos
        cases d <;> simp [h] at hpos ⊢; omega
    simp only [px,htape,testTape,ite_self,Bool.false_eq_true,ite_false] at hv
    unfold Q
    rw [← eq,hv,hd]
    rfl
  obtain ⟨p,hp⟩ := hm
  have term (b : Bool) : (M (ans b)).1 = none := by
    have he := (hz p b).1.2
    rw [(hz p b).2.2.1] at he
    have hn : (0:ℤ) ≠ (r p:ℤ) := by have := (hr p).1;omega
    simpa [stepAt,testTape,hn] using he
  have sep (i : Fin n) (s : ℕ) (h : s ≤ r i) (b : Bool) : Q i s ≠ ans b := by
    intro e
    have hh := step i s h
    rw [e,term] at hh
    contradiction
  have unique (s t : ℕ) (hs : s ≤ r p) (ht : t ≤ r p) (e : Q p s = Q p t) :
      s = t := by
    induction hs using Nat.decreasingInduction generalizing t with
    | self =>
      have h := step p t ht
      rw [← e,step p _ le_rfl] at h
      simp at h
      omega
    | of_succ s hs ih =>
      have h := step p t ht
      rw [← e,step p _ (by omega)] at h
      simp [hs] at h
      have := ih (t+1) (by omega) h.2
      omega
  let g : Fin R ⊕ Fin n ⊕ Bool → Fin k
    | .inl t => Q p (t.val+1)
    | .inr (.inl i) => Q i 0
    | .inr (.inr b) => ans b
  have inj : Function.Injective g := by
    rintro (s|i|b) (t|j|c) e
    · have := unique (s.val+1) (t.val+1) (by omega) (by omega) e
      rw [show s = t by apply Fin.ext; omega]
    · have := diff p j (s.val+1) (by omega) e
      omega
    · exact (sep p (s.val+1) (by omega) c e).elim
    · have := diff p i (t.val+1) (by omega) e.symm
      omega
    · rw [(diff i j 0 (Nat.zero_le _) e).2]
    · exact (sep i 0 (Nat.zero_le _) c e).elim
    · exact (sep p (t.val+1) (by omega) b e.symm).elim
    · exact (sep j 0 (Nat.zero_le _) b e.symm).elim
    · rw [ha (show ans b = ans c from e)]
  have hc := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool] at hc
  omega

end Game44

namespace Game44
lemma walk8 {r k : ℕ} (hr : 1 ≤ r) (M : Machine k)
    (idx : ℕ → Fin k) (ans : Bool → Fin k)
    (fout : ∀ j, j < r → (M (idx j)).1 = some ((if j = 0 then false else true),true,idx (j+1)))
    (turn : ∀ b : Bool, (if b then (M (idx r)).2 else (M (idx r)).1) =
      some (b,false,ans b))
    (stop : ∀ b, (M (ans b)).1 = none)
    (rev0 : ∀ b, (M (ans b)).2 = some (false,false,ans b))
    (b : Bool) : ∃ z, trial M r (idx 0) ans false b z := by
  let back := fun b (_ : ℕ) => ans b
  let out := fun j : ℕ => (if j = 0 then false else true)
  have rev (b : Bool) (j : ℕ) (_ : 0 < j) (_ : j < r) :
      (M (back b j)).2 =
        some (false,false,back b (j-1)) := rev0 b
  let f := testTape r b
  let tape (t : ℕ) (i : ℤ) := if 0 < i ∧ i < (t : ℤ) then true else f i
  have empty (t : ℕ) (ht : t ≤ 1) : tape t = f := by
    funext i
    simp [tape,show ¬(0 < i ∧ i < (t : ℤ)) by omega]
  let z : ℕ → State k := fun t =>
    if t ≤ r then (idx t,(t : ℤ),tape t)
    else (back b (2*r-t),↑(2*r-t : ℕ),tape (2*r-t+1))
  have zo (t : ℕ) (ht : t ≤ r) : z t = (idx t,(t : ℤ),tape t) := ite_eq_left ht
  have zr (t : ℕ) (ht : r < t) : z t = (back b (2*r-t),↑(2*r-t : ℕ),tape (2*r-t+1)) :=
    ite_eq_right (not_le.mpr ht)
  have zf : z (2*r) = (ans b,0,f) := by
    rw [zr _ (by omega),Nat.sub_self,empty _ (by decide)]
    rfl
  refine ⟨z,⟨?_,?_⟩,?_,zf,?_⟩
  · intro t ht
    by_cases ho : t < r
    · rw [zo _ ho.le,zo _ (by omega)]
      have hx : tape t t = false := by simp [tape,f,testTape,show (t:ℤ) ≠ (r:ℤ) by omega]
      have hup : (fun i : ℤ => if i = t then out t else tape t i) = tape (t+1) := by
        funext i
        simp only [out,tape,f,testTape]
        split_ifs <;> first | rfl | omega
      simp only [stepAt,hx,Bool.false_eq_true,ite_false,fout t ho,Option.map_some]
      unfold out at hup
      rw [hup]
      simp
    by_cases he : t = r
    · subst t
      rw [zo _ le_rfl,zr _ (by omega),show 2*r-(r+1) = r-1 by omega,Nat.sub_add_cancel hr]
      have hx : tape r r = b := by simp [tape,f,testTape]
      have hup : (fun i : ℤ => if i = r then b else tape r i) = tape r := by
        funext i
        split
        · subst i; exact hx.symm
        · rfl
      simp only [stepAt,hx,turn b,Option.map_some]
      simp [hup,back]
      omega
    · rw [zr _ (by omega),zr _ (by omega),show 2*r-(t+1) = (2*r-t)-1 by omega]
      let j := 2*r-t
      have hj : 0 < j := by unfold j; omega
      have hl : j < r := by unfold j; omega
      have hx : tape (j+1) j = true := by simp [tape,hj]; omega
      have hup : (fun i : ℤ => if i = j then false else tape (j+1) i) = tape j := by
        funext i
        simp only [tape,f,testTape]
        split_ifs <;> first | rfl | omega
      rw [Nat.sub_add_cancel hj]
      change stepAt M (back b j,(j : ℤ),tape (j+1)) = some (back b (j-1),↑(j-1 : ℕ),tape j)
      simp only [stepAt,hx,ite_true,rev b j hj hl,Option.map_some]
      rw [hup]
      simp
      omega
  · rw [zf]
    have hx : f 0 = false := by simp [f,testTape,show (0:ℤ) ≠ ↑r by omega]
    simp [stepAt,hx,stop]
  · rw [zo _ (by omega),empty _ (by decide)]
    rfl
  · intro h; contradiction
end Game44

namespace Game44

lemma upper8 {n k R : ℕ} (r : Fin n → ℕ) (_hi : Function.Injective r)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ R) (hm : ∃ i, r i = R) (hk : R+n+2 ≤ k) :
    shared8 r k := by
  classical
  have hp : 0 < R := by
    obtain ⟨i,rfl⟩ := hm
    exact (hr i).1
  let X := Fin n ⊕ Fin R ⊕ Bool
  have hs : Fintype.card X ≤ Fintype.card (Fin k) := by
    simp only [X,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let entry (i : Fin n) := e (.inl i)
  let mid (j : ℕ) := e (.inr (.inl ⟨j % R,Nat.mod_lt _ hp⟩))
  let ans (b : Bool) := e (.inr (.inr b))
  let row : X → Row k
    | .inl i => (some (false,true,mid (r i-1)),none)
    | .inr (.inl j) => if j.val = 0 then
        (some (false,false,ans false),some (true,false,ans true))
      else (some (true,true,mid (j.val-1)),none)
    | .inr (.inr b) => (none,some (false,false,ans b))
  let M : Machine k := Function.extend e row (fun _ => (none,none))
  have rd (x : X) : M (e x) = row x := e.injective.extend_apply row _ x
  have rv (b : Bool) : M (ans b) = (none,some (false,false,ans b)) :=
    rd (.inr (.inr b))
  refine ⟨M,entry,ans,?_,?_⟩
  · intro b c h
    exact Sum.inr.inj (Sum.inr.inj (e.injective h))
  intro i b
  let idx (t : ℕ) := if t = 0 then entry i else mid (r i - t)
  have he : idx 0 = entry i := by simp [idx]
  rw [← he]
  apply walk8 (hr i).1 M idx ans _ _ _ _ b
  · intro j hj
    by_cases hz : j = 0
    · subst j
      simp [idx,entry,rd,row]
    · have hl : r i - j < R := by have := (hr i).2; omega
      have me : M (mid (r i-j)) = (some (true,true,mid (r i-j-1)),none) := by
        unfold mid
        rw [rd]
        simp [row,mid,Nat.mod_eq_of_lt hl,show r i-j ≠ 0 by omega]
      simp [idx,hz,me,Nat.sub_sub]
  · intro c
    have h : r i ≠ 0 := by have := (hr i).1;omega
    cases c <;> simp [idx,h,mid,rd,row]
  · intro c;rw [rv]
  · intro c;rw [rv]
end Game44



theorem Conjectures.Goldbach.TmSharedWritableDistanceEntries : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (n k R : ℕ) (r : Fin n → ℕ), Function.Injective r →
      (∀ i, 1 ≤ r i ∧ r i ≤ R) → (∃ i, r i = R) →
      let shared :=
        ∃ (M : Machine k) (entry : Fin n → Fin k) (ans : Bool → Fin k),
          Function.Injective ans ∧ ∀ (i : Fin n) (b : Bool),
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
          let f := fun x : ℤ => if x = (r i : ℤ) then b else false
          ∃ z : ℕ → State, valid z (2*r i) ∧ z 0 = (entry i,0,f) ∧
            z (2*r i) = (ans b,0,f)
      (shared ↔ R + n + 2 ≤ k)) := by
  intro _Config Move Row Machine n k R r hi hr hm shared
  constructor
  · rintro ⟨M,entry,ans,ha,hz⟩
    apply Game44.lower8 r hi hr hm
    refine ⟨M,entry,ans,ha,?_⟩
    intro i b
    obtain ⟨z,hv,h0,h1⟩ := hz i b
    exact ⟨z,hv,h0,h1,fun e => by contradiction⟩
  · intro hk
    obtain ⟨M,entry,ans,ha,hz⟩ := Game44.upper8 r hi hr hm hk
    refine ⟨M,entry,ans,ha,?_⟩
    intro i b
    obtain ⟨z,hv,h0,h1,_⟩ := hz i b
    exact ⟨z,hv,h0,h1⟩
