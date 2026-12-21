import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen

section

namespace HamSix

def UnitGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A),
    Odd (Fintype.card A) →
    AddSubgroup.zmultiples a = ⊤ →
    AddSubgroup.zmultiples b = AddSubgroup.zmultiples c →
    AddSubgroup.zmultiples b ≠ ⊤ → b ≠ c → b ≠ -c → b ≠ 0 →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

end HamSix

namespace HamSix

def FiveGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A),
    Odd (Fintype.card A) →
    AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b = ⊤ →
    AddSubgroup.zmultiples a ⊓ AddSubgroup.zmultiples b = ⊥ →
    addOrderOf b = 5 →
    AddSubgroup.zmultiples b = AddSubgroup.zmultiples c →
    AddSubgroup.zmultiples b ≠ ⊤ → b ≠ c → b ≠ -c → b ≠ 0 →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

end HamSix

namespace HamSix

def ThreeGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A),
    Odd (Fintype.card A) →
    AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b = ⊤ →
    (AddSubgroup.zmultiples a).index = 3 →
    AddSubgroup.zmultiples b = AddSubgroup.zmultiples c →
    AddSubgroup.zmultiples b ≠ ⊤ → b ≠ c → b ≠ -c → b ≠ 0 →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

end HamSix

end

section

namespace HamSix.Grid
open Equiv HamOdd
open scoped Fin.CommRing
variable {H : Type} [AddCommGroup H] {ℓ : ℕ} [NeZero ℓ]

def Pairing (τ : H) (X : Fin 5 → H) : Prop :=
  ∀ f g : H → ℤ, (∀ x, g x = f (x + τ)) →
    (∀ x, (∀ i, x ≠ X i) → f x = g x) →
    f (X 0) = f (X 1) → f (X 2) = f (X 3) →
    g (X 1) = g (X 2) → g (X 3) = g (X 4) → f (X 4) = g (X 0) →
    ∀ x, f x = f (X 4)

structure Path (p : Fin 2 → Perm H) (X : Fin 5 → H) : Prop where
  inj : Function.Injective X
  a : p 0 (X 0) = X 1
  b : p 0 (X 3) = X 4
  c : p 1 (X 1) = X 2
  d : p 1 (X 2) = X 3

def col (i : Fin 2) (t : ℕ) : Fin 5 :=
  if i = 0 then (if t % 2 = 0 then 0 else 3)
  else (if t % 2 = 0 then 2 else 1)

def mark (X : Fin 5 → H) (i : Fin 2) (x : Fin ℓ × H) : Prop :=
  x.1.val + 1 < ℓ ∧ x.2 = X (col i x.1.val)

variable {X : Fin 5 → H} {p : Fin 2 → Perm H} (τ : H)

lemma jump (j : Fin ℓ) (h : j.val + 1 < ℓ) (x : H) :
    nextH τ (j,x) = (⟨j.val+1,h⟩,x) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [nextH,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega),
      Nat.mod_eq_of_lt h]
  · exact ite_eq_right h.ne

lemma col_next (i : Fin 2) (t : ℕ) : col i t ≠ col i (t+1) := by
  by_cases e : t % 2 = 0
  · have h : (t+1) % 2 ≠ 0 := by omega
    fin_cases i <;> simp [col,e,h]
  · have h : (t+1) % 2 = 0 := by omega
    fin_cases i <;> simp [col,e,h]

lemma legal (hp : Path p X) : Legal τ p (mark X (ℓ:=ℓ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨j,x⟩ ⟨h,-⟩
    change j.val + 1 < ℓ at h
    simp only [horH,jump τ j h]
  · rintro i ⟨j,x⟩ ⟨h,-⟩
    rw [jump τ j h]
  · rintro i ⟨j,x⟩ ⟨h,e⟩ m
    rw [jump τ j h] at m
    exact col_next i j.val (hp.inj (e.symm.trans m.2))
  · rintro i r ⟨j,x⟩ ⟨k,y⟩ z ⟨_,hx⟩ ⟨_,hy⟩ a b
    change x = X (col i j.val) at hx
    change y = X (col r k.val) at hy
    have hj : j = z.1 := a.elim (congrArg Prod.fst) (congrArg Prod.fst)
    have hk : k = z.1 := b.elim (congrArg Prod.fst) (congrArg Prod.fst)
    obtain rfl := hk.trans hj.symm
    subst x y
    by_cases d : i = r
    · subst r
      exact ⟨rfl,rfl⟩
    exfalso
    rcases a with a | a <;> rcases b with b | b <;>
      have e := congrArg Prod.snd (a.trans b.symm) <;>
      fin_cases i <;> fin_cases r <;> try contradiction
    all_goals
      by_cases ev : k.val % 2 = 0 <;> simp [horH,col,ev,hp.a,hp.b,hp.c,hp.d,hp.inj.eq_iff] at e
end HamSix.Grid

end

section

namespace HamSix.Grid
open Equiv HamOdd
open scoped Fin.CommRing
variable {H : Type} [AddCommGroup H] {ℓ : ℕ} [NeZero ℓ]

def links (t : ℕ) (u : Fin 5 → ℤ) : Prop :=
  if t % 2 = 0 then u 0 = u 1 ∧ u 2 = u 3 else u 1 = u 2 ∧ u 3 = u 4

def exposed (t : ℕ) : Fin 5 := if t % 2 = 0 then 4 else 0

lemma flat (t : ℕ) (u : Fin 5 → ℤ) (ha : links t u) (hb : links (t+1) u)
    (i j : Fin 5) : u i = u j := by
  have step (k : ℕ) (hk : k+1 < 5) : u ⟨k,by omega⟩ = u ⟨k+1,hk⟩ := by
    have lt : k < 4 := by omega
    by_cases e : t % 2=0
    · have ne : (t+1) % 2≠0 := by omega
      simp only [links,ite_eq_left e,ite_eq_right ne] at ha hb
      interval_cases k
      · exact ha.1
      · exact hb.1
      · exact ha.2
      · exact hb.2
    · have ne : (t+1) % 2=0 := by omega
      simp only [links,ite_eq_right e,ite_eq_left ne] at ha hb
      interval_cases k
      · exact hb.1
      · exact ha.1
      · exact hb.2
      · exact ha.2
  have const (k : ℕ) (hk : k<5) : u ⟨k,hk⟩ = u 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (step k hk).symm.trans (ih (by omega))
  exact (const i i.isLt).trans (const j j.isLt).symm

lemma band (f : Fin ℓ → Fin 5 → ℤ) (h : 3 ≤ ℓ) (ho : Odd ℓ)
    (steps : ∀ t : ℕ, ∀ c : t+1 < ℓ,
      links t (f ⟨t, by omega⟩) ∧ links t (f ⟨t+1,c⟩) ∧
      f ⟨t,by omega⟩ (exposed t) = f ⟨t+1,c⟩ (exposed t)) :
    let e : Fin ℓ := ⟨ℓ-1,by omega⟩
    (f 0 0 = f 0 1 ∧ f 0 2 = f 0 3) ∧ (f e 1 = f e 2 ∧ f e 3 = f e 4) ∧
    f 0 4 = f e 0 ∧
    (∀ j : Fin ℓ, 0 < j.val → j.val+1 < ℓ → ∀ i, f j i = f 0 4) := by
  obtain ⟨n, hn⟩ := ho
  have grow (t : ℕ) (c : t+1 < ℓ) : f ⟨t+1,c⟩ (exposed t) = f 0 4 := by
    induction t with
    | zero => exact (steps 0 c).2.2.symm
    | succ t ih =>
      have a := steps t (by omega)
      have b := steps (t+1) c
      exact b.2.2.symm.trans ((flat t _ a.2.1 b.1 _ _).trans (ih (by omega)))
  let e : Fin ℓ := ⟨ℓ-1,by omega⟩
  have te : (⟨ℓ-2+1,by omega⟩ : Fin ℓ) = e := Fin.ext (by simp [e]; omega)
  have eo : (ℓ-2) % 2 ≠ 0 := by omega
  have z := (steps (ℓ-2) (by omega)).2.1
  have t := grow (ℓ-2) (by omega)
  rw [te] at z t
  simp only [links,exposed,ite_eq_right eo] at z t
  refine ⟨(steps 0 (by omega)).1,z,t.symm,?_⟩
  rintro ⟨j,hj⟩ hj' hj'' i
  cases j with
  | zero => exact False.elim (lt_irrefl _ hj')
  | succ j =>
    have a := steps j hj
    have b := steps (j+1) hj''
    exact (flat j _ a.2.1 b.1 i _).trans (grow j hj)

end HamSix.Grid

end

section

namespace HamSix.Grid
open Equiv HamOdd
open scoped Fin.CommRing
variable {H : Type} [AddCommGroup H] [Fintype H] {ℓ : ℕ} [NeZero ℓ]

lemma horizontal {p : Fin 2 → Perm H} (τ : H) (X : Fin 5 → H)
    (i : Fin 2) (hc : (p i).IsCycleOn Set.univ) :
    HorizConn τ p (mark X (ℓ:=ℓ)) i := by
  intro f keep low high
  let v (j : ℕ) := X (col i j)
  let c := f (0,v 0)
  have aux (j : ℕ) (hj : j < ℓ) :
      ∀ x, f (⟨j,hj⟩,x) = c := by
    induction j with
    | zero =>
      exact all_of_gaps (L:=[v 0]) hc (fun x => f (⟨0,hj⟩,x)) (by
        intro x hx
        apply keep
        · exact fun m => hx (List.mem_singleton.mpr m.2)
        · rintro ⟨l,y⟩ e m
          rw [jump τ l m.1] at e
          exact Nat.succ_ne_zero _ (congrArg (fun z => z.1.val) e)
        ) (v 0) c rfl (fun x hx => by rw [List.mem_singleton.mp hx]; rfl)
    | succ j ih =>
      let l : Fin ℓ := ⟨j,by omega⟩
      let a : Fin ℓ := ⟨j+1,hj⟩
      have m : mark X i (l,v j) := ⟨hj,rfl⟩
      have lo : f (a,v j) = c := by
        have h := low _ m
        rw [jump τ l hj] at h
        exact h.symm.trans (ih l.isLt _)
      have hi : f (a,p i (v j)) = c := by
        have h := high _ m
        simp only [horH,jump τ l hj] at h
        exact h.symm.trans (ih l.isLt _)
      have flat (x : H) (hx : x ∉ [v (j+1)]) : f (a,x) = f (a,p i x) := by
        by_cases eq : x = v j
        · rw [eq]; exact lo.trans hi.symm
        apply keep
        · exact fun h => hx (List.mem_singleton.mpr h.2)
        · rintro ⟨r,y⟩ e mm
          rw [jump τ r mm.1] at e
          have hr := Nat.succ.inj (show r.val+1 = j+1 from congrArg (fun z => z.1.val) e)
          have hy : y = x := congrArg Prod.snd e
          apply eq
          rw [← hy,← hr]
          exact mm.2
      have q := all_of_gaps (L:=[v (j+1)]) hc (fun x => f (a,x)) flat
        (v (j+1)) (f (a,v (j+1))) rfl (fun x hx => by rw [List.mem_singleton.mp hx])
      intro x
      exact (q x).trans ((q (v j)).symm.trans lo)
  rintro ⟨j,x⟩ ⟨k,y⟩
  exact (aux j.val j.isLt x).trans (aux k.val k.isLt y).symm

end HamSix.Grid

end

section

namespace HamSix.Grid
open Equiv HamOdd
open scoped Fin.CommRing
variable {H : Type} [AddCommGroup H] {ℓ : ℕ} [NeZero ℓ]
  {p : Fin 2 → Perm H} {X : Fin 5 → H} {τ : H}

omit [AddCommGroup H] in
lemma toLinks (hp : Path p X) (t : ℕ) (f : H → ℤ)
    (h : ∀ i, f (X (col i t)) = f (p i (X (col i t)))) : links t (f ∘ X) := by
  have a := h 0
  have b := h 1
  by_cases e : t % 2=0
  · simp [col,e,hp.a,hp.d] at a b
    simp [links,e,a,b]
  · simp [col,e,hp.b,hp.c] at a b
    simp [links,e,b,a]

omit [AddCommGroup H] in
lemma away (hp : Path p X) (t : ℕ) (i : Fin 2) :
    X (col i t) ≠ X (exposed t) ∧ p i (X (col i t)) ≠ X (exposed t) := by
  fin_cases i <;> by_cases e : t % 2=0 <;>
    simp [col,e,exposed,hp.a,hp.b,hp.c,hp.d,hp.inj.eq_iff]

lemma vertical (h : 3 ≤ ℓ) (ho : Odd ℓ) (hp : Path p X) (pair : Pairing τ X) :
    VertConn τ p (mark X (ℓ:=ℓ)) := by
  intro f keep low high
  let top : Fin ℓ := ⟨ℓ-1,by omega⟩
  have edge (j : Fin ℓ) (x : H) (safe : j.val+1 < ℓ → ∀ i,
      X (col i j.val) ≠ x ∧ p i (X (col i j.val)) ≠ x) :
      f (j,x) = f (nextH τ (j,x)) := by
    apply keep
    rintro i ⟨k,y⟩ ⟨m,w⟩
    change k.val+1<ℓ at m
    change y = X (col i k.val) at w
    by_cases e : k = j
    · subst k y
      simpa [horH] using safe m i
    · simp [horH,e]
  have seam (x : H) : f (top,x) = f (0,x+τ) := by
    rw [edge top x (by simp [top]; omega)]
    have te : top.val+1 = ℓ := by simp [top]; omega
    have z : top + 1 = (0 : Fin ℓ) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega),
        te,Nat.mod_self,Fin.val_zero]
    simp [nextH,te,z]
  have outside (x : H) (hx : ∀ i, x ≠ X i) (j : ℕ) (hj : j<ℓ) :
      f (0,x) = f (⟨j,hj⟩,x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let r : Fin ℓ := ⟨j,by omega⟩
      have a := edge r x (by
        intro _ i
        refine ⟨(hx _).symm,?_⟩
        fin_cases i <;> by_cases e : r.val % 2=0 <;>
          simp [col,e,hp.a,hp.b,hp.c,hp.d,Ne.symm (hx 1),Ne.symm (hx 2),
            Ne.symm (hx 3),Ne.symm (hx 4)])
      rw [jump τ r hj] at a
      exact (ih r.isLt).trans a
  have m := band (fun j i => f (j,X i)) h ho (by
    intro t c
    let j : Fin ℓ := ⟨t, by omega⟩
    have mm (i : Fin 2) : mark X i (j,X (col i t)) := ⟨c,rfl⟩
    refine ⟨toLinks hp t (fun x => f (j,x)) (fun i => low i _ (mm i)),
      toLinks hp t (fun x => f (⟨t+1,c⟩,x)) ?_,?_⟩
    · intro i
      have a := high i _ (mm i)
      rw [jump τ j c] at a
      exact a
    · have a := edge j (X (exposed t)) (fun _ i => away hp t i)
      rw [jump τ j c] at a
      exact a)
  have bot := pair (fun x => f (0,x)) (fun x => f (top,x)) seam
    (fun x hx => outside x hx top.val top.isLt) m.1.1 m.1.2 m.2.1.1 m.2.1.2 m.2.2.1
  have all (v : Fin ℓ × H) : f v = f (0,X 4) := by
    obtain ⟨j,x⟩ := v
    by_cases e : j = 0
    · subst j
      exact bot x
    by_cases d : j = top
    · subst j
      exact (seam x).trans (bot _)
    by_cases o : ∀ i, x ≠ X i
    · exact (outside x o j.val j.isLt).symm.trans (bot _)
    push Not at o
    obtain ⟨i,rfl⟩ := o
    have jp : j.val ≠ 0 := fun q => e (Fin.ext q)
    have jt : j.val ≠ ℓ-1 := fun q => d (Fin.ext q)
    exact m.2.2.2 j (by omega) (by omega) i
  exact fun x y => (all x).trans (all y).symm

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup
variable {H : Type} [AddCommGroup H] {τ : H} {X : Fin 5 → H}

lemma bounded [Finite H] {x : H} (hx : x ∈ zmultiples τ) :
    ∃ t : ℕ, t < addOrderOf τ ∧ x = t • τ := by
  classical
  let _ := Fintype.ofFinite (zmultiples τ)
  let f : Fin (addOrderOf τ) → zmultiples τ :=
    fun i => ⟨i.val • τ,nsmul_mem (mem_zmultiples _) _⟩
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j e => Fin.ext ((nsmul_eq_nsmul_iff_modEq.mp
      (show i.val • τ = j.val • τ from congrArg Subtype.val e)).eq_of_lt_of_lt
        i.isLt j.isLt),?_⟩
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_zmultiples]
  obtain ⟨i,hi⟩ := bij.surjective ⟨x,hx⟩
  exact ⟨i,i.isLt,congrArg Subtype.val hi.symm⟩

lemma travel (f g : H → ℤ) (seam : ∀ x, g x = f (x + τ))
    (free : ∀ x, (∀ i, x ≠ X i) → f x = g x) (y : H) {u v : ℕ} (h : u < v)
    (none : ∀ t, u < t → t < v → ∀ i, y + t • τ ≠ X i) :
    g (y+u • τ) = f (y+v • τ) := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [succ_nsmul,← add_assoc,← seam]
    rcases (show u ≤ v by omega).eq_or_lt with rfl|hv
    · rfl
    exact (ih hv (fun t a b => none t a (by omega))).trans (free _ (none v hv (by omega)))

lemma travelZero (f g : H → ℤ) (seam : ∀ x, g x = f (x + τ))
    (free : ∀ x, (∀ i, x ≠ X i) → f x = g x) {u v : ℕ} (h : u < v)
    (none : ∀ t, u < t → t < v → ∀ i, t • τ ≠ X i) :
    g (u • τ) = f (v • τ) := by
  simpa using travel f g seam free 0 h (by simpa using none)

lemma pairOf [Finite H] (f g : H → ℤ) (seam : ∀ x, g x = f (x + τ))
    (free : ∀ x, (∀ i, x ≠ X i) → f x = g x)
    (cover : ∀ x, ∃ i, x - X i ∈ zmultiples τ)
    (full : ∀ i, f (X i) = f (X 4) ∧ g (X i) = f (X 4)) :
    ∀ x, f x = f (X 4) := by
  have edge (x : H) : f (x+τ) = f x := by
    rw [← seam]
    by_cases b : ∃ i, x = X i
    · obtain ⟨i,rfl⟩ := b
      exact (full i).2.trans (full i).1.symm
    · exact (free x (not_exists.mp b)).symm
  intro x
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨n,hlt,hn⟩ := bounded hi
  rw [sub_eq_iff_eq_add'.mp hn]
  clear hn hlt
  induction n with
  | zero => simpa using (full i).1
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,edge]
    exact ih

lemma singleCover (h : zmultiples τ = ⊤) (x : H) : ∃ i, x - X i ∈ zmultiples τ :=
  ⟨0,by rw [h]; trivial⟩

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup
variable {H : Type} [AddCommGroup H] {τ b c : H}

def cols (b c : H) : Fin 5 → H :=
  ![0, b, b-c, b-c-c, b-c-c+b]

def Plan (τ b c : H) : Prop :=
  Function.Injective (cols b c) ∧ Pairing τ (cols b c)

lemma unitPair [Finite H] {X : Fin 5 → H} {n : ℕ}
    (hfull : zmultiples τ = ⊤) (hn : n = addOrderOf τ)
    (a : Fin 5 → ℕ)
    (ha : a 0 = 0) (hab : a 0 < a 1) (hbd : a 1 < a 3)
    (hde : a 3 < a 4) (hec : a 4 < a 2) (hcn : a 2 < n)
    (hx : ∀ i, X i = a i • τ) :
    Function.Injective X ∧ Pairing τ X := by
  have lt (i : Fin 5) : a i < addOrderOf τ := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by fin_cases i <;> decide)
      with rfl|rfl|rfl|rfl|rfl <;> omega
  have inj : Function.Injective a := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; omega)
  refine ⟨?_,?_⟩
  · intro i j e
    rw [hx,hx] at e
    exact inj ((nsmul_eq_nsmul_iff_modEq.mp e).eq_of_lt_of_lt (lt _) (lt _))
  intro f g seam free f01 f23 g12 g34 f4g0
  have gap (i j : Fin 5) (h : a i < a j)
      (skip : ∀ k, a i < a k → a k < a j → False) : g (X i) = f (X j) := by
    rw [hx,hx]
    apply travelZero f g seam free h
    intro t ti tj k e
    rw [hx] at e
    obtain rfl := (nsmul_eq_nsmul_iff_modEq.mp e).eq_of_lt_of_lt (tj.trans (lt j)) (lt k)
    exact skip k ti tj
  have adj (k : Fin 5) : a k = a 0 ∨ a k = a 1 ∨ a k = a 2 ∨ a k = a 3 ∨ a k = a 4 := by
    fin_cases k <;> simp
  have h01 := gap 0 1 hab (by intro k; have := adj k; omega)
  have h13 := gap 1 3 hbd (by intro k; have := adj k; omega)
  have h34 := gap 3 4 hde (by intro k; have := adj k; omega)
  have h42 := gap 4 2 hec (by intro k; have := adj k; omega)
  have h20 : g (X 2) = f (X 0) := by
    have e : X 0 = n • τ := by rw [hx,ha,zero_smul,hn,addOrderOf_nsmul_eq_zero]
    rw [e,hx]
    apply travelZero f g seam free hcn
    intro t ti tj k w
    rw [hx] at w
    have q := (nsmul_eq_nsmul_iff_modEq.mp w).eq_of_lt_of_lt (by omega) (lt k)
    have := adj k
    omega
  apply pairOf f g seam free (singleCover hfull)
  intro i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl <;> grind only

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup
variable {H : Type} [AddCommGroup H] {τ b c x y : H}

def Signed (x b : H) := x = b ∨ x = -b

def Fits (b c x y : H) := (Signed x b ∧ Signed y c) ∨ (Signed x c ∧ Signed y b)

def Choice (τ b c : H) := ∃ x y, Fits b c x y ∧ Plan τ x y

lemma Signed.spans (s : Signed x b) (h : zmultiples b = ⊤) : zmultiples x = ⊤ := by
  rcases s with rfl|rfl
  · exact h
  rw [zmultiples_neg,h]

lemma Signed.diff (s : Signed x b) (t : Signed y c) (h : b ≠ c) (u : b ≠ -c) :
    x ≠ y ∧ x ≠ -y := by
  rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> simp [h,u,neg_eq_iff_eq_neg]

lemma half [Finite H] (h : x ∈ zmultiples τ) (odd : Odd (addOrderOf τ)) (ne : x ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ 2*i < addOrderOf τ ∧ Signed (i • τ) x := by
  obtain ⟨t,ht,rfl⟩ := bounded h
  obtain ⟨k,ek⟩ := odd
  have pos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ne)
  by_cases e : 2*t < addOrderOf τ
  · exact ⟨t,pos,e,.inl rfl⟩
  refine ⟨addOrderOf τ-t,by omega,by omega,.inr ?_⟩
  rw [sub_nsmul _ ht.le,addOrderOf_nsmul_eq_zero,zero_add]

lemma spaced [Finite H] (h : zmultiples τ = ⊤) {u v : ℕ}
    (hu : 0 < u) (huv : u < v) (hv : 2*v < addOrderOf τ) :
    Plan τ (u • τ) (v • τ) := by
  let n := addOrderOf τ
  have q : 2*v < n := hv
  let a : Fin 5 → ℕ := ![0,u,n+u-v,n+u-2*v,n+2*u-2*v]
  apply unitPair h (n:=n) rfl a
  · rfl
  · exact hu
  · change u < n+u-2*v; omega
  · change n+u-2*v < n+2*u-2*v; omega
  · change n+2*u-2*v < n+u-v; omega
  · change n+u-v < n; omega
  intro i
  have e : n • τ = 0 := addOrderOf_nsmul_eq_zero _
  fin_cases i
  · exact (zero_smul ℕ τ).symm
  · rfl
  · change u • τ - v • τ = (n+u-v) • τ
    rw [sub_nsmul _ (by omega),add_smul,e]
    abel
  · change u • τ - v • τ - v • τ = (n+u-2*v) • τ
    rw [sub_nsmul _ (by omega),add_smul,e,mul_smul,two_smul]
    abel
  · change u • τ - v • τ - v • τ + u • τ = (n+2*u-2*v) • τ
    rw [sub_nsmul _ (by omega),add_smul,e,mul_smul,mul_smul,two_smul,two_smul]
    abel

lemma singleChoice [Finite H] (odd : Odd (addOrderOf τ))
    (h : zmultiples τ = ⊤) (hb : b ≠ 0) (hc : c ≠ 0) (d : b ≠ c) (e : b ≠ -c) :
    Choice τ b c := by
  obtain ⟨i,ip,ih,si⟩ := half (by rw [h]; trivial) odd hb
  obtain ⟨j,jp,jh,sj⟩ := half (by rw [h]; trivial) odd hc
  rcases lt_trichotomy i j with a|a|a
  · exact ⟨_,_,.inl ⟨si,sj⟩,spaced h ip a jh⟩
  · exact False.elim ((si.diff sj d e).1 (by rw [a]))
  · exact ⟨_,_,.inr ⟨sj,si⟩,spaced h jp a ih⟩

lemma fiveChoice [Fintype H] (n : Fintype.card H = 5)
    (h : zmultiples b = ⊤) (hb : b ≠ 0) (hc : c ≠ 0) (d : b ≠ c) (e : b ≠ -c) :
    Choice 0 b c := by
  have od : Odd (addOrderOf b) := by
    rw [addOrderOf_eq_card_of_zmultiples_eq_top h,Nat.card_eq_fintype_card,n]
    exact ⟨2,rfl⟩
  obtain ⟨x,y,m,j,_⟩ := singleChoice od h hb hc d e
  have bij : Function.Bijective (cols x y) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨j,by rw [Fintype.card_fin,n]⟩
  refine ⟨x,y,m,j,?_⟩
  intro f g seam _ f01 f23 g12 g34 _ a
  have same : g = f := funext fun z => by simpa using seam z
  subst g
  obtain ⟨i,rfl⟩ := bij.surjective a
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl <;> grind only

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup
variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q] [Finite H]
  {τ : H} {X : Fin 5 → H}

lemma units (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

lemma threePair (π : H →+ Q) (hk : π.ker = zmultiples τ)
    (h1 : π (X 1) ≠ 0) (h3 : π (X 3) ≠ 0) (h13 : π (X 1) ≠ π (X 3))
    (cover : ∀ z, z = 0 ∨ z = π (X 1) ∨ z = π (X 3))
    {t : ℕ} (hp : 0 < t) (ht : 2*t < addOrderOf τ)
    (e0 : X 0 = 0) (e2 : X 2 = t • τ) (e4 : X 4 = (2*t) • τ) :
    Function.Injective X ∧ Pairing τ X := by
  have zt : π τ = 0 := AddMonoidHom.mem_ker.mp (hk.symm ▸ mem_zmultiples _)
  have z0 : π (X 0) = 0 := by rw [e0,map_zero]
  have z2 : π (X 2) = 0 := by rw [e2,map_nsmul,zt,smul_zero]
  have z4 : π (X 4) = 0 := by rw [e4,map_nsmul,zt,smul_zero]
  have s1 (i) (e : π (X 1) = π (X i)) : i = 1 := by
    rcases units i with rfl|rfl|rfl|rfl|rfl <;> grind only
  have s3 (i) (e : π (X 3) = π (X i)) : i = 3 := by
    rcases units i with rfl|rfl|rfl|rfl|rfl <;> grind only
  have uniq (u : ℕ) (hu : u < addOrderOf τ) (i : Fin 5) (e : u • τ = X i) :
      (i = 0 ∧ u = 0) ∨ (i = 2 ∧ u = t) ∨ (i = 4 ∧ u = 2*t) := by
    have q : π (X i) = 0 := by rw [←e,map_nsmul,zt,smul_zero]
    rcases units i with rfl|rfl|rfl|rfl|rfl
    · left
      rw [e0] at e
      exact ⟨rfl,by_contra fun ne => nsmul_ne_zero_of_lt_addOrderOf ne hu e⟩
    · exact False.elim (h1 q)
    · rw [e2] at e
      exact .inr (.inl ⟨rfl,(nsmul_eq_nsmul_iff_modEq.mp e).eq_of_lt_of_lt hu (by omega)⟩)
    · exact False.elim (h3 q)
    · rw [e4] at e
      exact .inr (.inr ⟨rfl,(nsmul_eq_nsmul_iff_modEq.mp e).eq_of_lt_of_lt hu ht⟩)
  refine ⟨?_,?_⟩
  · intro i j e
    rcases units i with rfl|rfl|rfl|rfl|rfl
    · have := uniq 0 (by omega) j (by rw [← e,e0,zero_smul])
      omega
    · exact (s1 j (congrArg π e)).symm
    · have := uniq t (by omega) j (e2.symm.trans e)
      omega
    · exact (s3 j (congrArg π e)).symm
    · have := uniq _ ht j (e4.symm.trans e)
      omega
  intro f g seam free f01 f23 g12 g34 f4g0
  have alone (i : Fin 5) (hi : ∀ j, π (X i) = π (X j) → j = i) :
      g (X i) = f (X i) := by
    have a := travel f g seam free (X i) (u:=0) (v:=addOrderOf τ)
      (addOrderOf_pos _) (by
        intro r r0 hr j e
        have q := congrArg π e
        rw [map_add,map_nsmul,zt,smul_zero,add_zero] at q
        obtain rfl := hi j q
        exact nsmul_ne_zero_of_lt_addOrderOf r0.ne' hr (add_left_cancel (e.trans (add_zero _).symm)))
    simpa only [addOrderOf_nsmul_eq_zero,zero_smul,add_zero] using a
  have h11 := alone 1 s1
  have h33 := alone 3 s3
  have h02 : g (X 0) = f (X 2) := by
    rw [e0,e2]
    simpa using travelZero f g seam free hp (by
      intro u lo up i e
      have := uniq u (by omega) i e
      omega)
  have h24 : g (X 2) = f (X 4) := by
    rw [e2,e4]
    apply travelZero f g seam free (by omega)
    intro u lo up i e
    have := uniq u (by omega) i e
    omega
  have h40 : g (X 4) = f (X 0) := by
    rw [e0,e4]
    simpa only [addOrderOf_nsmul_eq_zero] using travelZero f g seam free ht (by
      intro u lo up i e
      have := uniq u up i e
      omega)
  have reps (x : H) : ∃ i, x - X i ∈ zmultiples τ := by
    have aux (i : Fin 5) (e : π x = π (X i)) : x - X i ∈ zmultiples τ := by
      rw [←hk,AddMonoidHom.mem_ker,map_sub,e,sub_self]
    rcases cover (π x) with hx|hx|hx
    · exact ⟨0,aux _ (hx.trans z0.symm)⟩
    · exact ⟨1,aux _ hx⟩
    · exact ⟨3,aux _ hx⟩
  apply pairOf f g seam free reps
  intro i
  rcases units i with rfl|rfl|rfl|rfl|rfl <;> grind only

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup
variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q] [Finite H]
    [Fintype Q] {τ b c : H}

lemma neq_neg_three (hq : Fintype.card Q = 3) {x : Q} (hx : x ≠ 0) : x ≠ -x := by
  classical
  have h := HamOdd.big_order (show Odd (Fintype.card Q) by rw [hq]; exact ⟨1,rfl⟩) hx
  intro e
  have a : 2 • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
  exact nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega) a

lemma cover_three (hq : Fintype.card Q = 3) {x : Q} (hx : x ≠ 0) (z : Q) :
    z = 0 ∨ z = x ∨ z = -x := by
  have d := neq_neg_three hq hx
  let f : Fin 3 → Q := ![0,x,-x]
  have eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin,hq]⟩
    intro i j e
    rcases eq i with rfl|rfl|rfl <;> rcases eq j with rfl|rfl|rfl <;>
      first | rfl | (simp [f,hx,Ne.symm hx,d,Ne.symm d] at e)
  obtain ⟨i,rfl⟩ := bij.surjective z
  rcases eq i with rfl|rfl|rfl <;> simp [f]

lemma threeSpaced (π : H →+ Q) (hk : π.ker = zmultiples τ)
    (hq : Fintype.card Q = 3) (hn : π b ≠ 0) (he : π b = π c)
    {t : ℕ} (hp : 0 < t) (ht : 2*t < addOrderOf τ) (e : b-c = t • τ) :
    Plan τ b c := by
  have z : π ((cols b c) 3) = -π b := by
    change π (b-c-c) = _
    rw [map_sub,map_sub,←he,sub_self,zero_sub]
  apply threePair π hk hn (by rw [z]; exact neg_ne_zero.mpr hn)
    (by rw [z]; exact neq_neg_three hq hn) (by rw [z]; exact cover_three hq hn) hp ht rfl e
  change b-c-c+b = _
  rw [mul_smul,two_smul,←e]
  abel

omit [Finite H] in
lemma nonzero_image (π : H →+ Q) (hs : Function.Surjective π)
    (hq : Fintype.card Q = 3) (h : zmultiples b = ⊤) : π b ≠ 0 := by
  intro he
  have f (q : Q) : q = 0 := by
    obtain ⟨x,rfl⟩ := hs q
    have m : x ∈ zmultiples b := by rw [h]; trivial
    obtain ⟨n,e⟩ := mem_zmultiples_iff.mp m
    rw [←e,map_zsmul,he,smul_zero]
  have : Subsingleton Q := ⟨fun x y => (f x).trans (f y).symm⟩
  have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton Q)
  omega

lemma threeChoice (π : H →+ Q) (hs : Function.Surjective π)
    (hk : π.ker = zmultiples τ) (hq : Fintype.card Q = 3)
    (odd : Odd (addOrderOf τ)) (hb : zmultiples b = ⊤)
    (hc : zmultiples c = ⊤) (d : b ≠ c) (e : b ≠ -c) : Choice τ b c := by
  have hn := nonzero_image π hs hq hb
  have hm := nonzero_image π hs hq hc
  have orient : ∃ y, Signed y c ∧ π b = π y := by
    rcases cover_three hq hn (π c) with h|h|h
    · exact False.elim (hm h)
    · exact ⟨c,.inl rfl,h.symm⟩
    · exact ⟨-c,.inr rfl,by rw [map_neg,h,neg_neg]⟩
  obtain ⟨y,sy,ey⟩ := orient
  have ne : b ≠ y := by rcases sy with rfl|rfl <;> assumption
  have mem : b-y ∈ zmultiples τ := by rw [←hk,AddMonoidHom.mem_ker,map_sub,ey,sub_self]
  obtain ⟨t,pt,lt,s⟩ := half mem odd (sub_ne_zero.mpr ne)
  rcases s with a|a
  · exact ⟨b,y,.inl ⟨.inl rfl,sy⟩,threeSpaced π hk hq hn ey pt lt a.symm⟩
  · have yn : π y ≠ 0 := ey ▸ hn
    rw [neg_sub] at a
    exact ⟨y,b,.inr ⟨sy,.inl rfl⟩,threeSpaced π hk hq yn ey.symm pt lt a.symm⟩

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup HamOdd Equiv HamDecomp
variable {H : Type} [AddCommGroup H] {b c x y τ : H}

def Step (b x y : H) := y = x + b ∨ x = y + b

lemma step_neg (x y b : H) : Step (-b) x y ↔ Step b x y := by
  unfold Step
  rw [or_comm]
  rw [← sub_eq_add_neg,← sub_eq_add_neg,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  exact or_congr eq_comm eq_comm

lemma Signed.step (h : Signed x b) (u v : H) : Step x u v ↔ Step b u v := by
  rcases h with rfl|rfl
  · exact Iff.rfl
  exact step_neg _ _ _

lemma Fits.step (h : Fits b c x y) (u v : H) :
    Step b u v ∨ Step c u v ↔ Step x u v ∨ Step y u v := by
  rcases h with ⟨f,g⟩|⟨f,g⟩
  · rw [f.step,g.step]
  rw [f.step,g.step,or_comm]

lemma Fits.data (h : Fits b c x y) (hb : zmultiples b = ⊤) (hc : zmultiples c = ⊤)
    (d : b ≠ c) (e : b ≠ -c) :
    zmultiples x = ⊤ ∧ zmultiples y = ⊤ ∧ x ≠ y ∧ x ≠ -y := by
  rcases h with ⟨f,g⟩|⟨f,g⟩
  · exact ⟨f.spans hb,g.spans hc,f.diff g d e⟩
  exact ⟨f.spans hc,g.spans hb,f.diff g d.symm (fun a => e (by rw [a,neg_neg]))⟩

lemma cycle [Finite H] (h : zmultiples b = ⊤) :
    (Equiv.addRight b).IsCycleOn Set.univ := by
  apply all_cycle _ 0
  intro y
  obtain ⟨n,hn,rfl⟩ := bounded (x:=y) (τ:=b) (by rw [h]; trivial)
  clear hn
  induction n with
  | zero =>
    rw [zero_smul]
  | succ n ih =>
    rw [succ_nsmul]
    exact ih.apply_right

def mov (x y : H) : Fin 2 → Perm H := ![Equiv.addRight x,Equiv.addRight (-y)]

lemma movSteps (u v x y : H) :
    Step x u v ∨ Step y u v ↔ ∃ i, mov x y i u = v ∨ mov x y i v = u := by
  rw [←step_neg u v y]
  constructor
  · rintro ((e | e) | (e | e))
    · exact ⟨0,.inl e.symm⟩
    · exact ⟨0,.inr e.symm⟩
    · exact ⟨1,.inl e.symm⟩
    · exact ⟨1,.inr e.symm⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact .inl (h.imp Eq.symm Eq.symm)
    · exact .inr (h.imp Eq.symm Eq.symm)

lemma solve [Fintype H] {ℓ : ℕ} [NeZero ℓ] (hl : 3 ≤ ℓ) (ol : Odd ℓ)
    (hb : zmultiples b = ⊤) (hc : zmultiples c = ⊤) (d : b ≠ c) (e : b ≠ -c)
    (ch : Choice τ b c)
    (G : SimpleGraph (Fin ℓ × H))
    (hg : ∀ u v, G.Adj u v ↔ (v = nextH τ u ∨ u = nextH τ v) ∨
      (u.1 = v.1 ∧ (Step b u.2 v.2 ∨ Step c u.2 v.2))) : PermDecomp G 3 := by
  obtain ⟨x,y,fit,inj,pair⟩ := ch
  obtain ⟨sx,sy,hxy,hxy'⟩ := fit.data hb hc d e
  have path : Path (mov x y) (cols x y) := by
    refine ⟨inj,?_,rfl,?_,?_⟩
    · exact zero_add x
    · exact (sub_eq_add_neg x y).symm
    · exact (sub_eq_add_neg (x-y) y).symm
  have cp (i) : (mov x y i).IsCycleOn Set.univ := by
    fin_cases i
    · exact cycle sx
    · exact cycle (b:=-y) (by rw [zmultiples_neg,sy])
  have sh := Fintype.card_le_of_injective (cols x y) inj
  rw [Fintype.card_fin] at sh
  refine switch τ (mov x y) G (mark (cols x y)) hl (by omega) cp ?_ ?_
    (legal τ path) (fun i => horizontal τ _ i (cp i)) (vertical hl ol path pair)
  · intro i j z u
    fin_cases i <;> fin_cases j <;> try contradiction
    · change u + -y ≠ u + x ∧ u + -y ≠ u + -x
      simp [Ne.symm hxy',Ne.symm hxy]
    · change u + x ≠ u + -y ∧ u + x ≠ u + -(-y)
      simp [hxy',hxy]
  · intro u v
    rw [hg,fit.step,movSteps]

end HamSix.Grid

end

section

namespace HamSix.Grid
open AddSubgroup HamOdd

variable {A Q : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q]
    {H : AddSubgroup A} [Fintype H] {a : A}

lemma coordinates
    (odd : Odd (Fintype.card A)) (span : zmultiples a ⊔ H = ⊤) (proper : H ≠ ⊤)
    (φ : A →+ Q) (hφ : φ.ker = zmultiples a) (hs : Function.Surjective φ) :
    ∃ (ℓ : ℕ) (τ : H), 3 ≤ ℓ ∧ Odd ℓ ∧ (τ:A) = ℓ • a ∧
      Function.Bijective (fun z : Fin ℓ × H => z.1.val • a + (z.2:A)) ∧
      Function.Surjective (φ.comp H.subtype) ∧ (φ.comp H.subtype).ker = zmultiples τ := by
  classical
  let _ := Fintype.ofFinite (A ⧸ H)
  let ρ := QuotientAddGroup.mk' H
  have ho := odd_quotient odd H
  have zero (x : A) : ρ x = 0 ↔ x ∈ H := QuotientAddGroup.eq_zero_iff _
  have nz : ρ a ≠ 0 := by
    intro e
    exact proper ((sup_eq_right.mpr (zmultiples_le.mpr ((zero _).mp e))).symm.trans span)
  have full : zmultiples (ρ a) = ⊤ := by
    rw [eq_top_iff']
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    have mx : x ∈ zmultiples a ⊔ H := by rw [span]; trivial
    obtain ⟨v,hv,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp mx
    obtain ⟨z,rfl⟩ := mem_zmultiples_iff.mp hv
    change ρ (z • a + w) ∈ _
    rw [map_add,map_zsmul,(zero _).mpr hw,add_zero]
    exact zsmul_mem (mem_zmultiples _) _
  let ℓ := addOrderOf (ρ a)
  let τ : H := ⟨ℓ • a,(zero _).mp (by rw [map_nsmul]; exact addOrderOf_nsmul_eq_zero _)⟩
  let coord := fun z : Fin ℓ × H => z.1.val • a + (z.2:A)
  have ht : (τ:A) = ℓ • a := rfl
  have bij : Function.Bijective coord := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
      change i.val • a + (x:A) = j.val • a + (y:A) at hxy
      have hij := congrArg ρ hxy
      rw [map_add,map_add,map_nsmul,map_nsmul,(zero _).mpr x.property,
        (zero _).mpr y.property,add_zero,add_zero] at hij
      have he : i = j := Fin.ext ((nsmul_eq_nsmul_iff_modEq.mp hij).eq_of_lt_of_lt i.isLt j.isLt)
      subst j
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hxy))
    · rw [Fintype.card_prod,Fintype.card_fin]
      change addOrderOf (ρ a) * _ = _
      rw [addOrderOf_eq_card_of_zmultiples_eq_top full,← Nat.card_eq_fintype_card (α:=H),
        ← card_eq_card_quotient_mul_card_addSubgroup H,Nat.card_eq_fintype_card]
  have ea : φ a = 0 := AddMonoidHom.mem_ker.mp (by rw [hφ]; exact mem_zmultiples _)
  refine ⟨ℓ,τ,big_order ho nz,ho.of_dvd_nat addOrderOf_dvd_card,ht,bij,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨⟨i,u⟩,rfl⟩ := bij.surjective x
    refine ⟨u,?_⟩
    change φ (u:A) = φ (i.val • a + (u:A))
    rw [map_add,map_nsmul,ea,smul_zero,zero_add]
  · apply le_antisymm
    · intro x hx
      have mx : (x:A) ∈ φ.ker := hx
      rw [hφ] at mx
      obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp mx
      have hm : z • ρ a = 0 := by rw [← map_zsmul,hz]; exact (zero _).mpr x.property
      obtain ⟨j,ej⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm
      apply mem_zmultiples_iff.mpr
      refine ⟨j,Subtype.ext ?_⟩
      change j • (τ:A) = (x:A)
      rw [ht,← hz,ej,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul]
    · apply zmultiples_le.mpr
      apply AddMonoidHom.mem_ker.mpr
      change φ (τ:A) = 0
      rw [ht,map_nsmul,ea,smul_zero]

end HamSix.Grid

end

section

namespace HamSix.Grid
open HamOdd HamDecomp AddSubgroup

variable {A : Type} [AddCommGroup A]

def six (a b c : A) := SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)

lemma Step.ne {a x y : A} (s : Step a x y) (h : a ≠ 0) : x ≠ y := by
  rintro rfl
  rcases s with s|s <;> exact h (add_left_cancel (s.symm.trans (add_zero _).symm))

lemma Step.flip {a x y : A} (s : Step a x y) : Step a y x := Or.symm s

lemma edge_iff (a b c x y : A) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) :
    (six a b c).Adj x y ↔ Step a x y ∨ Step b x y ∨ Step c x y := by
  have one (u v : A) :
      -u+v ∈ ({a,-a,b,-b,c,-c} : Set A) ↔ Step a u v ∨ Step b u v ∨ Step c u v := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,neg_add_eq_iff_eq_add,Step,
      ← sub_eq_add_neg,eq_sub_iff_add_eq]
    grind only
  rw [six,SimpleGraph.addCayley_adj,one,one]
  constructor
  · rintro ⟨-,e|e⟩
    · exact e
    rcases e with q|q|q
    · exact .inl q.flip
    · exact .inr (.inl q.flip)
    · exact .inr (.inr q.flip)
  · intro e
    refine ⟨?_,.inl e⟩
    rcases e with he|he|he
    · exact he.ne na
    · exact he.ne nb
    · exact he.ne nc

variable {H : AddSubgroup A} [Fintype H] {ℓ : ℕ} [NeZero ℓ] {τ : H} {a : A} {b c : H}

lemma mapped (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (hl : 3 ≤ ℓ) (ol : Odd ℓ) (ht : (τ:A) = ℓ • a)
    (bij : Function.Bijective (fun z : Fin ℓ × H => z.1.val • a + (z.2:A)))
    (hb : zmultiples b = ⊤) (hc : zmultiples c = ⊤) (d : b ≠ c) (e : b ≠ -c)
    (ch : Choice τ b c) : PermDecomp (six a (b:A) (c:A)) 3 := by
  let w : Fin ℓ × H ≃ A := Equiv.ofBijective _ bij
  let P := SimpleGraph.comap w (six a (b:A) (c:A))
  apply HamFour.transport (P:=P) w (fun _ _ => Iff.rfl)
  apply solve hl ol hb hc d e ch
  have up (u : Fin ℓ × H) : w u + a = w (nextH τ u) := (coord_next hl ht _).symm
  have side (x : H) (u v : Fin ℓ × H) : Step (x:A) (w u) (w v) ↔
      u.1 = v.1 ∧ Step x u.2 v.2 := by
    have translate (z : Fin ℓ × H) : w z + (x:A) = w (z.1,z.2+x) := add_assoc (z.1.val • a) (z.2:A) (x:A)
    simp only [Step,translate,w.injective.eq_iff,Prod.ext_iff]
    grind only
  intro u v
  change (six a (b:A) (c:A)).Adj (w u) (w v) ↔ _
  have nb' : (b:A) ≠ 0 := fun e => nb (Subtype.ext e)
  have nc' : (c:A) ≠ 0 := fun e => nc (Subtype.ext e)
  rw [edge_iff _ _ _ _ _ na nb' nc',side,side,←and_or_left]
  unfold Step
  rw [up,up,w.injective.eq_iff,w.injective.eq_iff]

end HamSix.Grid

end

section

namespace HamSix
open AddSubgroup HamDecomp
namespace Grid
variable {A : Type} [AddCommGroup A] {H : AddSubgroup A}

lemma spans_subtype (x : H) (h : zmultiples (x:A) = H) : zmultiples x = ⊤ := by
  rw [eq_top_iff']
  intro y
  have hy : (y:A) ∈ zmultiples (x:A) := by rw [h]; exact y.property
  obtain ⟨n,e⟩ := mem_zmultiples_iff.mp hy
  exact mem_zmultiples_iff.mpr ⟨n,Subtype.ext e⟩

lemma combine [Fintype A] (a b c : A)
    (odd : Odd (Fintype.card A)) (span : zmultiples a ⊔ zmultiples b = ⊤)
    (cases : zmultiples a = ⊤ ∨ (zmultiples a).index = 3 ∨
      (zmultiples a ⊓ zmultiples b = ⊥ ∧ addOrderOf b = 5))
    (same : zmultiples b = zmultiples c) (neq : zmultiples b ≠ ⊤)
    (d : b ≠ c) (e : b ≠ -c) (nz : b ≠ 0) : PermDecomp (six a b c) 3 := by
  classical
  let K := zmultiples a
  let H := zmultiples b
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (A ⧸ K)
  let φ := QuotientAddGroup.mk' K
  have hφ : φ.ker = zmultiples a := QuotientAddGroup.ker_mk' K
  have hs := QuotientAddGroup.mk'_surjective K
  obtain ⟨ℓ,τ,hl,ol,ht,bij,sj,ker⟩ := coordinates odd span neq φ hφ hs
  let _ : NeZero ℓ := ⟨by omega⟩
  let B : H := ⟨b,mem_zmultiples _⟩
  let C : H := ⟨c,by change c ∈ zmultiples b; rw [same]; exact mem_zmultiples _⟩
  have sb : zmultiples B = ⊤ := spans_subtype B rfl
  have sc : zmultiples C = ⊤ := spans_subtype C same.symm
  have na : a ≠ 0 := by
    intro u
    rw [zmultiples_eq_bot.mpr u,bot_sup_eq] at span
    exact neq span
  have nb : B ≠ 0 := fun u => nz (congrArg Subtype.val u)
  have nc : C ≠ 0 := fun u =>
    nz (zmultiples_eq_bot.mp (same.trans (zmultiples_eq_bot.mpr (congrArg Subtype.val u))))
  have BC : B ≠ C := fun u => d (congrArg Subtype.val u)
  have BC' : B ≠ -C := fun u => e (congrArg Subtype.val u)
  have ot : Odd (addOrderOf τ) := by
    rw [←AddSubgroup.addOrderOf_coe]
    exact odd.of_dvd_nat addOrderOf_dvd_card
  apply mapped na nb nc hl ol ht bij sb sc BC BC'
  rcases cases with a1|a3|⟨a0,h5⟩
  · have full : zmultiples τ = ⊤ := by
      rw [←ker,eq_top_iff']
      intro x
      change (x:A) ∈ φ.ker
      rw [hφ,a1]
      trivial
    exact singleChoice ot full nb nc BC BC'
  · have q : Fintype.card (A ⧸ K) = 3 := by
      rw [← Nat.card_eq_fintype_card,← AddSubgroup.index_eq_card]
      exact a3
    exact threeChoice _ sj ker q ot sb sc BC BC'
  · have z : τ = 0 := by
      apply Subtype.ext
      apply (eq_bot_iff_forall _).mp a0
      exact ⟨ht.symm ▸ nsmul_mem (mem_zmultiples a) ℓ,τ.property⟩
    have n : Fintype.card H = 5 := by
      rw [←Nat.card_eq_fintype_card,Nat.card_zmultiples,h5]
    rw [z]
    exact fiveChoice n sb nb nc BC BC'

end Grid

theorem unitGoal : UnitGoal := by
  intro A _ _ a b c odd ha same neq d e nz
  exact Grid.combine a b c odd (by rw [ha,top_sup_eq]) (.inl ha) same neq d e nz

theorem threeGoal : ThreeGoal := by
  intro A _ _ a b c odd span ha same neq d e nz
  exact Grid.combine a b c odd span (.inr (.inl ha)) same neq d e nz

theorem fiveGoal : FiveGoal := by
  intro A _ _ a b c odd span ha hb same neq d e nz
  exact Grid.combine a b c odd span (.inr (.inr ⟨ha,hb⟩)) same neq d e nz

end HamSix

end
