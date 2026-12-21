import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen

section

namespace HamSix
open Equiv
open scoped Fin.CommRing

variable {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]

structure Board (a : A) (π : A → Q) (P : Perm A) (n m : ℕ) [NeZero m] where
  pos : ℕ → Fin m → A
  col : ℕ → Q
  twist : Fin m
  three : 3 ≤ n
  width : 3 ≤ m
  onto : ∀ x, ∃ i < n, ∃ j, pos i j = x
  proj : ∀ i j, π (pos i j) = col i
  inj : ∀ i j, i < n → j < n → col i = col j → i = j
  same : col n = col 0
  rows : ∀ i, Function.Injective (pos i)
  along : ∀ i j, P (pos i j) = pos (i+1) j
  up : ∀ i j, pos i j + a = pos i (j+1)
  seam : ∀ j, pos n j = pos 0 (j + twist)
  fibers : ∀ x y, π x = π y ↔ y-x ∈ AddSubgroup.zmultiples a

def LowLaw (u : Fin m) (d : ℕ) : Prop :=
  (∀ j : Fin m, j ∈ AddSubgroup.zmultiples u ↔ d ∣ j.val) ∨
    (d = 3 ∧ ∃ k : ℕ, 0 < k ∧ 2*k < m ∧ k • u = 1)

structure Cuts (n m : ℕ) [NeZero m] where
  d : ℕ
  dmin : 3 ≤ d
  dmax : d ≤ m
  odd : Odd d
  u : List ℕ
  sorted : u.Pairwise (· < ·)
  short : ∀ j ∈ u, j + 2 < n
  even : Even u.length
  sign : Bool

namespace Cuts
variable (D : Cuts n m) {a : A} {π : A → Q} {P : Perm A}

def level (k : ℕ) : ℤ := if Even k then 0 else if D.sign then 1 else -1

def pre (i : ℕ) (j : Fin m) : Prop :=
  ∃ k, ∃ h : k < D.u.length, D.u[k] = i ∧ j = (D.level k : Fin m)

def mark (i : ℕ) (j : Fin m) : Prop :=
  D.pre i j ∨ (i+2=n ∧ j.val+1<D.d ∧ Even j.val) ∨
    (i+1=n ∧ j.val+1<D.d ∧ Odd j.val)

def atPoint (L : Board a π P n m) (x : A) : Prop :=
  ∃ i j, D.mark i j ∧ L.pos i j = x

def hit (L : Board a π P n m) (x : A) : Prop :=
  ∃ i j, D.mark i j ∧ (L.pos i j = x ∨ L.pos (i+1) j = x)

def treeEdge (i : ℕ) : Prop := i ∈ D.u ∨ i+2=n ∨ i+1=n

end Cuts

def Horizontal (a : A) (P : Perm A) (M : A → Prop) : Prop :=
  ∀ f : A → ℤ, (∀ x, ¬ M x → ¬ M (x-a) → f x = f (P x)) →
    (∀ x, M x → f x = f (x+a)) → (∀ x, M x → f (P x) = f (P x+a)) →
    ∀ x y, f x = f y

def Vertical (a : A) (B C : Perm A) (M N : A → Prop) : Prop :=
  ∀ f : A → ℤ, (∀ x, ¬ M x → ¬ M (B⁻¹ x) → ¬ N x → ¬ N (C⁻¹ x) → f x = f (x+a)) →
    (∀ x, M x → f x = f (B x)) → (∀ x, M x → f (x+a) = f (B x+a)) →
    (∀ x, N x → f x = f (C x)) → (∀ x, N x → f (x+a) = f (C x+a)) →
    ∀ x y, f x = f y

def NoDup (P : Perm A) (M : A → Prop) : Prop := ∀ x, M x → ¬ M (P x)
end HamSix

end

section

namespace HamSix
open Equiv
open scoped Fin.CommRing

variable {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B C : Perm A}
    {L : Board a π B n m} {R : Board a π C n m} {D E : Cuts n m}

def Triple (L : Board a π B n m) (q : Q) : Prop :=
  q = L.col (n-2) ∨ q = L.col (n-1) ∨ q = L.col n

def SparseMeet (L : Board a π B n m) (R : Board a π C n m) : Prop :=
  ∀ x y, Triple L x → Triple R x → Triple L y → Triple R y → x=y

def Linked (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m) : Prop :=
  ∀ f : Q → ℤ,
    (∀ i, D.treeEdge i → f (L.col i) = f (L.col (i+1))) →
    (∀ i, E.treeEdge i → f (R.col i) = f (R.col (i+1))) → ∀ x y, f x = f y

def Apart (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m) : Prop :=
  ∀ x, D.hit L x → ¬ E.hit R x

structure Fits (D : Cuts n m) (L : Board a π B n m) : Prop where
  law : LowLaw L.twist D.d
  wrap : ∀ i j, D.pre i j → i = 0 → ∀ r : Fin m, r.val+1<D.d → Odd r.val → r+L.twist ≠ j

def TreeGoal : Prop :=
  ∀ {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
    {a : A} {π : A → Q} {B C : Perm A}
    (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m),
    n = Fintype.card Q → n = D.u.length + E.u.length + 5 →
    Fits D L → Fits E R → SparseMeet L R → Linked D E L R → Apart D E L R →
    (∀ x, D.atPoint L x → ¬D.atPoint L (B x)) →
    (∀ x, E.atPoint R x → ¬E.atPoint R (C x)) →
    Vertical a B C (D.atPoint L) (E.atPoint R)

namespace Board

lemma exact {i j : ℕ} {r s : Fin m} (L : Board a π B n m) (hi : i<n) (hj : j<n)
    (h : L.pos i r = L.pos j s) : i=j ∧ r=s := by
  have e := L.inj i j hi hj (by rw [←L.proj i r,h,L.proj])
  subst j
  exact ⟨rfl,L.rows _ h⟩

lemma col_step (L : Board a π B n m) (x : A) : π (x+a) = π x := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.up,L.proj,L.proj]

lemma comm (L : Board a π B n m) (x : A) : B (x+a) = B x+a := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.up,L.along,L.along,L.up]

lemma prev (L : Board a π B n m) (i) (j : Fin m) :
    L.pos i j - a = L.pos i (j-1) := by
  rw [sub_eq_iff_eq_add,L.up,sub_add_cancel]

end Board

namespace Cuts

lemma pre_lt {i} {j : Fin m} (h : D.pre i j) : i+2<n := by
  obtain ⟨k,hk,rfl,_⟩ := h
  exact D.short _ (List.getElem_mem _)

lemma lt {i} {j : Fin m} (h : D.mark i j) : i<n := by
  rcases h with h|h|h
  · have := pre_lt h; omega
  · omega
  · omega

lemma point_iff (L : Board a π B n m) (D : Cuts n m) {i} (h : i<n) (j : Fin m) :
    D.atPoint L (L.pos i j) ↔ D.mark i j := by
  constructor
  · rintro ⟨r,s,m,e⟩
    obtain ⟨rfl,rfl⟩ := L.exact (lt m) h e
    exact m
  · exact fun m => ⟨i,j,m,rfl⟩

lemma hit_iff (L : Board a π B n m) (D : Cuts n m) (x) :
    D.hit L x ↔ D.atPoint L x ∨ D.atPoint L (B⁻¹ x) := by
  constructor
  · rintro ⟨i,j,m,e|e⟩
    · exact Or.inl ⟨i,j,m,e⟩
    · exact Or.inr ⟨i,j,m,B.eq_symm_apply.mpr ((L.along _ _).trans e)⟩
  · rintro (⟨i,j,m,e⟩|⟨i,j,m,e⟩)
    · exact ⟨i,j,m,Or.inl e⟩
    · exact ⟨i,j,m,Or.inr ((L.along _ _).symm.trans (B.eq_symm_apply.mp e))⟩
end Cuts
end HamSix

end

section

namespace HamSix
open Finset
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {u : Fin m} {d : ℕ} {A : Fin m → ℤ}

lemma val_one (hm : 3 ≤ m) : (1 : Fin m).val = 1 := by
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]

lemma val_next {j : Fin m} (h : j.val+1 < m) : (j+1).val = j.val+1 := by
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt h]

lemma val_two (hm : 3 ≤ m) : ((1 : Fin m)+1).val = 2 := by
  rw [val_next (by rw [val_one hm]; omega),val_one hm]

lemma at_low {i j : Fin m} (law : ∀ r : Fin m, r ∈ AddSubgroup.zmultiples u ↔ d ∣ r.val)
    (hi : i.val < d) (hj : j.val < d) (h : j-i ∈ AddSubgroup.zmultiples u) : i=j := by
  have test {r s : Fin m} (hs : s.val < d) (e : r<s) (mem : s-r ∈ AddSubgroup.zmultiples u) :
      False := by
    have dv := (law _).mp mem
    rw [Fin.sub_val_of_le e.le] at dv
    exact (not_le.mpr (show s.val-r.val < d by omega)) (Nat.le_of_dvd (by omega) dv)
  rcases lt_trichotomy i j with e|e|e
  · exact (test hj e h).elim
  · exact e
  exact (test hi e (by simpa using (AddSubgroup.zmultiples u).neg_mem h)).elim

lemma invariant (law : ∀ r : Fin m, r ∈ AddSubgroup.zmultiples u ↔ d ∣ r.val)
    (high : ∀ j : Fin m, d ≤ j.val → A j = A (j+u)) :
    Function.Periodic A u := by
  classical
  intro i
  by_cases hi : d ≤ i.val
  · exact (high i hi).symm
  let T := univ.filter fun j : Fin m => j-i ∈ AddSubgroup.zmultiples u
  have mem (j : Fin m) : j ∈ T ↔ j-i ∈ AddSubgroup.zmultiples u := by simp [T]
  have su : ∑ j ∈ T, A (j+u) = ∑ j ∈ T, A j := by
    apply sum_bijective (Equiv.addRight u) (Equiv.addRight u).bijective _ (fun j _ => rfl)
    intro j
    change j ∈ T ↔ j+u ∈ T
    rw [mem,mem,add_sub_right_comm]
    exact (add_mem_cancel_right (AddSubgroup.mem_zmultiples u)).symm
  have hz : ∑ j ∈ T, (A (j+u)-A j) = 0 := by rw [sum_sub_distrib,su,sub_self]
  rw [sum_eq_single i] at hz
  · exact sub_eq_zero.mp hz
  · intro j hj bad
    exact sub_eq_zero.mpr (high _ (by
      by_contra! h
      exact bad (at_low law (by omega) h ((mem _).mp hj)).symm)).symm
  · intro h
    exact (h (by simp [T])).elim

lemma transfer (per : Function.Periodic A u) {i j : Fin m}
    (h : j - i ∈ AddSubgroup.zmultiples u) : A j = A i := by
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have := per.zsmul z i
  rw [hz,add_sub_cancel] at this
  exact this

lemma spread (hd : 3 ≤ d)
    (law : ∀ r : Fin m, r ∈ AddSubgroup.zmultiples u ↔ d ∣ r.val)
    (per : Function.Periodic A u)
    (step : ∀ i : Fin m, i.val + 1 < d → A i = A (i+1)) :
    ∀ j, A j = A 0 := by
  have low (j : Fin m) (h : j.val < d) : A j = A 0 := by
    obtain ⟨k,hk⟩ := j
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq : (⟨k,Nat.lt_of_succ_lt hk⟩ : Fin m)+1 = ⟨k+1,hk⟩ := by
        ext
        rw [val_next hk]
      rw [←eq,←step _ h]
      exact ih (by omega) (by exact Nat.lt_of_succ_lt h)
  intro j
  let i : Fin m := ⟨j.val % d,(Nat.mod_le _ _).trans_lt j.isLt⟩
  have h : j-i ∈ AddSubgroup.zmultiples u := by
    rw [law,Fin.sub_val_of_le (show i ≤ j from Nat.mod_le _ _)]
    exact Nat.dvd_sub_mod _
  exact (transfer per h).trans (low i (Nat.mod_lt _ (by omega)))

end HamSix

end

section

namespace HamSix
open scoped Fin.CommRing
variable {m : ℕ} [NeZero m] {u : Fin m} {k : ℕ} {A : Fin m → ℤ}

lemma nsmul_unique (hu : k • u = 1) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : i • u = j • u) : i=j := by
  have eq := congrArg (fun x : Fin m => k • x) h
  rw [smul_comm k i,smul_comm k j,hu,nsmul_one,nsmul_one] at eq
  have hv := congrArg Fin.val eq
  rwa [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hv

lemma low3 (hm : 3 ≤ m) (j : Fin m) (h : j.val < 3) :
    j=0 ∨ j=1 ∨ j=1+1 := by
  simp only [Fin.ext_iff,Fin.val_zero,val_one hm,val_two hm]
  omega

lemma short_high (hm : 3 ≤ m) (hk : 0 < k) (hs : 2*k < m) (hu : k • u = 1)
    (high : ∀ j : Fin m, 3 ≤ j.val → A j = A (j+u)) {s : ℕ} (he : s=0 ∨ s=k) :
    A (s • u + u) = A ((s+k) • u) := by
  have next (j : ℕ) (hl : s<j) (hr : j < s+k) : 3 ≤ (j • u).val := by
    by_contra! h
    have en {r : ℕ} (hr : r < m) := nsmul_unique hu (i:=j) (by omega : j < m) hr
    rcases low3 hm _ h with e|e|e
    · have := en (r:=0) (by omega) (by simpa using e)
      omega
    · have := en (r:=k) (by omega) (e.trans hu.symm)
      omega
    · have := en (r:=k+k) (by omega) (by rw [add_smul,hu]; exact e)
      omega
  have run (t : ℕ) (h₁ : s+1 ≤ t) (h₂ : t ≤ s+k) : A (s • u + u) = A (t • u) := by
    induction t, h₁ using Nat.le_induction with
    | base => rw [succ_nsmul]
    | succ j hj ih =>
      rw [succ_nsmul,←high _ (next _ hj h₂)]
      exact ih (by omega)
  exact run _ (by omega) le_rfl

lemma short_constant (hm : 3 ≤ m) (hk : 0 < k) (hs : 2*k < m) (hu : k • u = 1)
    (high : ∀ j : Fin m, 3 ≤ j.val → A j = A (j+u))
    (a : A 0 = A 1) (b : A (1+u) = A (1+1+u)) (c : A (1+1) = A (0+u)) :
    ∀ j, A j = A 0 := by
  have t := short_high hm hk hs hu high (s:=0) (Or.inl rfl)
  have r := short_high hm hk hs hu high (s:=k) (Or.inr rfl)
  rw [zero_smul,zero_add,zero_add,hu] at t
  rw [add_smul,hu] at r
  rw [zero_add] at c
  have per : Function.Periodic A u := by
    intro j
    by_cases h : 3 ≤ j.val
    · exact (high j h).symm
    rcases low3 hm j (by omega) with rfl|rfl|rfl
    · rw [zero_add,t,a]
    · rw [r,c,t]
    · rw [←b,r]
  have one : Function.Periodic A 1 := by
    simpa only [hu] using per.nsmul k
  intro j
  simpa only [nsmul_one,Fin.cast_val_eq_self,zero_add] using one.nsmul j.val 0

end HamSix

end

section

namespace HamSix
open scoped Fin.CommRing
open HamOdd
variable {m n : ℕ} [NeZero m] {u : Fin m} {d : ℕ} {A B : Vec m}

def line (d : ℕ) (e : Bool) (j : Fin m) := j.val+1 < d ∧ (Even j.val ↔ e = true)

structure Stroke (d : ℕ) (e : Bool) (X Y : Vec m) : Prop where
  cross : ∀ i, ¬line d e i → ¬line d e (i-1) → X i = Y i
  both : ∀ i, line d e i → X i = X (i+1) ∧ Y i = Y (i+1)

namespace Stroke
variable {e : Bool}

lemma cross_high (s : Stroke d e A B) (hd : 3 ≤ d) (i : Fin m) (hi : d ≤ i.val) :
    A i = B i := by
  apply s.cross
  · intro h; have := h.1; omega
  · intro h
    have := h.1
    rw [Fin.val_sub_one_of_ne_zero (by intro h; rw [h] at hi; simp at hi; omega)] at this
    omega

lemma plain (h : ∀ i : Fin m, i.val+1 < d → B i = B (i+1)) (j : Fin m)
    (hj : j.val < d) : B j = B 0 := by
  obtain ⟨k,hk⟩ := j
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : (⟨k,Nat.lt_of_succ_lt hk⟩ : Fin m)+1 = ⟨k+1,hk⟩ := by
      ext
      rw [val_next hk]
    rw [←eq,←h _ hj]
    exact ih _ (Nat.lt_of_succ_lt hj)

lemma all (hm : 3 ≤ m) (hd : 3 ≤ d) (hm' : d ≤ m)
    (law : LowLaw u d) (h : Stroke d true A B) (g : Stroke d false B (fun i => A (i+u))) :
    Uniform A (A 0) ∧ Uniform B (A 0) := by
  have high (j : Fin m) (hj : d ≤ j.val) : A j = A (j+u) :=
    (h.cross_high hd _ hj).trans (g.cross_high hd _ hj)
  have mid (i : Fin m) (hi : i.val+1 < d) : B i = B (i+1) := by
    by_cases he : Even i.val
    · exact (h.both _ ⟨hi,iff_of_true he rfl⟩).2
    · exact (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).1
  have last := g.cross 0 (by simp [line]) (by
    have vv : ((0:Fin m)-1).val = m-1 := by
      rw [Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
    intro e; have := e.1; omega)
  have ha : Uniform A (A 0) := by
    rcases law with l|⟨rfl,k,hk,hs,hu⟩
    · have per := invariant l high
      apply spread hd l per
      intro i hi
      by_cases he : Even i.val
      · exact (h.both _ ⟨hi,iff_of_true he rfl⟩).1
      · have z := (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).2
        change A (i+u) = A (i+1+u) at z
        simpa only [per _] using z
    · have he : A (1+1) = B (1+1) := by
        apply h.cross
        · intro e; have := e.1; rw [val_two hm] at this; omega
        · simp [line,Nat.mod_eq_of_lt (show 1 < m by omega)]
      refine short_constant hm hk hs hu high ?_ ?_ ?_
      · simpa using (h.both 0 (by simp [line])).1
      · exact (g.both 1 (by simp [line,Nat.mod_eq_of_lt (show 1 < m by omega)])).2
      · exact he.trans ((plain mid _ (by rw [val_two hm]; decide)).trans last)
  refine ⟨ha,?_⟩
  intro i
  by_cases lo : i.val < d
  · exact (plain mid i lo).trans (last.trans (ha _))
  exact (h.cross_high hd i (not_lt.mp lo)).symm.trans (ha i)
end Stroke
end HamSix

end

section

namespace HamSix
open Equiv HamOdd
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {D : Cuts n m} {F : ℕ → Vec m}

structure Route (D : Cuts n m) (F : ℕ → Vec m) : Prop where
  pass : ∀ i, i < n → ∀ j, ¬ D.mark i j → ¬ D.mark i (j-1) → F i j = F (i+1) j
  side : ∀ i j, D.mark i j → F i j = F i (j+1) ∧ F (i+1) j = F (i+1) (j+1)

namespace Cuts
def pick (D : Cuts n m) (k : ℕ) := if h : k < D.u.length then D.u[k] else n-2

lemma pick_lt {k : ℕ} (h : k < D.u.length) : D.pick k = D.u[k] := dif_pos h
lemma pick_end (D : Cuts n m) : D.pick D.u.length = n-2 := dif_neg (by omega)

lemma chain {i j : ℕ} (hi : i<j) (hj : j ≤ D.u.length) : D.pick i < D.pick j := by
  have ei := pick_lt (D:=D) (k:=i) (by omega)
  rw [ei]
  rcases hj.eq_or_lt with rfl|t
  · rw [pick_end]
    have := D.short D.u[i] (List.getElem_mem _)
    omega
  rw [pick_lt t]
  exact List.pairwise_iff_getElem.mp D.sorted _ _ _ _ hi

lemma inj {i j : ℕ} (hi : i ≤ D.u.length) (hj : j ≤ D.u.length)
    (he : D.pick i = D.pick j) : i=j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (chain t hj).ne he |>.elim
  · exact t
  · exact (chain t hi).ne he.symm |>.elim

lemma bound (D : Cuts n m) (k : ℕ) : D.pick k ≤ n-2 := by
  unfold pick
  split
  next h => have := D.short D.u[k] (List.getElem_mem _); omega
  exact le_rfl

lemma step_level (D : Cuts n m) (k : ℕ) :
    D.level (k+1) = D.level k + 1 ∨ D.level k = D.level (k+1) + 1 := by
  cases e : D.sign <;> by_cases hk : Even k <;> norm_num [level,Nat.even_add_one,hk,e]

lemma unique_pre {k : ℕ} (hk : k < D.u.length) (j : Fin m) :
    D.mark D.u[k] j ↔ j = (D.level k : Fin m) := by
  have := D.short D.u[k] (List.getElem_mem _)
  constructor
  · rintro (⟨l,hl,e,z⟩|h|h)
    · have h := inj (D:=D) hl.le hk.le (by rw [pick_lt hl,pick_lt hk,e])
      subst l
      exact z
    · omega
    · omega
  exact fun e => Or.inl ⟨k,hk,rfl,e⟩

lemma first (D : Cuts n m) (hn : 3 ≤ n) (j : Fin m) :
    D.mark (n-2) j ↔ line D.d true j := by
  have hp : ¬D.pre (n-2) j := fun h => by have := pre_lt h; omega
  simp [mark,hp,line,show n-2+2=n by omega,show n-2+1≠n by omega]

lemma second (D : Cuts n m) (hn : 3 ≤ n) (j : Fin m) :
    D.mark (n-1) j ↔ line D.d false j := by
  have hp : ¬D.pre (n-1) j := fun h => by have := pre_lt h; omega
  simp [mark,hp,line,show n-1+2≠n by omega,show n-1+1=n by omega]
end Cuts
namespace Route
variable (h : Route D F)
include h

lemma no_change {i : ℕ} (hi : i+2 < n) (e : i ∉ D.u) : F i = F (i+1) := by
  have nm (j : Fin m) : ¬ D.mark i j := by
    rintro (⟨k,hk,rfl,_⟩|t|t)
    · exact e (List.getElem_mem _)
    · omega
    · omega
  exact funext (fun j => h.pass _ (by omega) _ (nm j) (nm _))

lemma gap {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n-2)
    (he : ∀ l, i ≤ l → l < j → l ∉ D.u) : F i = F j := by
  induction j, hi using Nat.le_induction with
  | base => rfl
  | succ j h₁ ih =>
    rw [←h.no_change (i:=j) (by omega) (he j h₁ (by omega))]
    exact ih (by omega) (fun l a b => he _ a (by omega))

lemma enter : F 0 = F (D.pick 0) := by
  apply h.gap (Nat.zero_le _) (D.bound _)
  intro j hj ej hmem
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hmem
  rw [←Cuts.pick_lt hk] at ej
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · omega
  have := Cuts.chain hp hk.le
  omega

lemma advance {k : ℕ} (hk : k < D.u.length) : F (D.u[k]+1) = F (D.pick (k+1)) := by
  have inc := Cuts.chain (show k<k+1 by omega) hk
  rw [Cuts.pick_lt hk] at inc
  apply h.gap inc (D.bound _)
  intro j hj ej hmem
  obtain ⟨l,hl,rfl⟩ := List.getElem_of_mem hmem
  rw [←Cuts.pick_lt hl] at ej
  rw [←Cuts.pick_lt hl,←Cuts.pick_lt hk] at hj
  by_cases e : l < k+1
  · rcases (show l=k ∨ l<k by omega) with rfl|t
    · omega
    have := Cuts.chain t hk.le; omega
  · rcases (show l=k+1 ∨ k+1<l by omega) with rfl|t
    · omega
    have := Cuts.chain t hl.le; omega

lemma extra {k : ℕ} (hk : k < D.u.length) :
    Cap (D.level k : Fin m) (F (D.pick k)) (F (D.pick (k+1))) := by
  rw [Cuts.pick_lt hk,←h.advance hk]
  have u := h.side _ _ ((Cuts.unique_pre hk _).mpr rfl)
  refine ⟨u.1,u.2,?_⟩
  intro j e g
  apply h.pass _ (by have := D.short _ (List.getElem_mem hk); omega)
  · rwa [Cuts.unique_pre hk]
  · rwa [Cuts.unique_pre hk,sub_eq_iff_eq_add]

end Route
end HamSix

end

section

namespace HamSix
open Equiv HamOdd
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {D : Cuts n m} {F : ℕ → Vec m}

namespace Route
variable (h : Route D F)
include h

lemma headstroke (hn : 3 ≤ n) : Stroke D.d true (F (n-2)) (F (n-1)) := by
  have z : n-1 = n-2+1 := by omega
  rw [z]
  constructor
  · intro i e f
    apply h.pass _ (by omega)
    · rwa [D.first hn]
    · rwa [D.first hn]
  · intro i e
    exact h.side _ _ ((D.first hn _).mpr e)

lemma tailstroke (hn : 3 ≤ n) : Stroke D.d false (F (n-1)) (F n) := by
  have z : n-1+1 = n := by omega
  constructor
  · intro i e f
    have w := h.pass (n-1) (by omega) i (by rwa [D.second hn]) (by rwa [D.second hn])
    rwa [z] at w
  · intro i e
    have := h.side _ _ ((D.second hn _).mpr e)
    rwa [z] at this

lemma prefix_all {c : ℤ} (a : ∀ k ≤ D.u.length, Uniform (F (D.pick k)) c) :
    ∀ i ≤ n-2, Uniform (F i) c := by
  intro i hi
  induction i with
  | zero => rw [h.enter]; exact a _ (Nat.zero_le _)
  | succ i ih =>
    by_cases he : i ∈ D.u
    · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem he
      rw [h.advance hk]
      exact a _ hk
    rw [←h.no_change (by omega) he]
    exact ih (by omega)

lemma compress (hm : 3 ≤ m) (hn : 3 ≤ n) :
    F 0 0 = F 0 1 ∧ (∀ j, j≠0 → j≠1 → F 0 j = F (n-2) j) ∧
      ∀ c, Uniform (F 0) c → ∀ i ≤ n-2, Uniform (F i) c := by
  let W : Vec m := fun j => if j=0 ∨ j=1 then F 0 0 else F (n-2) j
  let r := D.u.length
  let V : ℕ → Vec m := fun i => if i ≤ r then F (D.pick i) else W
  have v0 : V 0 = F 0 := by simp [V,←h.enter]
  have vr : V r = F (n-2) := by simp [V,r,Cuts.pick_end]
  have ve : V (r+1) = W := ite_eq_right (by omega)
  have step (i : ℕ) (hi : i ≤ r) : Cap (D.level i : Fin m) (V i) (V (i+1)) := by
    rcases hi.eq_or_lt with rfl|e
    · rw [vr,ve,show D.level r = 0 by simp [Cuts.level,r,D.even],Int.cast_zero]
      have ha := (h.headstroke hn).both 0 (by simp [line]; have := D.dmin; omega)
      refine ⟨ha.1,?_,?_⟩
      · simp [W]
      · intro j a b
        rw [zero_add] at b
        simp [W,a,b]
    · simp only [V,ite_eq_left e.le,ite_eq_left (show i+1≤r from e)]
      exact h.extra e
  obtain ⟨cap,restore⟩ := trace_close hm r D.level V
    (by simp [Cuts.level,r,D.even]) (fun i _ => D.step_level i) step
  rw [v0,ve,show D.level 0 = 0 by simp [Cuts.level],Int.cast_zero] at cap
  rw [v0,ve] at restore
  have eq (j : Fin m) (h₁ : j ≠ 0) (h₂ : j ≠ 1) : F 0 j = F (n-2) j := by
    rw [cap.straight _ h₁ (by simpa using h₂)]
    simp [W,h₁,h₂]
  refine ⟨by simpa using cap.left,eq,?_⟩
  intro c hc
  have hw : Uniform W c := by
    intro j
    unfold W
    split
    · exact hc _
    next e => exact (eq _ (not_or.mp e).1 (not_or.mp e).2).symm.trans (hc _)
  apply h.prefix_all
  intro k hk
  have := restore c hc hw k (by unfold r; omega)
  exact (show V k = F (D.pick k) from ite_eq_left hk) ▸ this

lemma compressed (hm : 3 ≤ m) (hn : 3 ≤ n) : Stroke D.d true (F 0) (F (n-1)) := by
  obtain ⟨e,same,_⟩ := h.compress hm hn
  have low : line D.d true (0:Fin m) := by simp [line]; have := D.dmin; omega
  have a := h.headstroke hn
  constructor
  · intro i h₁ h₂
    rw [same i (fun e => h₁ (e.symm ▸ low)) (by intro w; apply h₂; rwa [w,sub_self])]
    exact a.cross i h₁ h₂
  · intro i act
    have b := a.both _ act
    refine ⟨?_,b.2⟩
    by_cases he : i=0
    · simpa [he] using e
    have pos : 0 < i.val := Fin.pos_iff_ne_zero.mpr he
    have ev := act.2.mpr rfl
    rw [Nat.even_iff] at ev
    have := D.dmax
    have := act.1
    have v := val_next (j:=i) (by omega)
    have o := val_one hm
    rw [same i he (by omega),same (i+1) (by rw [Ne,Fin.ext_iff,v,Fin.val_zero]; omega) (by rw [Ne,Fin.ext_iff,v,o]; omega)]
    exact b.1
end Route
end HamSix

end

section

namespace HamSix
open Equiv HamOdd
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {D : Cuts n m} {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B : Perm A} {L : Board a π B n m}

lemma Fits.horizontal (w : Fits D L) : Horizontal a B (D.atPoint L) := by
  intro f pass l r
  let F (i : ℕ) : Vec m := fun j => f (L.pos i j)
  have h : Route D F := by
    constructor
    · intro i hi j u v
      dsimp [F]
      rw [← L.along]
      apply pass
      · rwa [Cuts.point_iff _ _ hi]
      · rwa [L.prev,Cuts.point_iff _ _ hi]
    · intro i j x
      have h : D.atPoint L (L.pos i j) := ⟨i,j,x,rfl⟩
      have y := l _ h
      have z := r _ h
      rw [L.up] at y
      rw [L.along,L.up] at z
      exact ⟨y,z⟩
  have hs : F n = fun j => F 0 (j + L.twist) := funext fun j => congrArg f (L.seam j)
  have ht := h.tailstroke L.three
  rw [hs] at ht
  obtain ⟨top,endrow⟩ := Stroke.all L.width D.dmin D.dmax w.law
    (h.compressed L.width L.three) ht
  have unif : ∀ x, f x = F 0 0 := by
    intro x
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rcases (show i=n-1 ∨ i ≤ n-2 by omega) with rfl|e
    · exact endrow j
    exact (h.compress L.width L.three).2.2 _ top i e j
  exact fun x y => (unif x).trans (unif y).symm

namespace Cuts
lemma pre_unique {i : ℕ} {j r : Fin m} (hj : D.pre i j) (hr : D.pre i r) : j=r := by
  obtain ⟨k,hk,rfl,rfl⟩ := hj
  exact ((unique_pre hk _).mp (Or.inl hr)).symm

lemma no_stack {i : ℕ} {j : Fin m} (hm : 3 ≤ m) (h : D.mark i j) :
    ¬ D.mark i (j+1) := by
  have o : j ≠ j+1 := (three_ne hm j).1
  rcases h with h|(⟨x,y,z⟩|⟨x,y,z⟩)
  · have := pre_lt h
    rintro (e|e|e)
    · exact o (pre_unique h e)
    · omega
    · omega
  · have := val_next (j:=j) (y.trans_le D.dmax)
    rw [Nat.even_iff] at z
    rintro (e|⟨_,_,e⟩|e)
    · have := pre_lt e; omega
    · rw [Nat.even_iff] at e; omega
    · omega
  · have := val_next (j:=j) (y.trans_le D.dmax)
    rw [Nat.odd_iff] at z
    rintro (e|e|⟨_,_,e⟩)
    · have := pre_lt e; omega
    · omega
    · rw [Nat.odd_iff] at e; omega

lemma vertical_free (D : Cuts n m) (L : Board a π B n m) (x : A) (h : D.atPoint L x) :
    ¬ D.atPoint L (x+a) := by
  obtain ⟨i,j,hm,rfl⟩ := h
  rw [L.up,point_iff _ _ (Cuts.lt hm)]
  exact no_stack L.width hm

lemma neighbor {k i : ℕ} (hk : k < D.u.length) (hi : i < D.u.length)
    (e : D.u[k]+1 = D.u[i]) : i = k+1 := by
  rw [←pick_lt hk,←pick_lt hi] at e
  rcases lt_trichotomy i k with t|t|t
  · have := chain t hk.le; omega
  · subst i; omega
  by_contra ne
  have := chain (show k<k+1 by omega) hk
  have := chain (show k+1 < i by omega) hi.le
  omega

lemma last_extra {k : ℕ} (hk : k < D.u.length) (h : D.u[k]+3=n) :
    k+1 = D.u.length := by
  by_contra ne
  have := chain (D:=D) (i:=k) (j:=k+1) (by omega) hk
  rw [pick_lt hk,pick_lt (show k+1 < D.u.length by omega)] at this
  have := D.short D.u[k+1] (List.getElem_mem _)
  omega

lemma adjacent {i : ℕ} {j : Fin m} (hm : 3 ≤ m) (h : D.mark i j) :
    ¬ D.mark (i+1) j := by
  rintro g
  rcases h with ⟨k,hk,rfl,rfl⟩|⟨e,w,p⟩|⟨e,w,p⟩
  · rcases g with ⟨l,hl,eq,d⟩|⟨x,y,z⟩|⟨x,y,z⟩
    · have := neighbor hk hl eq.symm
      subst l
      have one : (1:Fin m) ≠ 0 := by rw [Ne,Fin.ext_iff,val_one hm,Fin.val_zero]; omega
      rcases D.step_level k with a|a
      · rw [a,Int.cast_add,Int.cast_one] at d; simp [one] at d
      · rw [a,Int.cast_add,Int.cast_one] at d; simp [one] at d
    · have q := last_extra hk x
      have p := D.even
      rw [← q,Nat.even_add_one] at p
      have e : D.level k = 1 ∨ D.level k = -1 := by cases d : D.sign <;> simp [level,p,d]
      rcases e with e|e
      · rw [e,Int.cast_one,val_one hm] at z; simp at z
      · have mval : ((-1:ℤ) : Fin m).val = m-1 := by
          rw [Int.cast_neg,Int.cast_one,←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,
            Nat.mod_eq_of_lt (by omega)]
        rw [e,mval] at y
        have := D.dmax; omega
    · have := D.short D.u[k] (List.getElem_mem _); omega
  · rcases g with g|g|⟨_,_,z⟩
    · have := pre_lt g; omega
    · omega
    exact (Nat.not_even_iff_odd.mpr z) p
  · have := Cuts.lt g; omega

end Cuts

lemma Fits.same_free (w : Fits D L) (x : A) (h : D.atPoint L x) : ¬D.atPoint L (B x) := by
  obtain ⟨i,j,h,rfl⟩ := h
  rw [L.along]
  have hn := L.three
  rcases (show i+1 ≤ n from Cuts.lt h).eq_or_lt with e|t
  · rw [e,L.seam,Cuts.point_iff _ _ (show 0<n by omega)]
    rcases h with h|h|⟨_,x,y⟩
    · have := Cuts.pre_lt h; omega
    · omega
    rintro (g|g|g)
    · exact w.wrap _ _ g rfl _ x y rfl
    · omega
    · omega
  rw [Cuts.point_iff _ _ t]
  exact Cuts.adjacent L.width h
end HamSix

end

section

namespace HamSix
open Equiv SimpleGraph HamOdd
variable {A Q : Type} [AddCommGroup A] {a : A} {B C : Perm A} {G : SimpleGraph A}
    {π : A → Q} {n m : ℕ} [NeZero m]

structure Frame (a : A) (B C : Perm A) (G : SimpleGraph A) : Prop where
  hit : ∀ x, B x ≠ C x ∧ B x ≠ C⁻¹ x
  graph : ∀ x y, G.Adj x y ↔ y=x+a ∨ x=y+a ∨ y=B x ∨ x=B y ∨ y=C x ∨ x=C y

lemma Frame.revB (w : Frame a B C G) : Frame a B⁻¹ C G := by
  constructor
  · intro x
    constructor
    · intro e
      have := (w.hit (C x)).2
      apply this
      exact (B.eq_symm_apply.mp e.symm).trans (C.symm_apply_apply _).symm
    · intro e
      have := (w.hit (B⁻¹ x)).1
      apply this
      exact (B.apply_symm_apply x).trans (C.eq_symm_apply.mp e).symm
  · intro x y
    rw [w.graph]
    have k (r s : A) : r = B⁻¹ s ↔ s = B r := B.eq_symm_apply.trans eq_comm
    rw [k,k]
    tauto

lemma Frame.swap (w : Frame a B C G) : Frame a C B G := by
  constructor
  · intro x
    constructor
    · exact (w.hit x).1.symm
    · intro e
      have := (w.hit (C x)).2
      apply this
      exact (B.eq_symm_apply.mp e).trans (C.symm_apply_apply x).symm
  · intro x y; rw [w.graph]; tauto

lemma Board.no_same (L : Board a π B n m) (x : A) : π (B x) ≠ π x := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.along,L.proj,L.proj]
  intro h
  rcases (show i+1≤n from hi).eq_or_lt with e|e
  · rw [e,L.same] at h
    have := L.inj _ _ (by omega) hi h
    have := L.three; omega
  have := L.inj _ _ e hi h; omega

lemma Board.no_back (L : Board a π B n m) (x : A) : B (B x) ≠ x := by
  intro h
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rcases (show i+1≤n from hi).eq_or_lt with e|e
  · rw [L.along,e,L.seam,L.along] at h
    have := L.three
    have := (L.exact (by omega) hi h).1; omega
  rw [L.along,L.along] at h
  rcases (show i+2≤n from e).eq_or_lt with t|t
  · rw [t,L.seam] at h
    have := L.three
    have := (L.exact (by omega) hi h).1; omega
  have := (L.exact t hi h).1; omega

lemma Board.no_vert (L : Board a π B n m) (x : A) : x+a+a ≠ x := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.up,L.up]
  exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm

def pair {α : Type} (b c : α) : Fin 2 → α := ![b,c]

def action (a : A) (p : Fin 2 → Perm A) : Option (Fin 2) → A → A
  | none => fun x => x+a
  | some i => p i

def Unique (a : A) (p : Fin 2 → Perm A) : Prop :=
  ∀ c d x y, s(x,action a p c x) = s(y,action a p d y) → c = d ∧ x = y

lemma initial [Fintype A] (w : Frame a B C G) (L : Board a π B n m) (R : Board a π C n m) :
    Unique a (pair B C) ∧ ∃ F : Paint G (Option (Fin 2)),
      ∀ c x, (F.factor c).Adj x (action a (pair B C) c x) := by
  let p := pair B C
  have dis (i j : Fin 2) (x : A) (h : p i x = p j x) : i=j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((w.hit x).1 h).elim
    · exact ((w.hit x).1 h.symm).elim
    · rfl
  have rev (i j : Fin 2) (x : A) : p i (p j x) ≠ x := by
    fin_cases i <;> fin_cases j
    · exact L.no_back x
    · exact fun e => (w.swap.hit x).2 (B.eq_symm_apply.mpr e)
    · exact fun e => (w.hit x).2 (C.eq_symm_apply.mpr e)
    · exact R.no_back x
  have sep (i : Fin 2) (x : A) : π (p i x) ≠ π x := by
    fin_cases i
    · exact L.no_same x
    · exact R.no_same x
  have hit (x : A) (c d : Option (Fin 2)) :
      action a p c x = action a p d x → c=d := by
    intro e
    cases c with
    | none =>
      cases d with
      | none => rfl
      | some j => exact (sep j x ((congrArg π e.symm).trans (L.col_step x))).elim
    | some i =>
      cases d with
      | none => exact (sep i x ((congrArg π e).trans (L.col_step x))).elim
      | some j => exact congrArg some (dis i j x e)
  have back (x : A) (c d : Option (Fin 2)) : action a p c (action a p d x) ≠ x := by
    cases c with
    | none =>
      cases d with
      | none => exact L.no_vert x
      | some j => exact fun e => sep j x ((L.col_step _).symm.trans (congrArg π e))
    | some i =>
      cases d with
      | none => exact fun e => sep i (x+a) ((congrArg π e).trans (L.col_step x).symm)
      | some j => exact rev i j x
  constructor
  · intro c d x y e
    rcases Sym2.eq_iff.mp e with ⟨rfl,u⟩|⟨u,v⟩
    · exact ⟨hit _ _ _ u,rfl⟩
    · exact (back x d c (by rw [v,u.symm])).elim
  have inj (c : Option (Fin 2)) : Function.Injective (action a p c) := by
    cases c with
    | none => exact fun _ _ e => add_right_cancel e
    | some i => exact (p i).injective
  apply paint_by_arcs (action a p) (fun c => Finite.surjective_of_injective (inj c)) inj hit back
  intro x y
  rw [w.graph]
  constructor
  · rintro (e|e|e|e|e|e)
    · exact ⟨none,Or.inl e.symm⟩
    · exact ⟨none,Or.inr e.symm⟩
    · exact ⟨some 0,Or.inl e.symm⟩
    · exact ⟨some 0,Or.inr e.symm⟩
    · exact ⟨some 1,Or.inl e.symm⟩
    · exact ⟨some 1,Or.inr e.symm⟩
  · rintro ⟨_|i,e⟩
    · exact e.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))
    fin_cases i
    · exact Or.inr (Or.inr (e.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (e.imp Eq.symm Eq.symm))))

end HamSix

end

section

namespace HamSix
open HamOdd HamDecomp SimpleGraph
variable {A : Type} [AddCommGroup A] {τ : A} {p : Fin 2 → Equiv.Perm A}
    {M : Fin 2 → A → Prop}

def Legal (τ : A) (p : Fin 2 → Equiv.Perm A) (M : Fin 2 → A → Prop) : Prop :=
  (∀ i x, M i x → p i x + τ = p i (x+τ)) ∧ True ∧
  (∀ i x, M i x → ¬M i (x+τ)) ∧
  (∀ i j x y z, M i x → M j y → (x=z ∨ p i x=z) →
    (y=z ∨ p j y=z) → i=j ∧ x=y)

def panel (τ : A) (p : Fin 2 → Equiv.Perm A) (i : Fin 2) (x : A) :
    Tile (A) (Option (Fin 2)) :=
  ⟨x,p i x,(fun t => t+τ) x,(fun t => t+τ) (p i x),some i,none⟩

lemma Unique.same_edge (hu : Unique τ p) (c d : Option (Fin 2)) (x y : A) :
    s(x,action τ p c x) = s(y,action τ p d y) ↔ c = d ∧ x = y := by
  exact ⟨hu _ _ _ _,fun ⟨h,e⟩ => by rw [h,e]⟩

lemma Legal.classify (leg : Legal τ p M) (hu : Unique τ p) {i : Fin 2} {x : A}
    (hm : M i x) (c : Option (Fin 2)) (u : A) :
    (panel τ p i x).touch u (action τ p c u) ↔
      (c = some i ∧ (u = x ∨ u = (fun t => t+τ) x)) ∨
      (c = none ∧ (u = x ∨ u = p i x)) := by
  rw [Tile.touch_iff]
  simp only [panel]
  have ha := hu.same_edge c (some i) u x
  have hb := hu.same_edge c (some i) u ((fun t => t+τ) x)
  have hc := hu.same_edge c none u x
  have hd := hu.same_edge c none u (p i x)
  simp only [action] at ha hb hc hd ⊢
  rw [leg.1 _ _ hm,ha,hb,hc]
  rw [← leg.1 _ _ hm,hd]
  tauto

lemma Legal.same_mark (leg : Legal τ p M) (hu : Unique τ p)
    {i j : Fin 2} {x y : A} (hi : M i x) (hj : M j y)
    (c : Option (Fin 2)) (u : A)
    (a : (panel τ p i x).touch u (action τ p c u))
    (b : (panel τ p j y).touch u (action τ p c u)) : i = j ∧ x = y := by
  rw [leg.classify hu hi] at a
  rw [leg.classify hu hj] at b
  cases c with
  | none =>
    simp only [reduceCtorEq,false_and,true_and,false_or] at a b
    exact leg.2.2.2 i j x y u hi hj (a.imp Eq.symm Eq.symm) (b.imp Eq.symm Eq.symm)
  | some t =>
    simp only [Option.some.injEq,reduceCtorEq,false_and,or_false] at a b
    obtain ⟨rfl,a⟩ := a
    obtain ⟨rfl,b⟩ := b
    refine ⟨rfl,?_⟩
    rcases a with a|a <;> rcases b with b|b
    · exact a.symm.trans b
    · exact (leg.2.2.1 _ _ hj ((a.symm.trans b) ▸ hi)).elim
    · exact (leg.2.2.1 _ _ hi ((b.symm.trans a) ▸ hj)).elim
    · exact add_right_cancel (a.symm.trans b)

lemma Legal.unique (leg : Legal τ p M) (hu : Unique τ p)
    {i j : Fin 2} {x y : A} (hi : M i x) (hj : M j y)
    (u v : A) (a : (panel τ p i x).touch u v)
    (b : (panel τ p j y).touch u v) : i = j ∧ x = y := by
  have arc : ∃ c w, s(u,v) = s(w,action τ p c w) := by
    rw [Tile.touch_iff] at a
    simp only [panel] at a
    rcases a with a|a|a|a
    · exact ⟨some i,x,a⟩
    · exact ⟨some i,(fun t => t+τ) x,by rw [leg.1 _ _ hi] at a; exact a⟩
    · exact ⟨none,x,a⟩
    · exact ⟨none,p i x,a⟩
  obtain ⟨c,w,e⟩ := arc
  apply leg.same_mark hu hi hj c w
  · rwa [Tile.touch_iff,e,← Tile.touch_iff] at a
  · rwa [Tile.touch_iff,e,← Tile.touch_iff] at b

end HamSix

end

section

namespace HamSix
open HamDecomp HamOdd SimpleGraph Equiv
variable {A : Type} [AddCommGroup A] [Fintype A] {τ : A} {p : Fin 2 → Perm A}
    {M : Fin 2 → A → Prop} {G : SimpleGraph A}
theorem switches (hu : Unique τ p) (F : Paint G (Option (Fin 2)))
    (ha : ∀ c x, (F.factor c).Adj x (action τ p c x)) (legal : Legal τ p M)
    (hh : ∀ i, Horizontal τ (p i) (M i))
    (hv : ∀ f : A → ℤ, (∀ x, (∀ i y, M i y → y ≠ x ∧ p i y ≠ x) → f x = f (x+τ)) →
      (∀ i x, M i x → f x = f (p i x)) →
      (∀ i x, M i x → f (x+τ) = f (p i x+τ)) → ∀ x y, f x = f y) :
    PermDecomp G 3 := by
  classical
  let I := {u : Fin 2 × (A) // M u.1 u.2}
  let r : I → Tile (A) (Option (Fin 2)) := fun u => panel τ p u.val.1 u.val.2
  have ready : ∀ t, (r t).painted F (r t).h (r t).v := by
    rintro ⟨⟨i,x⟩,hx⟩
    refine ⟨ha (some i) x,?_,ha none x,ha none (p i x)⟩
    change (F.factor (some i)).Adj ((fun t => t+τ) x) ((fun t => t+τ) (p i x))
    dsimp only
    rw [legal.1 i x hx]
    exact ha (some i) _
  have dis : ∀ i j x y, (r i).touch x y → (r j).touch x y → i = j := by
    rintro ⟨⟨i,z⟩,hz⟩ ⟨⟨j,w⟩,hw⟩ x y a b
    obtain ⟨e,u⟩ := legal.unique hu (i:=i) (j:=j) (x:=z) (y:=w) hz hw x y a b
    exact Subtype.ext (Prod.ext e u)
  obtain ⟨E,done,keep⟩ := flip_all F r ready dis
  have changed (i) (x) (m : M i x) :
      (panel τ p i x).painted E none (some i) := done ⟨(i,x),m⟩
  have unchanged (c : Option (Fin 2)) (x : A)
      (h : ∀ i y, M i y → ¬ ((c = some i ∧ (x = y ∨ x = (fun t => t+τ) y)) ∨
        (c = none ∧ (x = y ∨ x = p i y)))) : (E.factor c).Adj x (action τ p c x) := by
    refine ⟨(ha c x).1,(keep x (action τ p c x) ?_).trans (ha c x).2⟩
    rintro ⟨⟨i,y⟩,m⟩ ht
    exact h i y m ((legal.classify hu (i:=i) (x:=y) m c x).mp ht)
  apply E.perm (finSuccEquiv 2)
  intro c
  apply int_connected
  intro f hf
  cases c with
  | none =>
    apply hv f
    · intro x h
      apply hf
      apply unchanged none x
      intro i y m eq
      rcases eq with ⟨e,_⟩|⟨_,e|e⟩
      · cases e
      · exact (h i y m).1 e.symm
      · exact (h i y m).2 e.symm
    · exact fun i x m => hf _ _ (changed i x m).1
    · intro i x m
      exact hf _ _ (changed i x m).2.1
  | some i =>
    apply hh i f
    · intro x n h
      apply hf
      apply unchanged (some i) x
      intro j y m eq
      rcases eq with ⟨e,u⟩|⟨e,_⟩
      · obtain rfl := Option.some.inj e
        rcases u with rfl|u
        · exact n m
        · exact h ((show y=x-τ from (eq_sub_iff_add_eq.mpr u.symm)) ▸ m)
      · cases e
    · exact fun x m => hf _ _ (changed i x m).2.2.1
    · exact fun x m => hf _ _ (changed i x m).2.2.2

end HamSix

end

section

namespace HamSix
def TransGoal : Prop :=
  ∀ {A Q : Type} [AddCommGroup A] [AddCommGroup Q] [Fintype A] [Fintype Q]
    {m n : ℕ} [NeZero m] (a b o : A) (π : A →+ Q)
    (_hk : π.ker = AddSubgroup.zmultiples a) (_hs : Function.Surjective π)
    (_hm : m = addOrderOf a) (_hn : n = Fintype.card Q)
    (_hm3 : 3 ≤ m) (_hn3 : 3 ≤ n)
    (_hg : AddSubgroup.closure ({a,b} : Set A) = ⊤) (_hb : AddSubgroup.zmultiples b ≠ ⊤),
    ∃ L : Board a π (Equiv.addRight b) n m,
      (∀ i j, L.pos i j = o + i • b + j.val • a) ∧
      (∀ i, L.col i = π o + i • π b) ∧
      (∀ r : Fin m, r ∈ AddSubgroup.zmultiples L.twist ↔
        Fintype.card A / addOrderOf b ∣ r.val)
end HamSix

end

section

namespace HamSix
open Equiv
variable {A Q : Type} [AddCommGroup A] {a : A} {π : A → Q} {B C : Perm A}
    {G : SimpleGraph A} {n m : ℕ} [NeZero m]

lemma single_hit {P : Perm A} {M : A → Prop} (h : ∀ x, M x → ¬M (P x))
    {x y z : A} (u : M x) (v : M y) (s : x=z ∨ P x=z) (t : y=z ∨ P y=z) : x=y := by
  rcases s with rfl|rfl <;> rcases t with e|e
  · exact e.symm
  · exact (h y v (e.symm ▸ u)).elim
  · exact (h x u (e ▸ v)).elim
  exact (P.injective e).symm

lemma at_hit {P : Perm A} {L : Board a π P n m} {D : Cuts n m} {x z : A}
    (u : D.atPoint L x) (s : x=z ∨ P x=z) : D.hit L z := by
  rw [Cuts.hit_iff]
  rcases s with rfl|rfl
  · exact Or.inl u
  exact Or.inr (by simpa using u)

lemma Fits.legal {D E : Cuts n m} {L : Board a π B n m} {R : Board a π C n m}
    (fl : Fits D L) (fr : Fits E R) (apart : Apart D E L R) :
    Legal a (pair B C) (pair (D.atPoint L) (E.atPoint R)) := by
  refine ⟨?_,trivial,?_,?_⟩
  · intro i x _
    fin_cases i
    · exact (L.comm x).symm
    · exact (R.comm x).symm
  · intro i x
    fin_cases i
    · exact D.vertical_free L x
    · exact E.vertical_free R x
  intro i j x y z u v s t
  fin_cases i <;> fin_cases j
  · exact ⟨rfl,single_hit fl.same_free u v s t⟩
  · exact (apart z (at_hit u s) (at_hit v t)).elim
  · exact (apart z (at_hit v t) (at_hit u s)).elim
  exact ⟨rfl,single_hit fr.same_free u v s t⟩

theorem solve_tree (h : TreeGoal) {n m : ℕ} [NeZero m] {A Q : Type}
    [AddCommGroup A] [Fintype A] [Fintype Q] {a : A} {π : A → Q} {B C : Perm A}
    {G : SimpleGraph A} (w : Frame a B C G) (D E : Cuts n m) (L : Board a π B n m)
    (R : Board a π C n m) (cnt : n = Fintype.card Q) (sz : n = D.u.length + E.u.length + 5)
    (fl : Fits D L) (fr : Fits E R) (meet : SparseMeet L R) (link : Linked D E L R)
    (apart : Apart D E L R) : HamDecomp.PermDecomp G 3 := by
  obtain ⟨un,F,hf⟩ := initial w L R
  have hv := h D E L R cnt sz fl fr meet link apart fl.same_free fr.same_free
  apply switches un F hf (fl.legal fr apart)
  · intro i
    fin_cases i
    · exact fl.horizontal
    · exact fr.horizontal
  intro f keep lo hi
  apply hv f _ (lo 0) (hi 0) (lo 1) (hi 1)
  intro x u v s t
  apply keep
  intro i y hy
  fin_cases i
  · exact ⟨fun e => u (e ▸ (show D.atPoint L y from hy)), fun e => v (by
      rw [←show B y=x from e]; simpa using (show D.atPoint L y from hy))⟩
  exact ⟨fun e => s (e ▸ (show E.atPoint R y from hy)), fun e => t (by
      rw [←show C y=x from e]; simpa using (show E.atPoint R y from hy))⟩
end HamSix

end
