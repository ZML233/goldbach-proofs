import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Reduction

/- The two regularity checks can be separated from the two connectivity
   arguments. Every edge has one start and one original direction. -/

namespace EvenLift
open Finset Equiv SimpleGraph HamDecomp
noncomputable section
open Classical

variable {A C : Type}

structure Arcs (G : SimpleGraph A) (d : C → Perm A) : Prop where
  uniq : ∀ x c t, d c x = d t x → c = t
  back : ∀ x c t, d c (d t x) ≠ x
  cover : ∀ x y, G.Adj x y ↔ ∃ c, d c x = y ∨ d c y = x

namespace Arcs
variable {G : SimpleGraph A} {d : C → Perm A} (h : Arcs G d)

def toPt (d : C → Perm A) (x : A) : C × Bool → A
  | (c,true) => d c x
  | (c,false) => (d c)⁻¹ x

def shade (d : C → Perm A) (s : C → A → C) (x : A) : C × Bool → C
  | (c,true) => s c x
  | (c,false) => s c ((d c)⁻¹ x)

include h
lemma distinct (x : A) : Function.Injective (toPt d x) := by
  rintro ⟨c,_|_⟩ ⟨t,_|_⟩ eq <;> simp only [toPt] at eq
  · have e : d c ((d c)⁻¹ x) = d t ((d c)⁻¹ x) := by
      calc
        _ = x := by simp
        _ = _ := by rw [eq]; simp
    rw [h.uniq _ _ _ e]
  · exact (h.back x c t (by rw [← eq]; simp)).elim
  · exact (h.back x t c (by rw [eq]; simp)).elim
  · rw [h.uniq _ _ _ eq]

lemma factor [DecidableEq C] [Fintype A] [Nonempty A] [Fintype C] {k : ℕ} (size : Fintype.card C = k)
    (s : C → A → C)
    (two : ∀ i x, (∑ e, if shade d s x e = i then (1 : ℕ) else 0) = 2)
    (connected : ∀ i (f : A → ℤ), (∀ c x, s c x = i → f x = f (d c x)) → ∀ x y, f x = f y) :
    PermDecomp G k := by
  let rel (i : C) (x y : A) := ∃ c, (d c x = y ∧ s c x = i) ∨ (d c y = x ∧ s c y = i)
  let F (i : C) : SimpleGraph A :=
    { Adj := rel i
      symm := ⟨by rintro x y ⟨c,hc⟩; exact ⟨c,hc.symm⟩⟩
      loopless := ⟨by
        rintro x ⟨c,hc⟩
        exact ((h.cover x x).mpr ⟨c,hc.imp And.left And.left⟩).ne rfl⟩ }
  have spec (i : C) (x y : A) :
      (F i).Adj x y ↔ ∃ e, shade d s x e = i ∧ toPt d x e = y := by
    constructor
    · rintro ⟨c,⟨rfl,hi⟩|⟨he,hi⟩⟩
      · exact ⟨(c,true),hi,rfl⟩
      · subst x
        exact ⟨(c,false),by simpa [shade] using hi,by simp [toPt]⟩
    · rintro ⟨⟨c,_|_⟩,hi,rfl⟩
      · exact ⟨c,.inr ⟨Equiv.apply_symm_apply _ _,hi⟩⟩
      · exact ⟨c,.inl ⟨rfl,hi⟩⟩
  let e : Fin k ≃ C := (Fintype.equivFinOfCardEq size).symm
  refine factorDecomp (fun i => F (e i)) ?_ ?_ ?_ ?_
  · intro i
    apply HamOdd.int_connected
    intro f hf
    exact connected (e i) f fun c x eq => hf _ _ ⟨c,.inl ⟨rfl,eq⟩⟩
  · intro i x
    let T := univ.filter fun a => shade d s x a = e i
    have ct : T.card = 2 := by simpa [sum_boole,T] using two (e i) x
    obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp ct
    refine ⟨toPt d x a, toPt d x b, (h.distinct x).ne ne,?_⟩
    intro y
    change (F (e i)).Adj x y ↔ _
    rw [spec]
    have mem (u) : shade d s x u = e i ↔ u = a ∨ u = b := by
      have he : shade d s x u = e i ↔ u ∈ T := by simp [T]
      rw [he,ab]
      simp
    simp_rw [mem]
    grind
  · intro x y
    rw [h.cover]
    constructor
    · rintro ⟨c,hc|hc⟩
      · exact ⟨e.symm (s c x),c,.inl ⟨hc,(e.apply_symm_apply _).symm⟩⟩
      · exact ⟨e.symm (s c y),c,.inr ⟨hc,(e.apply_symm_apply _).symm⟩⟩
    · rintro ⟨i,c,hc⟩
      exact ⟨c,hc.imp And.left And.left⟩
  · intro i j ne x y hi hj
    obtain ⟨a,ma,ea⟩ := (spec _ _ _).mp hi
    obtain ⟨b,mb,eb⟩ := (spec _ _ _).mp hj
    obtain rfl := h.distinct x (ea.trans eb.symm)
    exact ne (e.injective (ma.symm.trans mb))
end Arcs

variable {I : Type}

def dirs (v : Perm A) (r : I → Perm A) : Option I → Perm A
  | none => v
  | some i => r i

def flag (p : Prop) : ℕ := if p then 1 else 0

structure Trade (v : Perm A) (r : I → Perm A) where
  cut : I → A → Prop
  take : I → A → Prop
  disj : ∀ i j x, take i x → take j x → i = j
  balance : ∀ i x, flag (cut i x) + flag (cut i ((r i)⁻¹ x)) =
    flag (take i x) + flag (take i (v⁻¹ x))

namespace Trade
variable {v : Perm A} {r : I → Perm A} (D : Trade v r)

def paint : Option I → A → Option I
  | some i,x => if D.cut i x then none else some i
  | none,x => if h : ∃ i, D.take i x then some h.choose else none

lemma vertical (i : I) (x : A) : D.paint none x = some i ↔ D.take i x := by
  rw [paint]
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, D.disj _ i x h.choose_spec⟩
  next h => exact iff_of_false (by simp) (fun m => h ⟨i,m⟩)

lemma flat (x : A) : D.paint none x = none ↔ ∀ i, ¬ D.take i x := by
  simp [paint,and_comm]

lemma side (i j : I) (x : A) : D.paint (some j) x = some i ↔ j = i ∧ ¬D.cut j x := by
  simp [paint,and_comm]

lemma count [Fintype I] (i : I) (x : A) :
    (∑ e, if Arcs.shade (dirs v r) D.paint x e = some i then (1 : ℕ) else 0) = 2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_bool,Arcs.shade,dirs,D.vertical,D.side]
  rw [sum_eq_single i]
  · have h := D.balance i x
    simp only [flag] at h
    simp only [true_and]
    split_ifs at * <;> omega
  · intro j _ ne
    simp [ne]
  · simp

lemma counts [Fintype I] (i : Option I) (x : A) :
    (∑ e, if Arcs.shade (dirs v r) D.paint x e = i then (1 : ℕ) else 0) = 2 := by
  cases i with
  | some i => exact D.count i x
  | none =>
    let cnt (i : Option I) := ∑ e, if Arcs.shade (dirs v r) D.paint x e = i then (1 : ℕ) else 0
    have sides : ∑ i, cnt (some i) = Fintype.card I * 2 := by
      rw [show (fun i => cnt (some i)) = fun _ => 2 from funext fun i => D.count i x]
      simp
    have total : ∑ i, cnt i = (Fintype.card I + 1) * 2 := by
      unfold cnt
      rw [sum_comm]
      simp [Fintype.card_option]
    rw [Fintype.sum_option,sides] at total
    change cnt none = _
    omega

def HConn (i : I) :=
  ∀ f : A → ℤ, (∀ x, ¬ D.cut i x → f x = f (r i x)) →
    (∀ x, D.take i x → f x = f (v x)) → ∀ x y, f x = f y

def VConn :=
  ∀ f : A → ℤ, (∀ x, (∀ i, ¬ D.take i x) → f x = f (v x)) →
    (∀ i x, D.cut i x → f x = f (r i x)) → ∀ x y, f x = f y

theorem finish [Fintype A] [Nonempty A] [Fintype I] {G : SimpleGraph A}
    (h : Arcs G (dirs v r)) (hor : ∀ i, D.HConn i) (vert : D.VConn) :
    PermDecomp G (Fintype.card I + 1) := by
  apply h.factor Fintype.card_option D.paint D.counts
  rintro (_|i) f hf
  · exact vert f (fun x h => hf none x ((D.flat x).mpr h))
      (fun j x h => hf (some j) x (by simp [paint,h]))
  · exact hor i f (fun x h => hf (some i) x (by simp [paint,h]))
      (fun x h => hf none x ((D.vertical i x).mpr h))

end Trade
end

theorem ofLift {A Q I : Type} [AddCommGroup A] [AddCommGroup Q] [Fintype Q]
    {G : SimpleGraph A} {a : A} {φ : A →+ Q} {p : I → Perm Q} {q : I → Perm A}
    (size : 3 ≤ Fintype.card Q) (ha : 3 ≤ addOrderOf a)
    (hk : φ.ker = AddSubgroup.zmultiples a)
    (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (proj : ∀ i x, φ (q i x) = p i (φ x))
    (diff : ∀ i j, i ≠ j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x)
    (edges : ∀ x y, G.Adj x y ↔ (y=x+a ∨ x=y+a) ∨ ∃ i, q i x=y ∨ q i y=x) :
    Arcs G (dirs (Equiv.addRight a) q) := by
  have zero : φ a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact AddSubgroup.mem_zmultiples _)
  have moving (i) (y) : p i y ≠ y := by
    simpa using HamOdd.Place.power_ne (hp i) (k:=1) (by omega) (by omega) y
  constructor
  · rintro x (_|i) (_|j) he
    · rfl
    · have h := congrArg φ he
      change φ (x+a) = φ (q j x) at h
      rw [map_add,zero,add_zero,proj] at h
      exact (moving j _ h.symm).elim
    · have h := congrArg φ he
      change φ (q i x) = φ (x+a) at h
      rw [map_add,zero,add_zero,proj] at h
      exact (moving i _ h).elim
    · by_cases e : i=j
      · rw [e]
      have h := congrArg φ he
      change φ (q i x) = φ (q j x) at h
      rw [proj,proj] at h
      exact ((diff _ _ e _).1 h.symm).elim
  · rintro x (_|i) (_|j) he
    · change x+a+a = x at he
      have h : 2 • a = 0 := by
        rw [two_nsmul]
        exact add_left_cancel (show x+(a+a) = x+0 by rw [← add_assoc,he,add_zero])
      have := Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_of_nsmul_eq_zero h)
      omega
    · have h := congrArg φ he
      change φ (q j x + a) = φ x at h
      rw [map_add,zero,add_zero,proj] at h
      exact moving _ _ h
    · have h := congrArg φ he
      change φ (q i (x+a)) = φ x at h
      rw [proj,map_add,zero,add_zero] at h
      exact moving _ _ h
    · have h := congrArg φ he
      change φ (q i (q j x)) = φ x at h
      rw [proj,proj] at h
      have e : p j (φ x) = (p i)⁻¹ (φ x) := (p i).injective (by rw [h]; simp)
      by_cases id : i=j
      · subst j
        exact HamOdd.forward_ne_back (hp i) size _ e
      exact (diff i j id _).2 e
  · intro x y
    rw [edges]
    constructor
    · rintro ((e|e)|⟨i,hi⟩)
      · exact ⟨none,.inl e.symm⟩
      · exact ⟨none,.inr e.symm⟩
      · exact ⟨some i,hi⟩
    · rintro ⟨_|i,h⟩
      · exact .inl (h.imp Eq.symm Eq.symm)
      · exact .inr ⟨i,h⟩

end EvenLift
