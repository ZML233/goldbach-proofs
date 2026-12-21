import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Weave

namespace EvenLift
open scoped Fin.CommRing
open Equiv Finset
open HamOdd (place)
variable {A Q : Type} {v r : Perm A} {p : Perm Q} {π : A → Q} {w : ℕ} [NeZero w]

lemma follows {U V : Type} (T : U → V) {s : Perm U} {d : Perm V}
    (eq : ∀ x, T (s x) = d (T x)) (n : ℕ) (x) : T ((s^n) x) = (d^n) (T x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ' d,Perm.mul_apply,Perm.mul_apply,eq,ih]

lemma iter {U V : Type} (T : U → V) {s : Perm U}
    (eq : ∀ x, T (s x) = T x) (n : ℕ) (x) : T ((s^n) x) = T x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,eq,ih]

lemma increment {U V : Type} [AddMonoid V] [One V] (T : U → V) {s : Perm U}
    (eq : ∀ x, T (s x) = T x + 1) (n : ℕ) (x) : T ((s^n) x) = T x + n • (1 : V) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Perm.mul_apply,eq,ih,succ_nsmul,add_assoc]

def spin (v : Perm A) (w : ℕ) (x : A) (j : Fin w) := (v ^ j.val) x

structure Fibres (v : Perm A) (π : A → Q) (w : ℕ) [NeZero w] : Prop where
  same : ∀ x, π (v x) = π x
  cover : Function.Surjective π
  period : ∀ x (n : ℕ), (v ^ n) x = x ↔ w ∣ n
  reach : ∀ x y, π x = π y → v.SameCycle x y

namespace Fibres
variable (F : Fibres v π w)
include F

lemma up (x : A) (j : Fin w) : v (spin v w x j) = spin v w x (j+1) := by
  have eq : v (spin v w x j) = (v^(j.val+1)) x := by rw [pow_succ']; rfl
  rw [eq,spin,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  rcases (show j.val+1 = w ∨ j.val+1 < w by omega) with h|h
  · rw [h,Nat.mod_self,(F.period _ w).mpr (dvd_refl _),pow_zero]; rfl
  rw [Nat.mod_eq_of_lt h]

lemma proj (x : A) (j : Fin w) : π (spin v w x j) = π x :=
  iter π F.same _ _

lemma inj (x : A) : Function.Injective (spin v w x) := by
  have le (i j : Fin w) (h : spin v w x i = spin v w x j) : i.val ≤ j.val := by
    by_contra! lt
    have hp : (v ^ (i.val - j.val)) (spin v w x j) = spin v w x j := by
      rw [spin,← Perm.mul_apply,← pow_add,Nat.sub_add_cancel lt.le]
      exact h
    have := Nat.le_of_dvd (by omega : 0 < i.val-j.val) ((F.period _ _).mp hp)
    omega
  intro i j e
  exact Fin.ext (le_antisymm (le i j e) (le j i e.symm))

lemma nth (x : A) (n : ℕ) : (v^n) x = spin v w x n := by
  induction n with
  | zero => simp [spin]
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,F.up,Nat.cast_add,Nat.cast_one]

lemma add (x : A) (i j : Fin w) :
    spin v w (spin v w x i) j = spin v w x (i+j) := by
  rw [spin,spin,← Perm.mul_apply,← pow_add,F.nth,Nat.cast_add]
  congr 1
  simp [add_comm]

lemma move [Finite A] (x y : A) (h : π x = π y) : ∃ j, spin v w x j = y := by
  obtain ⟨n,rfl⟩ := (F.reach x y h).exists_nat_pow_eq
  exact ⟨n,(F.nth x n).symm⟩

lemma descend [Finite A] (g : A → ℤ) (h : ∀ x, g x = g (v x)) :
    ∀ x y, π x = π y → g x = g y := by
  intro x y he
  obtain ⟨n,rfl⟩ := (F.reach _ _ he).exists_nat_pow_eq
  exact (iter g (fun u => (h u).symm) n x).symm
end Fibres

theorem fibresOfGen [AddCommGroup A] [AddCommGroup Q] (a : A) (φ : A →+ Q)
    (hs : Function.Surjective φ) (ker : φ.ker = AddSubgroup.zmultiples a)
    (hw : addOrderOf a = w) : Fibres (Equiv.addRight a) φ w := by
  have ha : φ a = 0 := AddMonoidHom.mem_ker.mp (by rw [ker]; exact AddSubgroup.mem_zmultiples _)
  refine ⟨by intro x; change φ (x+a) = _; rw [map_add,ha,add_zero],hs,?_,?_⟩
  · intro x n
    have step : (Equiv.addRight a ^ n) x = x + n • a := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Perm.mul_apply,ih,succ_nsmul,←add_assoc]
        rfl
    rw [step,add_eq_left,← addOrderOf_dvd_iff_nsmul_eq_zero,hw]
  · intro x y e
    have hy : y - x ∈ φ.ker := by rw [AddMonoidHom.mem_ker,map_sub,e,sub_self]
    rw [ker,AddSubgroup.zmultiples_eq_closure] at hy
    have hc := HamDecomp.additive_cycle (Equiv.addRight a) a
      (fun z => (Perm.SameCycle.refl _ z).apply_right) hy x
    rwa [add_sub_cancel] at hc

structure Bands (v r : Perm A) (w : ℕ) where
  t : ℕ
  large : 3 ≤ t
  divides : t ∣ w
  label : A → Fin t
  rotates : letI : NeZero t := ⟨by omega⟩; ∀ x, label (v x) = label x + 1
  same : ∀ x y, label x = label y ↔ r.SameCycle x y

namespace Orbit
variable [Fintype A] [Fintype Q] [Nonempty A]

abbrev Space (r : Perm A) := Quotient (Perm.SameCycle.setoid r)
abbrev point (r : Perm A) (x : A) : Space r := Quotient.mk _ x

lemma eq (x y : A) : point r x = point r y ↔ r.SameCycle x y := Quotient.eq

lemma good (hc : ∀ x, r (v x) = v (r x)) (x y) (h : r.SameCycle x y) :
    r.SameCycle (v x) (v y) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  rw [follows (⇑v) (fun t => (hc t).symm)]
  exact (Perm.SameCycle.refl _ _).pow_right

def turn (hc : ∀ x, r (v x) = v (r x)) : Perm (Space r) :=
  let inv : ∀ x, r (v⁻¹ x) = v⁻¹ (r x) := fun x => v.injective (by rw [← hc]; simp)
  { toFun := Quotient.map v (good hc)
    invFun := Quotient.map (⇑(v⁻¹)) (good inv)
    left_inv := by intro a; induction a using Quotient.inductionOn; simp only [Quotient.map_mk]; simp
    right_inv := by intro a; induction a using Quotient.inductionOn; simp only [Quotient.map_mk]; simp }

lemma turn_point (hc : ∀ x, r (v x) = v (r x)) (x) :
    point r (v x) = turn hc (point r x) := rfl

theorem make (F : Fibres v π w) (hp : p.IsCycleOn Set.univ)
    (pr : ∀ x, π (r x) = p (π x)) (hc : ∀ x, r (v x) = v (r x))
    (sep : ∀ x, ¬ r.SameCycle x (v (v x))) : Nonempty (Bands v r w) := by
  classical
  let _ : Fintype (Space r) := Fintype.ofFinite _
  let x := Classical.arbitrary A
  let z := point r x
  let T := turn hc
  let t := Fintype.card (Space r)
  have tp : 0 < t := Fintype.card_pos_iff.mpr ⟨z⟩
  have _ : NeZero t := ⟨tp.ne'⟩
  have cyclic : T.IsCycleOn Set.univ := by
    apply HamDecomp.all_cycle T z
    intro u
    induction u using Quotient.inductionOn with
    | _ y =>
      let n := place p (π x) (π y)
      have proj : π ((r^n) x) = π y := (follows π pr _ _).trans (HamOdd.pow_place hp _ _)
      obtain ⟨m,h⟩ := (F.reach _ _ proj).exists_nat_pow_eq
      have hz : point r ((r^n) x) = z := ((eq _ _).mpr (Perm.SameCycle.refl r x).pow_right).symm
      have hmy := follows (point r) (turn_point hc) m ((r^n) x)
      rw [h,hz] at hmy
      change T.SameCycle z (point r y)
      rw [hmy]
      exact (Perm.SameCycle.refl _ _).pow_right
  let L (y) : Fin t := ⟨place T z (point r y),HamOdd.place_lt cyclic _ _⟩
  have label (y u) : L y = L u ↔ r.SameCycle y u := by
    rw [← eq]
    exact ⟨fun e => HamOdd.place_injective cyclic z (congrArg Fin.val e),fun h => by simp [L,h]⟩
  have next (y) : L (v y) = L y + 1 := by
    have e (u) : L u = (place T z (point r u) : Fin t) := by
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (HamOdd.place_lt cyclic _ _)]
    rw [e,e,turn_point hc]
    rcases HamOdd.rank_succ cyclic z (point r y) with ok|⟨last,top⟩
    · rw [ok,Nat.cast_add,Nat.cast_one]
    · rw [top,HamOdd.place_self cyclic,← Nat.cast_add_one,last]
      change ((0:ℕ) : Fin t) = ((t:ℕ) : Fin t)
      simp
  have div : t ∣ w := by
    have he := increment L next w x
    rw [(F.period x w).mpr (dvd_refl w),nsmul_one,eq_comm,add_eq_left] at he
    exact Fin.natCast_eq_zero.mp he
  have big : 3 ≤ t := by
    by_contra! lt
    have two : t ∣ 2 := by rcases (show t=1 ∨ t=2 by omega) with h|h <;> rw [h] <;> decide
    apply sep x
    apply (label _ _).mp
    rw [next,next,add_assoc,one_add_one_eq_two]
    have ez : (2 : Fin t) = 0 := by exact_mod_cast (Fin.natCast_eq_zero.mpr two : ((2:ℕ):Fin t)=0)
    rw [ez,add_zero]
  exact ⟨⟨t,big,div,L,next,label⟩⟩
end Orbit

namespace Bands
variable (B : Bands v r w)

lemma right (x : A) : B.label (r x) = B.label x :=
  (B.same _ _).mpr (Perm.SameCycle.refl _ _).apply_left

lemma origin (x y : A) (he : B.label x = B.label y) [Finite A]
    (g : A → ℤ) (h : ∀ a, g a = g (r a)) : g x = g y := by
  obtain ⟨n,rfl⟩ := ((B.same _ _).mp he).exists_nat_pow_eq
  exact (iter g (fun a => (h a).symm) n x).symm

lemma order (x : A) (n : ℕ) : B.label ((v^n) x) = B.label x ↔ B.t ∣ n := by
  haveI : NeZero B.t := ⟨by have := B.large; omega⟩
  rw [increment B.label B.rotates,nsmul_one,add_eq_left,Fin.natCast_eq_zero]

lemma even_dist (ht : Even B.t) (x y : A) (z : Fin w)
    (e : B.label x = B.label y) (a : spin v w x z = y) : Even z.val := by
  subst y
  exact Even.trans_dvd ht ((B.order _ _).mp e.symm)

end Bands

lemma separateBy [Fintype A] (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (η : A → ZMod ℓ) (hz : ∀ x, η (v x) = η x + 1)
    (he : ∀ x, η (r x) = η x) : ∀ x, ¬ r.SameCycle x (v (v x)) := by
  intro x h
  obtain ⟨n,eq⟩ := h.exists_nat_pow_eq
  have e := iter η he n x
  rw [eq,hz,hz,add_assoc,add_eq_left,one_add_one_eq_two] at e
  have d : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using e)
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  omega
end EvenLift
