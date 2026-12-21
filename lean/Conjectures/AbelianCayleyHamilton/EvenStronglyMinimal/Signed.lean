import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Patch

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Net
open HamOdd.Thin Classical

variable {Q : Type} {P : Perm Q} {U : Finset Q} {R : Q → Q → Prop}
  {cap : Q → Prop} {x y : Q}

noncomputable def sign (cap : Q → Prop) (e : Q) (v : ℚ) := if cap e then v else -v

def obstruction (P : Perm Q) (U : Finset Q) (R : Q → Q → Prop) (cap : Q → Prop) :=
  ∀ f : Q → ℚ, (∀ z, f z ≠ 0) → (∀ e ∈ U, f e = sign cap e (f (P e))) →
    (∀ a b, R a b → f a = - f b) → False

def insertLink (R : Q → Q → Prop) (x y : Q) (a b : Q) := R a b ∨ a=x ∧ b=y

lemma sign_mul (cap : Q → Prop) (e : Q) (c v : ℚ) :
    sign cap e (c*v) = c * sign cap e v := by
  unfold sign; split <;> simp

/- Removing one equation of an inconsistent signed system to make
   it consistent cannot disconnect the underlying graph. Otherwise
   one can rescale one side to restore the deleted equation. -/
lemma connected_erase [DecidableEq Q] (st : Stable P U R) (rig : obstruction P U R cap)
    (e : Q) (f : Q → ℚ) (nz : ∀ z, f z ≠ 0)
    (keep : ∀ t ∈ U.erase e, f t = sign cap t (f (P t)))
    (more : ∀ a b, R a b → f a = -f b) :
    Stable P (U.erase e) R := by
  intro u hu hr
  by_cases h : u e = u (P e)
  · refine st u ?_ hr
    intro t ht
    by_cases a : t=e
    · exact a ▸ h
    exact hu t (mem_erase.mpr ⟨a,ht⟩)
  let c (q : Q) := if u q = u e then sign cap e (f (P e)) else f e
  have cs (q b) (eq : u q = u b) : c q = c b := by simp only [c,eq]
  have ne (q) : c q ≠ 0 := by
    unfold c sign
    split_ifs <;> simp [nz]
  exfalso
  refine rig (fun q => c q * f q) (fun q => mul_ne_zero (ne q) (nz q)) ?_ ?_
  · intro t ht
    rw [sign_mul]
    by_cases s : t=e
    · subst t
      simp only [c,if_true,ite_eq_right (Ne.symm h),mul_comm]
    have ht' := mem_erase.mpr ⟨s,ht⟩
    rw [cs t _ (hu _ ht'),keep _ ht']
  intro a b hab
  rw [cs a _ (hr _ _ hab),more _ _ hab,mul_neg]

lemma proportional (st : Stable P U R) (cap : Q → Prop)
    (f g : Q → ℚ) (hg : ∀ z, g z ≠ 0)
    (fr : ∀ a b, R a b → f a = -f b) (gr : ∀ a b, R a b → g a = -g b)
    (u : ∀ e ∈ U, f e = sign cap e (f (P e)))
    (v : ∀ e ∈ U, g e = sign cap e (g (P e))) (x : Q) :
    ∃ c : ℚ, ∀ q, f q = c * g q := by
  let c := f x / g x
  let L (q) := f q = c * g q
  have eq (q) (hq : q ∈ U) : L q ↔ L (P q) := by
    unfold L
    rw [u q hq,v q hq,←sign_mul]
    unfold sign; split <;> simp
  have rr (a b) (hab : R a b) : L a ↔ L b := by
    unfold L; rw [fr _ _ hab,gr _ _ hab,mul_neg,neg_inj]
  have l : L x := (div_mul_cancel₀ _ (hg x)).symm
  refine ⟨c,fun q => ?_⟩
  have h := st (fun t => if L t then 1 else 0)
    (by intro t ht; simp only [eq t ht]) (by intro a b hab; simp only [rr _ _ hab]) q x
  simpa [l] using h

/- If the tree exchange picked a bad edge we use the other
   incident edge. After the first deletion y is a leaf. -/
lemma signed_drop [DecidableEq Q] (st : Stable P U R) (rig : obstruction P U R cap)
    (hne : x ≠ y) (free : ∀ a b, R a b → a ≠ y ∧ b ≠ y) :
    ∃ e ∈ U, (e=y ∨ P e=y) ∧
      Stable P (U.erase e) (insertLink R x y) ∧
      obstruction P (U.erase e) (insertLink R x y) cap := by
  obtain ⟨e,he,ey,hc⟩ := drop st hne free
  by_cases r : obstruction P (U.erase e) (insertLink R x y) cap
  · exact ⟨e,he,ey,hc,r⟩
  unfold obstruction at r
  push Not at r
  obtain ⟨f,nz,keep,more,_⟩ := r
  have old := connected_erase st rig e f nz keep (fun a b h => more a b (.inl h))
  obtain ⟨d,hd,dy,common⟩ := drop old hne free
  have de := (mem_erase.mp hd).1
  have sub : (U.erase e).erase d ⊆ U.erase d := by
    rw [erase_right_comm]
    exact erase_subset _ _
  refine ⟨d,mem_of_mem_erase hd,dy,fun u hu hr => common u (fun t ht => hu t (sub ht)) hr,?_⟩
  intro g gn gp gr
  obtain ⟨c,hc'⟩ := proportional common cap f g gn more gr
    (fun t ht => keep t (mem_of_mem_erase ht)) (fun t ht => gp t (sub ht)) x
  apply rig f nz _ (fun a b h => more _ _ (.inl h))
  intro t ht
  by_cases te : t=e
  · subst t
    rw [hc' e,gp e (mem_erase.mpr ⟨Ne.symm de,he⟩),hc' (P e),sign_mul]
  exact keep _ (mem_erase.mpr ⟨te,ht⟩)

structure Good (P : Perm Q) (U : Finset Q) (R : Q → Q → Prop) (cap : Q → Prop)
    (cycle : Prop) : Prop where
  conn : Stable P U R
  signed : cycle → obstruction P U R cap

namespace Good
variable {cycle : Prop} (H : Good P U R cap cycle)
include H

lemma dropOne [DecidableEq Q] (hne : x ≠ y) (free : ∀ a b, R a b → a ≠ y ∧ b ≠ y) :
    ∃ e ∈ U, (e=y ∨ P e=y) ∧ Good P (U.erase e) (insertLink R x y) cap cycle := by
  by_cases c : cycle
  · obtain ⟨e,he,ey,h,g⟩ := signed_drop H.conn (H.signed c) hne free
    exact ⟨e,he,ey,h,fun _ => g⟩
  obtain ⟨e,he,ey,h⟩ := drop H.conn hne free
  exact ⟨e,he,ey,h,fun h => (c h).elim⟩

lemma change {R' : Q → Q → Prop} (sub : ∀ a b, R a b → R' a b) : Good P U R' cap cycle :=
  ⟨fun f h g => H.conn f h (fun a b t => g a b (sub a b t)),
    fun c f hn h g => H.signed c f hn h (fun a b t => g a b (sub a b t))⟩
end Good

lemma full [Fintype Q] (hp : P.IsCycleOn Set.univ) (q : Q)
    (flip : ∀ x, cap x ↔ x=q ∧ Even (Fintype.card Q)) :
    Good P univ R cap True := by
  classical
  have orig := start P hp q R
  refine ⟨fun f h r => orig f (fun e _ => h e (mem_univ _)) r,?_⟩
  intro _ f nf h _
  let n := Fintype.card Q
  have pos : 0 < n := Fintype.card_pos_iff.mpr ⟨q⟩
  have step (x) (ne : x≠q) : f (P x) = -f x := by
    have e := h x (mem_univ x)
    simp [sign,flip,ne] at e
    rw [e,neg_neg]
  have seq (k : ℕ) (hk : k<n) : f ((P^(k+1)) q) = (-1:ℚ)^k * f (P q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' P (k+1),Perm.mul_apply,step _ (HamOdd.Place.power_ne hp (by omega) hk q),
        ih (by omega),pow_succ]
      ring
  have eq := seq (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,HamOdd.pow_size hp] at eq
  have e := h q (mem_univ q)
  rw [sign] at e
  apply nf q
  rcases Nat.even_or_odd n with even|odd
  · have hodd : Odd (n-1) := by rw [Nat.even_iff] at even; rw [Nat.odd_iff]; omega
    rw [hodd.neg_one_pow] at eq
    rw [ite_eq_left ((flip q).mpr ⟨rfl,even⟩)] at e
    linarith
  have he : Even (n-1) := by rw [Nat.odd_iff] at odd; rw [Nat.even_iff]; omega
  rw [he.neg_one_pow] at eq
  rw [ite_eq_right (fun h => Nat.not_even_iff_odd.mpr odd ((flip q).mp h).2)] at e
  linarith

end Net

end EvenLift
