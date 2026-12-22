import Mathlib

/- Count retreat windows by a translating recurrence. -/

section
namespace Retreat
variable {k : ℕ}
abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def tick (tab : Tab k) (z : Z k) :=
  (tab z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def peaks (z : ℕ → Z k) :=
  ∀ B : ℕ, ∃ i j l : ℕ, B ≤ i ∧ i < j ∧ j < l ∧
    max (z i).2.1 (z l).2.1 + (B : ℤ) < (z j).2.1
def pos (z : ℕ → Z k) (s : ℤ) (t : ℕ) := s * (z t).2.1
def bit (z : ℕ → Z k) (s : ℤ) (t : ℕ) (j : ℤ) := (z t).2.2 (s * j)
def tail (z : ℕ → Z k) (s : ℤ) (a : ℤ) (j : ℕ) := bit z s 0 (a+j)
def key (z : ℕ → Z k) (B : ℕ) (s : ℤ) (E : ℕ → ℤ) (t : ℕ) :=
  ((z t).1,E t - pos z s t,(fun j : Fin (B+1) => bit z s t (E t - (j.val : ℤ))),
    fun n : ℕ => tail z s (E t+1) n)
end Retreat
end

section
namespace Retreat
variable {k : ℕ}

def valid (z : ℕ → Z k) (s : ℤ) (E : ℕ → ℤ) (B t : ℕ) (w : Z k × ℤ) :=
  (z t).1 = w.1.1 ∧ E t - pos z s t = w.2 - s * w.1.2.1 ∧
  ∀ x : ℤ, E t - (B:ℤ) ≤ x → bit z s t x = w.1.2.2 (s * (x + (w.2 - E t)))

lemma next_valid (tab : Tab k) (z : ℕ → Z k) (B : ℕ) (s : ℤ) (E : ℕ → ℤ)
    (hs : s = 1 ∨ s = -1) {t : ℕ} {w : Z k × ℤ}
    (hr : tick tab (z t) = some (z (t+1))) (hm : E t ≤ E (t+1))
    (hb : E t ≤ pos z s t + (B:ℤ)) (h : valid z s E B t w) :
    ∃ u, tick tab w.1 = some u.1 ∧ w.2 ≤ u.2 ∧ valid z s E B (t+1) u := by
  obtain ⟨hc,hp,ha⟩ := h
  have hv := ha (pos z s t) (by omega)
  unfold pos at hp hv
  unfold bit at hv
  have hh : s * (s * (z t).2.1) = (z t).2.1 := by rcases hs with rfl|rfl <;> simp
  have hh' : s * (s * (z t).2.1 + (w.2 - E t)) = w.1.2.1 := by
    rcases hs with rfl|rfl <;> simp at hp ⊢ <;> omega
  rw [hh,hh'] at hv
  unfold tick at hr ⊢
  rw [←hc,←hv]
  cases hq : tab (z t).1 ((z t).2.2 (z t).2.1) with
  | none => simp [hq] at hr
  | some v =>
    obtain ⟨b,r,q⟩ := v
    rw [hq,Option.map_some,Option.some.injEq] at hr
    refine ⟨(_,w.2 - E t + E (t+1)),rfl,by dsimp; omega,?_⟩
    unfold valid bit pos
    rw [←hr]
    simp only
    refine ⟨trivial,?_,fun x hx => ?_⟩
    · simp only [mul_add]
      omega
    · have eq : s * (x + (w.2 - E t + E (t+1) - E (t+1))) = s * (x + (w.2 - E t)) := by ring
      rw [eq]
      have hiff : s*x = (z t).2.1 ↔ s*(x+(w.2-E t)) = w.1.2.1 := by
        rcases hs with rfl|rfl <;> simp at hp ⊢ <;> omega
      rw [if_congr hiff rfl rfl]
      exact if_congr Iff.rfl rfl (ha x (by omega))

lemma forever (tab : Tab k) (z : ℕ → Z k) (L B : ℕ) (s : ℤ) (E : ℕ → ℤ)
    (hs : s = 1 ∨ s = -1)
    (hp : ∀ w : ℕ → Z k, w 0 = z 0 → (∀ t, tick tab (w t) = some (w (t+1))) → peaks w)
    (hr : ∀ t : ℕ, t < L → tick tab (z t) = some (z (t+1)) ∧
      E (t+1) = max (E t) (pos z s (t+1)))
    (hb : ∀ t : ℕ, t ≤ L → pos z s t ≤ E t ∧ E t ≤ pos z s t + (B : ℤ))
    (i j : ℕ) (hij : i < j) (hj : j ≤ L)
    (he : (z i).1 = (z j).1 ∧ E i - pos z s i = E j - pos z s j ∧
      ∀ x : ℤ, E i - (B:ℤ) ≤ x → bit z s i x = bit z s j (x + (E j - E i))) : False := by
  let X := {w : Z k × ℤ // ∃ t < j, valid z s E B t w}
  have step : ∀ w : X, ∃ u : X, tick tab w.val.1 = some u.val.1 ∧ w.val.2 ≤ u.val.2 := by
    intro w
    obtain ⟨t,ht,hv⟩ := w.property
    have ht' := ht.trans_le hj
    obtain ⟨u,hu,hm,ha⟩ := next_valid tab z B s E hs (hr t ht').1
      ((hr t ht').2.symm ▸ le_max_left _ _ : E t ≤ E (t+1)) (hb t ht'.le).2 hv
    refine ⟨⟨u,?_⟩,hu,hm⟩
    by_cases htj : t+1 < j
    · exact ⟨_,htj,ha⟩
    have htj' : t+1 = j := by omega
    rw [htj'] at ha
    refine ⟨i,hij,he.1.trans ha.1,he.2.1.trans ha.2.1,fun x hx => ?_⟩
    rw [he.2.2 x hx,ha.2.2 _ (by omega)]
    rw [show x + (E j - E i) + (u.2 - E j) = x + (u.2 - E i) by omega]
  choose f hf using step
  let w0 : X := ⟨(z 0,E 0),0,by omega,rfl,rfl,fun x _ => by simp [bit]⟩
  let a : ℕ → X := Nat.rec w0 (fun _ u => f u)
  let w : ℕ → Z k := fun t => (a t).val.1
  let e : ℕ → ℤ := fun t => (a t).val.2
  have hm : Monotone e := monotone_nat_of_le_succ fun t => (hf (a t)).2
  have hv (t : ℕ) : s*(w t).2.1 ≤ e t ∧ e t ≤ s*(w t).2.1 + B := by
    obtain ⟨v,hv,hh⟩ := (a t).property
    have hf' := hh.2.1
    have hh' := hb v (hv.trans_le hj).le
    unfold w e
    omega
  obtain ⟨x,y,r,_,hxy,hyr,hg⟩ := hp w rfl (fun t => (hf (a t)).1) B
  have h₁ := hm hxy.le
  have h₂ := hm hyr.le
  have h₃ := hv x
  have h₄ := hv y
  have h₅ := hv r
  rcases hs with rfl|rfl <;> simp only [one_mul,neg_mul] at * <;> omega

end Retreat
end

section
namespace Retreat

theorem agree {k : ℕ} (tab : Tab k) (z : ℕ → Z k) (L B : ℕ) (s : ℤ) (E : ℕ → ℤ)
    (hs : s=1 ∨ s= -1)
    (hr : ∀ t : ℕ, t < L → tick tab (z t) = some (z (t+1)) ∧
      E (t+1) = max (E t) (pos z s (t+1)))
    (hb : ∀ t : ℕ, t ≤ L → pos z s t ≤ E t ∧ E t ≤ pos z s t + (B : ℤ))
    (i j : ℕ) (hi : i ≤ L) (hj : j ≤ L) (he : key z B s E i = key z B s E j) :
    (z i).1 = (z j).1 ∧ E i - pos z s i = E j - pos z s j ∧
      ∀ x : ℤ, E i - (B:ℤ) ≤ x → bit z s i x = bit z s j (x + (E j - E i)) := by
  have fresh (t : ℕ) (ht : t ≤ L) (x : ℤ) (hx : E t < x) :
      bit z s t x = bit z s 0 x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨hstep,hmax⟩ := hr t ht
      have hlt : E t < x := lt_of_le_of_lt (by rw [hmax];exact le_max_left _ _) hx
      have hpos := (hb t (by omega)).1.trans_lt hlt
      have hne : s*x ≠ (z t).2.1 := by
        unfold pos at hpos
        rcases hs with rfl|rfl <;> simp at hpos ⊢ <;> omega
      apply Eq.trans _ (ih (by omega) hlt)
      unfold tick at hstep
      obtain ⟨⟨w,r,q⟩,_,h⟩ := Option.map_eq_some_iff.mp hstep
      unfold bit
      rw [← h]
      exact ite_eq_right hne
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨hstate,hpos,hwindow,hray⟩ := he
  refine ⟨hstate,hpos,?_⟩
  intro x hx
  by_cases h : x ≤ E i
  · let a : Fin (B+1) := ⟨(E i-x).toNat,by omega⟩
    have hwin := congrFun hwindow a
    have hv : (a.val:ℤ) = E i-x := by dsimp [a];omega
    rwa [show E i-(a.val:ℤ)=x by omega,show E j-(a.val:ℤ)=x+(E j-E i) by omega] at hwin
  · rw [fresh i hi _ (by omega),fresh j hj _ (by omega)]
    have ht := congrFun hray (x-E i-1).toNat
    dsimp only [tail] at ht
    rwa [show E i+1+((x-E i-1).toNat:ℤ)=x by omega,
      show E j+1+((x-E i-1).toNat:ℤ)=x+(E j-E i) by omega] at ht

end Retreat
end

section
namespace Retreat
variable {k : ℕ}

private lemma initial_bit {tab : Tab k} {z : ℕ → Z k} {t : ℕ} {s r : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hr : ∀ i < t, tick tab (z i) = some (z (i+1)))
    (hp : ∀ i < t, pos z s i < r) : bit z s t r = bit z s 0 r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : s*r ≠ (z t).2.1 := by
      have hv := hp t (by omega)
      rcases hs with rfl|rfl <;> simp [pos] at hv ⊢ <;> omega
    obtain ⟨⟨b,d,q⟩,_,he⟩ := Option.map_eq_some_iff.mp (hr t (by omega))
    unfold bit
    rw [← he]
    simp only [ite_eq_right hn]
    exact ih (fun i hi => hr i (by omega)) (fun i hi => hp i (by omega))

private lemma first_hit {tab : Tab k} {z : ℕ → Z k} {s : ℤ} {L B : ℕ} {E : ℕ → ℤ}
    (hs : s=1 ∨ s= -1)
    (hr : ∀ t : ℕ, t < L → tick tab (z t) = some (z (t+1)) ∧ E (t+1) = max (E t) (pos z s (t+1)))
    (hb : ∀ t : ℕ, t ≤ L → pos z s t ≤ E t ∧ E t ≤ pos z s t + (B : ℤ))
    (r : ℤ) (hl : E 0 < r) (hu : r ≤ E L) :
    ∃ t ≤ L, E t = r ∧ pos z s t = r ∧ bit z s t r = bit z s 0 r := by
  have hx : ∃ t, r ≤ E t := ⟨L,hu⟩
  let t := Nat.find hx
  have ht : t ≤ L := Nat.find_min' hx hu
  have hv : r ≤ E t := Nat.find_spec hx
  have h0 : t ≠ 0 := by intro h; rw [h] at hv; omega
  have hm (i : ℕ) (hi : i < t) : E i < r := lt_of_not_ge (Nat.find_min hx hi)
  have hh := initial_bit (s:=s) (r:=r) (tab:=tab) (z:=z) (t:=t) hs
    (fun i hi => (hr i (by omega)).1) (fun i hi => (hb i (by omega)).1.trans_lt (hm i hi))
  refine ⟨t,ht,?_,?_,hh⟩
  all_goals
    have h1 := hm (t-1) (by omega)
    have h2 := (hb (t-1) (by omega)).1
    obtain ⟨ha,he⟩ := hr (t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at ha he
    have hs' : pos z s t ≤ pos z s (t-1)+1 := by
      obtain ⟨⟨b,d,q⟩,_,hw⟩ := Option.map_eq_some_iff.mp ha
      unfold pos
      rw [← hw]
      rcases hs with rfl|rfl <;> cases d <;> simp
    omega

theorem count {k : ℕ} (tab : Tab k) (z : ℕ → Z k) (L B : ℕ) (s : ℤ) (E : ℕ → ℤ)
    (hs : s=1 ∨ s= -1)
    (hr : ∀ t : ℕ, t < L → tick tab (z t) = some (z (t+1)) ∧ E (t+1) = max (E t) (pos z s (t+1)))
    (hb : ∀ t : ℕ, t ≤ L → pos z s t ≤ E t ∧ E t ≤ pos z s t + (B : ℤ))
    (hi : ∀ i j : ℕ, i ≤ L → j ≤ L → key z B s E i = key z B s E j → i = j) :
    ∀ m : ℕ, (∃ words : Fin m → ℕ → Bool,
      ∀ r : ℤ, E 0 ≤ r → ∃ u : Fin m, tail z s r = words u) →
      L+1 ≤ k * (B+1) * 2^(B+1) * m ∧
      E L - E 0 ≤ ((k * 2^B * m : ℕ) : ℤ) := by
  rintro m ⟨words,hw⟩
  have he (t : ℕ) (ht : t ≤ L) : E 0 ≤ E t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [(hr t ht).2]
      exact le_max_of_le_left (ih (by omega))
  constructor
  · choose u hu using fun i : Fin (L+1) => hw (E i.val+1) (by
      have := he i.val (by omega); omega)
    let v (i : Fin (L+1)) : Fin (B+1) := ⟨(E i.val - pos z s i.val).toNat,
      by have := hb i.val (by omega); omega⟩
    let F (i : Fin (L+1)) :=
      ((z i.val).1,v i,(fun j : Fin (B+1) => bit z s i.val (E i.val - (j.val:ℤ))),u i)
    have hf : Function.Injective F := by
      intro i j hij
      simp only [F,Prod.mk.injEq] at hij
      refine Fin.ext (hi i.val j.val (by omega) (by omega) ?_)
      refine Prod.ext hij.1 (Prod.ext ?_ (Prod.ext hij.2.2.1 ?_))
      · have h := congrArg Fin.val hij.2.1
        dsimp only [v] at h
        have := hb i.val (by omega)
        have := hb j.val (by omega)
        change E i.val - pos z s i.val = E j.val - pos z s j.val
        omega
      · exact (hu i).trans ((congrArg words hij.2.2.2).trans (hu j).symm)
    simpa [Fintype.card_fun,mul_assoc] using Fintype.card_le_of_injective F hf
  · let D := (E L - E 0).toNat
    let r (i : Fin D) := E 0 + (i.val:ℤ) + 1
    have hr' (i : Fin D) : E 0 < r i ∧ r i ≤ E L := by
      have ht := i.isLt
      dsimp [D] at ht
      unfold r
      omega
    choose t ht using fun i : Fin D => first_hit hs hr hb (r i) (hr' i).1 (hr' i).2
    choose u hu using fun i : Fin D => hw (r i) (hr' i).1.le
    let F (i : Fin D) :=
      ((z (t i)).1,(fun j : Fin B => bit z s (t i) (r i - (j.val:ℤ) - 1)),u i)
    have hf : Function.Injective F := by
      intro i j hij
      simp only [F,Prod.mk.injEq] at hij
      obtain ⟨hiL,hei,hpi,hbi⟩ := ht i
      obtain ⟨hjL,hej,hpj,hbj⟩ := ht j
      have ht' := (hu i).trans ((congrArg words hij.2.2).trans (hu j).symm)
      have eq : t i = t j := by
        apply hi _ _ hiL hjL
        simp only [key,hei,hej,hpi,hpj,sub_self,Prod.mk.injEq]
        refine ⟨hij.1,trivial,?_,?_⟩
        · funext l
          cases l using Fin.cases with
          | zero => simpa [tail,hbi,hbj] using congrFun ht' 0
          | succ l =>
            simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,← sub_sub] using congrFun hij.2.1 l
        · funext n
          simpa [tail,add_assoc,add_comm,add_left_comm] using congrFun ht' (n+1)
      apply Fin.ext
      rw [eq,hej] at hei
      unfold r at hei
      omega
    have hc : D ≤ k * 2^B * m := by
      simpa [Fintype.card_fun,mul_assoc] using Fintype.card_le_of_injective F hf
    unfold D at hc
    omega
end Retreat
end

section
open Retreat

theorem Conjectures.Goldbach.TmRetreatWindow : (by
  classical
  exact
    ∀ (k : ℕ) (tab : Fin k → Bool → Option (Bool × Bool × Fin k)),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (tab z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then b else z.2.2 i)
    let peaks := fun z : ℕ → Z =>
      ∀ B : ℕ, ∃ i j l : ℕ, B ≤ i ∧ i < j ∧ j < l ∧
        max (z i).2.1 (z l).2.1 + (B : ℤ) < (z j).2.1
    ∀ (z : ℕ → Z) (L B : ℕ) (sgn : ℤ) (E : ℕ → ℤ),
    let pos := fun t => sgn * (z t).2.1
    let bit := fun (t : ℕ) (j : ℤ) => (z t).2.2 (sgn * j)
    let tail := fun (a : ℤ) (j : ℕ) => bit 0 (a+j)
    let key := fun t : ℕ =>
      ((z t).1,E t - pos t,(fun j : Fin (B+1) => bit t (E t - (j.val : ℤ))),
        fun n : ℕ => tail (E t+1) n)
    (sgn = 1 ∨ sgn = -1) →
    (∀ w : ℕ → Z, w 0 = z 0 → (∀ t, tick (w t) = some (w (t+1))) → peaks w) →
    (∀ t : ℕ, t < L → tick (z t) = some (z (t+1)) ∧
      E (t+1) = max (E t) (pos (t+1))) →
    (∀ t : ℕ, t ≤ L → pos t ≤ E t ∧ E t ≤ pos t + (B : ℤ)) →
    (∀ i j : ℕ, i ≤ L → j ≤ L → key i = key j → i = j) ∧
    ∀ m : ℕ, (∃ words : Fin m → ℕ → Bool,
      ∀ r : ℤ, E 0 ≤ r → ∃ u : Fin m, tail r = words u) →
      L+1 ≤ k * (B+1) * 2^(B+1) * m ∧
      E L - E 0 ≤ ((k * 2^B * m : ℕ) : ℤ)) := by
  intro k tab Z tk pk z L B s E p b tl ky hs hp hr hb
  have inj : ∀ i j : ℕ, i ≤ L → j ≤ L → key z B s E i = key z B s E j → i = j := by
    intro i j hi hj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (forever tab z L B s E hs hp hr hb i j h hj
        (agree tab z L B s E hs hr hb i j hi hj he))
    · exact h
    · exact False.elim (forever tab z L B s E hs hp hr hb j i h hi
        (agree tab z L B s E hs hr hb j i hj hi he.symm))
  exact ⟨inj,Retreat.count tab z L B s E hs hr hb inj⟩
end
