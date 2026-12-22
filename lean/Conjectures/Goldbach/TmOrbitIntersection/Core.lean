import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range

namespace Intersection
variable {X : Type} (s : X → Option X)
def run (x : X) (n : ℕ) : Option X :=
  Nat.rec (motive := fun _ => Option X) (some x) (fun _ y => y.bind s) n
def reaches (x y : X) := ∃ t, run s x t = some y
def hits (x y : X) (i j : ℕ) := ∃ z, run s x i = some z ∧ run s y j = some z

variable {s} {x y z : X}
lemma add {i : ℕ} (h : run s x i = some y) (d : ℕ) :
    run s x (i+d) = run s y d := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change (run s x (i+d)).bind s = (run s y d).bind s
    rw [ih]

lemma link (h : reaches s x y) (g : reaches s y z) : reaches s x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,(add hi j).trans hj⟩

lemma terminal {j i : ℕ} (h : run s x i = some y) (g : s y = none)
    (k : run s x j = some z) : j ≤ i := by
  by_contra! hji
  have ht : ∀ d, run s y (d+1) = none := by
    intro d
    induction d with
    | zero => exact g
    | succ d ih =>
      change (run s y (d+1)).bind s = none
      rw [ih];rfl
  rw [show j=i+(j-i-1+1) by omega,add h,ht] at k
  contradiction

lemma meetEnd {i j : ℕ} (m : hits s x y i j) (hx : reaches s x z) (hz : s z = none) :
    reaches s y z := by
  obtain ⟨v,he,hf⟩ := m
  obtain ⟨k,hk⟩ := hx
  have := terminal hk hz he
  exact ⟨j+(k-i),by rw [add hf,← add he,show i+(k-i)=k by omega,hk]⟩

lemma uniqueEnd {w : X} (hz : s z = none) (hw : s w = none)
    (hx : reaches s x z) (hy : reaches s x w) : z=w := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have := terminal hi hz hj
  have := terminal hj hw hi
  rw [show j=i by omega,hi] at hj
  exact Option.some.inj hj

def Simple (s : X → Option X) (x : X) :=
  ∀ {i j : ℕ} {y : X}, run s x i = some y → run s x j = some y → i=j

lemma shifts {j k m n : ℕ} (h : Simple s x) (hm : run s x m = some z)
    (hn : run s y n = some z) (hr : hits s x y j k) : j+n=k+m := by
  obtain ⟨v,hj,hk⟩ := hr
  by_cases hkn : k ≤ n
  · have hg : run s x (j+(n-k)) = some z := by
      rw [add hj,← add hk,show k+(n-k)=n by omega,hn]
    have := h hg hm
    omega
  · have hg : run s x (m+(k-n)) = some v := by
      rw [add hm,← add hn,show n+(k-n)=k by omega,hk]
    have := h hg hj
    omega
lemma simpleEnd (he : reaches s x z) (hz : s z = none) : Simple s x := by
  obtain ⟨n,hn⟩ := he
  intro i j y hi hj
  have aux : ∀ k l, run s x k = some y → run s x l = some y → l ≤ k := by
    intro k l hk hl
    have h := terminal hn hz hk
    have hu : run s x (l+(n-k)) = some z := by
      rw [add hl,← add hk,show k+(n-k)=n by omega,hn]
    have := terminal hn hz hu
    omega
  exact le_antisymm (aux _ _ hj hi) (aux _ _ hi hj)

lemma simpleInf (P : ℕ → X) (hp : Function.Injective P) (h : ∀ n, reaches s x (P n)) :
    Simple s x := by
  classical
  have aux (i j : ℕ) (y : X) (hi : run s x i = some y) (hj : run s x j = some y)
      (hij : i < j) : False := by
    have hb (n : ℕ) : ∃ k, k < j ∧ run s x k = some (P n) := by
      have he := h n
      let k := Nat.find he
      have hk : run s x k = some (P n) := Nat.find_spec he
      refine ⟨k,?_,hk⟩
      by_contra! hlt
      have eq : run s x (i+(k-j)) = some (P n) := by
        rw [add hi,← add hj,show j+(k-j)=k by omega,hk]
      exact Nat.find_min he (show i+(k-j)<k by omega) eq
    choose t ht hw using hb
    have inj : Function.Injective t := by
      intro n m hg
      have h1 := hw n
      rw [hg,hw m] at h1
      exact hp (Option.some.inj h1).symm
    have sub : (Finset.range (j+1)).image t ⊆ Finset.range j := by
      intro v hv
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (ht n)
    have hn := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_range,Finset.card_range] at hn
    omega
  intro i j y hi hj
  rcases lt_trichotomy i j with h|h|h
  · exact (aux _ _ _ hi hj h).elim
  · exact h
  · exact (aux _ _ _ hj hi h).elim

lemma firstMeet {m n : ℕ} (h : Simple s x) (hm : run s x m = some z) (hn : run s y n = some z) :
    ∃ u v, hits s x y u v ∧ ∀ j k, (hits s x y j k ↔
        ∃ d, j=u+d ∧ k=v+d ∧ (run s x j).isSome=true) := by
  classical
  have he : ∃ i, ∃ j, hits s x y i j := ⟨m,n,z,hm,hn⟩
  let u := Nat.find he
  obtain ⟨v,hv⟩ := Nat.find_spec he
  have hu : u+n=v+m := shifts h hm hn hv
  refine ⟨u,v,hv,?_⟩
  intro j k
  constructor
  · intro hj
    have hj' := shifts h hm hn hj
    have hl : u ≤ j := Nat.find_min' he ⟨k,hj⟩
    obtain ⟨w,hw,_⟩ := hj
    exact ⟨j-u,by omega,by omega,by rw [hw];rfl⟩
  · rintro ⟨d,rfl,rfl,hj⟩
    obtain ⟨w,h1,h2⟩ := hv
    rw [add h1] at hj
    unfold hits
    rw [add h1,add h2]
    cases hw : run s w d with
    | none => simp [hw] at hj
    | some t => exact ⟨t,rfl,rfl⟩
end Intersection

namespace Intersection
def pair (p n : ℕ) := ∃ j, 2 ≤ j ∧ j ≤ p ∧ Nat.Prime j ∧ Nat.Prime (n-j)
def block (p q n : ℕ) := p+q ≤ n ∧ n % 2=(p+q) % 2 ∧ ¬pair (if n=p+q then p else n-2) n

lemma oddBad (p q : ℕ) (h : (p+q) % 2 = 1) : ∃ i, block p q i := by
  let n := 3*(2*(p+q)+1)+2
  have hc : ¬ Nat.Prime (n-2) := by
    intro hp
    have hd : 3 ∣ n-2 := ⟨2*(p+q)+1,by unfold n;omega⟩
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    unfold n at *
    omega
  refine ⟨n,by unfold n;omega,by unfold n;omega,?_⟩
  rintro ⟨j,hj,hjn,hp,hq⟩
  have h1 := hp.eq_two_or_odd
  have h2 := hq.eq_two_or_odd
  have h3 := hq.two_le
  have ho : n % 2=1 := by unfold n;omega
  rcases (show j=2 ∨ n-j=2 by omega) with e|e
  · exact hc (e ▸ hq)
  · exact hc (by rwa [show n-2=j by omega])

variable {X : Type} {s : X → Option X} {P : ℕ → ℕ → X} {H : ℕ → X}

structure Rules (s : X → Option X) (P : ℕ → ℕ → X) (H : ℕ → X) : Prop where
  pinj : ∀ p q a b : ℕ, 1 ≤ p → 2 ≤ q → 1 ≤ a → 2 ≤ b →
      P p q = P a b → p = a ∧ q = b
  hinj : Function.Injective H
  stop : ∀ n, s (H n) = none
  one : ∀ q, 2 ≤ q → reaches s (P 1 q) (H (q+1))
  next : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → reaches s (P p q) (P (p+q) 2)) ∧
      (¬ (p.Prime ∧ q.Prime) → reaches s (P p q) (P (p-1) (q+1)))

open scoped Classical
noncomputable def dest (P : ℕ → ℕ → X) (H : ℕ → X) (p q n : ℕ) :=
  if block p q n then H n else P n 2

variable (R : Rules s P H)
include R
lemma row (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    reaches s (P p q) (if pair p (p+q) then P (p+q) 2 else H (p+q)) := by
  induction p, hp using Nat.le_induction generalizing q with
  | base =>
    rw [ite_eq_right (show ¬pair 1 (1+q) by rintro ⟨j,h1,h2,_⟩;omega),Nat.add_comm 1 q]
    exact R.one _ hq
  | succ p hp ih =>
    obtain ⟨yes,no⟩ := R.next (p+1) q (by omega) hq
    by_cases good : (p+1).Prime ∧ q.Prime
    · rw [ite_eq_left (show pair (p+1) (p+1+q) from
        ⟨p+1,by omega,le_rfl,good.1,by simpa using good.2⟩)]
      exact yes good
    · have e : pair (p+1) (p+1+q) ↔ pair p (p+1+q) := by
        constructor
        · rintro ⟨j,hj,hu,hj',hv⟩
          by_cases h : j=p+1
          · subst j;exact (good ⟨hj',by simpa using hv⟩).elim
          · exact ⟨j,hj,by omega,hj',hv⟩
        · rintro ⟨j,hj,hu,hj',hv⟩
          exact ⟨j,hj,by omega,hj',hv⟩
      rw [e,show p+1+q=p+(q+1) by omega]
      exact link (no good) (ih _ (by omega))

lemma arrive (p q n : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (hle : p+q ≤ n)
    (he : n % 2=(p+q) % 2) (hb : ∀ m < n, ¬block p q m) :
    reaches s (P p q) (dest P H p q n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold dest
    simp only [block,hle,he,true_and,ite_not]
    by_cases h : n=p+q
    · subst n
      rw [ite_eq_left rfl]
      exact row R _ _ hp hq
    rw [ite_eq_right h]
    have h1 := ih (n-2) (by omega) (by omega) (by omega)
      (fun m hm => hb m (by omega))
    rw [dest,ite_eq_right (hb _ (by omega))] at h1
    have h2 := row R (n-2) 2 (by omega) le_rfl
    rw [show n-2+2=n by omega] at h2
    exact link h1 h2
lemma stopInfo (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Simple s (P p q) ∧
    ((∃ i, block p q i) → ∃ i, reaches s (P p q) (H i)) ∧
    ∀ i, reaches s (P p q) (H i) → block p q i ∧ ∀ m < i, ¬block p q m := by
  by_cases hex : ∃ i, block p q i
  · let i := Nat.find hex
    have hi : block p q i := Nat.find_spec hex
    have min : ∀ m < i, ¬block p q m := fun m h => Nat.find_min hex h
    have hr := arrive R p q i hp hq hi.1 hi.2.1 min
    rw [dest,ite_eq_left hi] at hr
    refine ⟨simpleEnd hr (R.stop i),fun _ => ⟨i,hr⟩,?_⟩
    intro j hj
    have he := R.hinj (uniqueEnd (R.stop j) (R.stop i) hj hr)
    rw [he]
    exact ⟨hi,min⟩
  · let G := fun i : ℕ => P (p+q+2*i) 2
    have hin : Function.Injective G := by
      intro i j e
      have := (R.pinj (p+q+2*i) 2 (p+q+2*j) 2 (by omega) le_rfl (by omega) le_rfl e).1
      omega
    have hr (i : ℕ) : reaches s (P p q) (G i) := by
      have h := arrive R p q (p+q+2*i) hp hq (by omega) (by omega)
        (fun m _ hb => hex ⟨m,hb⟩)
      rw [dest,ite_eq_right (fun e => hex ⟨_,e⟩)] at h
      exact h
    refine ⟨simpleInf G hin hr,fun he => (hex he).elim,?_⟩
    intro i hi
    obtain ⟨k,hk⟩ := hi
    unfold reaches at hr
    choose t ht using hr
    have inj : Function.Injective t := by
      intro a b h
      have e := ht a
      rw [h,ht b] at e
      exact hin (Option.some.inj e).symm
    have sub : (Finset.range (k+2)).image t ⊆ Finset.range (k+1) := by
      intro v hv
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (terminal hk (R.stop i) (ht n)))
    have hn := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_range,Finset.card_range] at hn
    omega

lemma compat (p q a b u v : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (h : hits s (P p q) (P a b) u v) :
    ((p+q) % 2 = 1 → (a+b) % 2 = 1) ∧
    ∀ n ≤ max (p+q) (a+b), block p q n → block a b n := by
  have ia := stopInfo R p q hp hq
  have ib := stopInfo R a b ha hb
  have lift : (∃ i, block p q i) → ∃ i, (block p q i ∧ ∀ m < i, ¬block p q m) ∧ block a b i := by
    intro he
    obtain ⟨i,hi⟩ := ia.2.1 he
    exact ⟨i,ia.2.2 i hi,(ib.2.2 i (meetEnd h hi (R.stop i))).1⟩
  constructor
  · intro ho
    obtain ⟨i,⟨⟨_,hi,_⟩,_⟩,_,hj,_⟩ := lift (oddBad p q ho)
    omega
  · intro n hn hblk
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := lift ⟨n,hblk⟩
    have hx := h1.1
    have hy := h3.1
    have : i ≤ n := by
      by_contra! ht
      exact h2 n ht hblk
    rw [show n = i by omega]
    exact h3
end Intersection
