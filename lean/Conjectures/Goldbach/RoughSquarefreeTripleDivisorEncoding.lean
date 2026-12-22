import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
namespace Sq
lemma dvd {g x y b s f : ℕ} (_hg : Squarefree g) (_hx : Squarefree x)
    (_hy : Squarefree y) (hb : b ∣ x) (_hb' : b ∣ y) (_hs : s ∣ g) (hs' : s ∣ x)
    (hf : f ∣ g) (hf' : f ∣ y) :
    (y/f)*b ∣ g*x*y ∧ (x/s)*f^2 ∣ g*x*y := by
  constructor
  · rw [Nat.mul_comm (y/f)]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hb g) (Nat.div_dvd_of_dvd hf')
  · rw [Nat.mul_comm g x, Nat.mul_assoc, sq]
    exact Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hs') (Nat.mul_dvd_mul hf hf')
end Sq

namespace Sq
set_option maxHeartbeats 900000 in
lemma bits (i j k l m n I J K L M N : ℕ)
    (h : i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1 ∧ l ≤ j ∧ l ≤ k ∧ m ≤ i ∧ m ≤ j ∧ n ≤ i ∧ n ≤ k)
    (H : I ≤ 1 ∧ J ≤ 1 ∧ K ≤ 1 ∧ L ≤ J ∧ L ≤ K ∧ M ≤ I ∧ M ≤ J ∧ N ≤ I ∧ N ≤ K)
    (h1 : i+j+k=I+J+K) (h2 : k-n+l=K-N+L) (h3 : j-m+n*2=J-M+N*2) :
    i=I ∧ j=J ∧ k=K ∧ l=L ∧ m=M ∧ n=N := by
  have hn : n = N := by omega
  have hj : j-m = J-M := by omega
  have hk : k+l = K+L := by omega
  have hkk : k = K := by omega
  omega
end Sq


namespace Sq
lemma val {g x y b s f p : ℕ} (hg : Squarefree g) (hx : Squarefree x) (hy : Squarefree y)
    (hb : b ∣ x) (hb' : b ∣ y) (hs : s ∣ g) (hs' : s ∣ x) (hf : f ∣ g) (hf' : f ∣ y) :
    g.factorization p ≤ 1 ∧ x.factorization p ≤ 1 ∧ y.factorization p ≤ 1 ∧
    b.factorization p ≤ x.factorization p ∧ b.factorization p ≤ y.factorization p ∧
    s.factorization p ≤ g.factorization p ∧ s.factorization p ≤ x.factorization p ∧
    f.factorization p ≤ g.factorization p ∧ f.factorization p ≤ y.factorization p := by
  have le {a n : ℕ} (hn : Squarefree n) (ha : a ∣ n) : a.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd (hn.squarefree_of_dvd ha).ne_zero hn.ne_zero).2 ha p
  exact ⟨hg.natFactorization_le_one p, hx.natFactorization_le_one p, hy.natFactorization_le_one p,
    le hx hb, le hy hb', le hg hs, le hx hs', le hg hf, le hy hf'⟩
end Sq

namespace Sq
lemma code {g x y b s f : ℕ} (hg : Squarefree g) (hx : Squarefree x) (hy : Squarefree y)
    (hb : b ∣ x) (hb' : b ∣ y) (hs : s ∣ g) (hs' : s ∣ x) (hf : f ∣ g) (hf' : f ∣ y) (p : ℕ) :
    (g*x*y).factorization p = g.factorization p + x.factorization p + y.factorization p ∧
    (y/f*b).factorization p = y.factorization p - f.factorization p + b.factorization p ∧
    (x/s*f^2).factorization p = x.factorization p - s.factorization p + f.factorization p * 2 := by
  have hn : y / f ≠ 0 := fun h => hy.ne_zero (by
    simpa only [h,zero_mul] using (Nat.div_mul_cancel hf').symm)
  have hm : x / s ≠ 0 := fun h => hx.ne_zero (by
    simpa only [h,zero_mul] using (Nat.div_mul_cancel hs').symm)
  rw [Nat.factorization_mul (mul_ne_zero hg.ne_zero hx.ne_zero) hy.ne_zero,
    Nat.factorization_mul hg.ne_zero hx.ne_zero,
    Nat.factorization_mul hn (ne_zero_of_dvd_ne_zero hx.ne_zero hb),
    Nat.factorization_mul hm (pow_ne_zero 2 (ne_zero_of_dvd_ne_zero hg.ne_zero hf)),
    Nat.factorization_div hf',Nat.factorization_div hs',Nat.factorization_pow]
  simp [two_smul, Nat.mul_two]
end Sq

namespace Sq
def ok (g x y b s f : ℕ) :=
  Squarefree g ∧ Squarefree x ∧ Squarefree y ∧
  b ∣ x ∧ b ∣ y ∧ s ∣ g ∧ s ∣ x ∧ f ∣ g ∧ f ∣ y
def enc (g x y b s f : ℕ) := (g*x*y, (y/f)*b, (x/s)*f^2)
lemma inj {g x y b s f G X Y B S F : ℕ} (h : ok g x y b s f) (H : ok G X Y B S F)
    (he : enc g x y b s f = enc G X Y B S F) :
    g = G ∧ x = X ∧ y = Y ∧ b = B ∧ s = S ∧ f = F := by
  rcases h with ⟨a,c,d,e,i,j,k,l,m⟩
  rcases H with ⟨A,C,D,E,I,J,K,L,M⟩
  simp only [enc, Prod.mk.injEq] at he
  have eq := fun (p : ℕ) => (by
    obtain ⟨u,v,w⟩ := code a c d e i j k l m p
    obtain ⟨U,V,W⟩ := code A C D E I J K L M p
    rw [he.1] at u
    rw [he.2.1] at v
    rw [he.2.2] at w
    exact bits _ _ _ _ _ _ _ _ _ _ _ _ (val (p:=p) a c d e i j k l m)
      (val (p:=p) A C D E I J K L M) (u.symm.trans U) (v.symm.trans V) (w.symm.trans W))
  exact ⟨Nat.eq_of_factorization_eq a.ne_zero A.ne_zero fun p => (eq p).1,
    Nat.eq_of_factorization_eq c.ne_zero C.ne_zero fun p => (eq p).2.1,
    Nat.eq_of_factorization_eq d.ne_zero D.ne_zero fun p => (eq p).2.2.1,
    Nat.eq_of_factorization_eq (c.squarefree_of_dvd e).ne_zero (C.squarefree_of_dvd E).ne_zero fun p => (eq p).2.2.2.1,
    Nat.eq_of_factorization_eq (a.squarefree_of_dvd j).ne_zero (A.squarefree_of_dvd J).ne_zero fun p => (eq p).2.2.2.2.1,
    Nat.eq_of_factorization_eq (a.squarefree_of_dvd l).ne_zero (A.squarefree_of_dvd L).ne_zero fun p => (eq p).2.2.2.2.2⟩
end Sq


namespace Sq
open Finset
lemma bound {α : Type} (s : Finset α) (c : α → ℕ × ℕ × ℕ) (N : ℕ) (W : ℕ → ℝ)
    (hW : ∀ q, 0 ≤ W q)
    (hm : ∀ z ∈ s, 1 ≤ (c z).1 ∧ (c z).1 ≤ N ∧ (c z).2.1 ∣ (c z).1 ∧ (c z).2.2 ∣ (c z).1)
    (hi : Set.InjOn c ↑s) :
    (∑ z ∈ s, W (c z).1) ≤ ∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ)^2 * W q := by
  have ht : ∀ z ∈ s, (c z).1 ∈ Icc 1 N := fun z hz =>
    mem_Icc.mpr ⟨(hm z hz).1, (hm z hz).2.1⟩
  rw [← sum_fiberwise_of_maps_to (g := fun z => (c z).1) ht (fun z => W (c z).1)]
  refine sum_le_sum fun q hq => ?_
  have h0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hq).1
  have hc : (s.filter fun z => (c z).1 = q).card ≤ (q.divisors ×ˢ q.divisors).card := by
    apply card_le_card_of_injOn (fun z => (c z).2)
    · intro z hz
      obtain ⟨hzs, he⟩ := mem_filter.mp hz
      obtain ⟨h₁, h₂⟩ := (hm z hzs).2.2
      rw [he] at h₁ h₂
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁, h0⟩, Nat.mem_divisors.mpr ⟨h₂, h0⟩⟩
    · intro x hx y hy e
      obtain ⟨hxs, ex⟩ := mem_filter.mp hx
      obtain ⟨hys, ey⟩ := mem_filter.mp hy
      exact hi hxs hys (Prod.ext (ex.trans ey.symm) e)
  rw [card_product, ← sq] at hc
  calc
    _ = ∑ _z ∈ s.filter (fun z => (c z).1 = q), W q :=
      sum_congr rfl (fun z hz => congrArg W (mem_filter.mp hz).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hW q)
end Sq

open Sq Finset in
set_option maxHeartbeats 3800000 in
theorem Conjectures.Goldbach.RoughSquarefreeTripleDivisorEncoding : (by
  classical
  exact
    let ok := fun g x y b s f : ℕ =>
      Squarefree g ∧ Squarefree x ∧ Squarefree y ∧
      b ∣ x ∧ b ∣ y ∧ s ∣ g ∧ s ∣ x ∧ f ∣ g ∧ f ∣ y
    let code := fun g x y b s f : ℕ => (g*x*y, (y/f)*b, (x/s)*f^2)
    (∀ g x y b s f : ℕ, ok g x y b s f →
      (y/f)*b ∣ g*x*y ∧ (x/s)*f^2 ∣ g*x*y ∧
      ∀ G X Y B S F : ℕ, ok G X Y B S F →
        code g x y b s f = code G X Y B S F →
        g = G ∧ x = X ∧ y = Y ∧ b = B ∧ s = S ∧ f = F) ∧
    ∀ H N : ℕ, ∀ W : ℕ → ℝ, (∀ q : ℕ, 0 ≤ W q) →
    let I := Finset.Icc 1 H
    let w := fun b s f G D E : ℕ =>
      let g := Nat.lcm s f * G
      let x := Nat.lcm b s * D
      let y := Nat.lcm b f * E
      if Squarefree g ∧ Squarefree x ∧ Squarefree y ∧ g*x*y ≤ N
        then W (g*x*y) else 0
    (∑ b ∈ I, ∑ s ∈ I, ∑ f ∈ I, ∑ G ∈ I, ∑ D ∈ I, ∑ E ∈ I, w b s f G D E) ≤
      ∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ)^2 * W q) := by
  intro ok0 code0
  constructor
  · intro g x y b s f h
    have hh : ok g x y b s f := h
    obtain ⟨a,c,d,e,i,j,k,l,m⟩ := h
    have hd := Sq.dvd a c d e i j k l m
    exact ⟨hd.1,hd.2,fun _ _ _ _ _ _ H he => Sq.inj hh H he⟩
  intro H N W hW I w
  let A := I ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ I
  let c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun (b,s,f,G,D,E) => enc (Nat.lcm s f * G) (Nat.lcm b s * D) (Nat.lcm b f * E) b s f
  let P : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Prop :=
    fun (b,s,f,G,D,E) => ok (Nat.lcm s f * G) (Nat.lcm b s * D) (Nat.lcm b f * E) b s f ∧
      Nat.lcm s f * G * (Nat.lcm b s * D) * (Nat.lcm b f * E) ≤ N
  classical
  have hh (b s f G D E : ℕ) (hg : Squarefree (Nat.lcm s f * G))
      (hx : Squarefree (Nat.lcm b s * D)) (hy : Squarefree (Nat.lcm b f * E)) :
      ok (Nat.lcm s f * G) (Nat.lcm b s * D) (Nat.lcm b f * E) b s f :=
    ⟨hg,hx,hy,dvd_mul_of_dvd_left (Nat.dvd_lcm_left _ _) _,
      dvd_mul_of_dvd_left (Nat.dvd_lcm_left _ _) _,dvd_mul_of_dvd_left (Nat.dvd_lcm_left _ _) _,
      dvd_mul_of_dvd_left (Nat.dvd_lcm_right _ _) _,dvd_mul_of_dvd_left (Nat.dvd_lcm_right _ _) _,
      dvd_mul_of_dvd_left (Nat.dvd_lcm_right _ _) _⟩
  refine le_trans (le_of_eq ?_) (Sq.bound (A.filter P) c N W hW ?_ ?_)
  · rw [Finset.sum_filter]
    simp only [A, Finset.sum_product]
    iterate 6 (apply Finset.sum_congr rfl; intro _ _)
    dsimp [w,P,c,enc]
    split
    · next h => rw [if_pos ⟨hh _ _ _ _ _ _ h.1 h.2.1 h.2.2.1,h.2.2.2⟩]
    · next h => rw [if_neg (fun a => h ⟨a.1.1,a.1.2.1,a.1.2.2.1,a.2⟩)]
  · rintro ⟨b,s,f,G,D,E⟩ hz
    obtain ⟨⟨a,d,r,e,i,j,k,l,m⟩,hn⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero a.ne_zero d.ne_zero) r.ne_zero),
      hn,Sq.dvd a d r e i j k l m⟩
  · rintro ⟨b,s,f,G,D,E⟩ hz ⟨B,S,F,G',D',E'⟩ hu he
    have h := (Finset.mem_filter.mp hz).2.1
    have h' := (Finset.mem_filter.mp hu).2.1
    obtain ⟨hg,hx,hy,rfl,rfl,rfl⟩ := Sq.inj h h' he
    have cn {a b c : ℕ} (hh : Squarefree (a*b)) (e : a*b = a*c) : b = c :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (left_ne_zero_of_mul hh.ne_zero)) e
    rw [cn h.1 hg, cn h.2.1 hx, cn h.2.2.1 hy]
