import Mathlib

open Finset

namespace EnergyRefutation

-- A complete set of square roots concentrated in a short interval about m.
structure Cluster (m d : ℕ) (s : Finset ℕ) : Prop where
  pos : 0 < m
  six : m.Coprime 6
  near : ∀ x ∈ s, x ≤ m + d ∧ m ≤ x + d
  three : ∀ x ∈ s, x ≡ m [MOD 3]
  unit : ∀ x ∈ s, x.Coprime m
  same : ∀ x ∈ s, ∀ y ∈ s, x^2 ≡ y^2 [MOD m]
  full : ∀ x ∈ s, ∀ a u : ℕ, u^2 ≡ (a*x)^2 [MOD m] → ∃ y ∈ s, u ≡ a*y [MOD m]

private theorem negsq {a b m : ℕ} (h : a + b ≡ 0 [MOD m]) : a^2 ≡ b^2 [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_zero] at h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, eq_neg_of_add_eq_zero_left h, neg_sq]

private theorem roots {a b r : ℕ} (hr : Nat.Prime r) (h : a^2 ≡ b^2 [MOD r]) :
    a ≡ b [MOD r] ∨ a+b ≡ 0 [MOD r] := by
  let _ : Fact (Nat.Prime r) := ⟨hr⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_zero]
  exact h.imp_right (fun e => by rw [e, neg_add_cancel])

private theorem unit_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (hy : y.Coprime m) : x.Coprime m :=
  h.gcd_eq.trans hy

set_option maxHeartbeats 1800000 in
private theorem double {m d r : ℕ} {s : Finset ℕ} (h : Cluster m d s) (hd : 2*d ≤ m)
    (hr : r.Prime) (hr6 : 6 < r) (hrm : r.Coprime m) :
    ∃ t : Finset ℕ, Cluster (r*m) (r*d+3*m) t ∧ t.card = 2*s.card := by
  let f := fun x : ℕ => r*x+3*m
  let g := fun x : ℕ => r*x-3*m
  let t := s.image f ∪ s.image g
  have h3 : r.Coprime 3 := Nat.coprime_of_lt_prime (by decide) (by omega) hr
  have h6 : r.Coprime 6 := Nat.coprime_of_lt_prime (by decide) hr6 hr
  have hu := h3.mul_right hrm
  have low (x) (hx : x ∈ s) : 3*m ≤ r*x := by
    have hx' := (h.near x hx).2
    nlinarith [Nat.mul_le_mul_right x hr6.le]
  have fm (x) : f x ≡ r*x [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have gm (x) (hx : x ∈ s) : g x ≡ r*x [MOD m] := by
    have e : g x + 3*m = r*x := Nat.sub_add_cancel (low x hx)
    exact (Nat.left_modEq_add_iff.mpr (dvd_mul_left m 3) : g x ≡ g x + 3*m [MOD m]).trans (by rw [e])
  have fr (x) : f x ≡ 3*m [MOD r] := Nat.ModEq.modulus_mul_add
  have gr (x) (hx : x ∈ s) : g x + 3*m ≡ 0 [MOD r] := by
    dsimp [g]; rw [Nat.sub_add_cancel (low x hx)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have rep (z) (hz : z ∈ t) : ∃ x ∈ s, z ≡ r*x [MOD m] ∧
      (z ≡ 3*m [MOD r] ∨ z+3*m ≡ 0 [MOD r]) ∧ (z = f x ∨ z = g x) := by
    rcases mem_union.mp hz with ha|ha <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    · exact ⟨x,hx,fm x,Or.inl (fr x),Or.inl rfl⟩
    · exact ⟨x,hx,gm x hx,Or.inr (gr x hx),Or.inr rfl⟩
  have rsq (z) (hz : z ∈ t) : z^2 ≡ (3*m)^2 [MOD r] := by
    obtain ⟨_,_,_,hz',_⟩ := rep z hz
    exact hz'.elim (fun e => e.pow 2) negsq
  refine ⟨t, ⟨Nat.mul_pos hr.pos h.pos, h6.mul_left h.six, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨x,hx,_,_,he⟩ := rep z hz
    have h₁ := Nat.mul_le_mul_left r (h.near x hx).1
    have h₂ := Nat.mul_le_mul_left r (h.near x hx).2
    rw [mul_add] at h₁ h₂
    rcases he with rfl|rfl <;> dsimp [f,g] <;> omega
  · intro z hz
    obtain ⟨x,hx,_,_,he⟩ := rep z hz
    have e := (h.three x hx).mul_left r
    rcases he with rfl|rfl
    · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _) : f x ≡ r*x [MOD 3]).trans e
    · have eg : g x + 3*m = r*x := Nat.sub_add_cancel (low x hx)
      exact (Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _) : g x ≡ g x+3*m [MOD 3]).trans
        (by rw [eg]; exact e)
  · intro z hz
    obtain ⟨x,hx,hm,_,_⟩ := rep z hz
    refine Nat.coprime_mul_iff_right.mpr ⟨?_, unit_mod hm (hrm.mul_left (h.unit x hx))⟩
    have cp := unit_mod (rsq z hz) (hu.symm.pow_left 2)
    exact cp.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))
  · intro z hz w hw
    obtain ⟨x,hx,he,_,_⟩ := rep z hz
    obtain ⟨y,hy,he',_,_⟩ := rep w hw
    refine (Nat.modEq_and_modEq_iff_modEq_mul hrm).mp ⟨(rsq z hz).trans (rsq w hw).symm, ?_⟩
    refine (he.pow 2).trans (Nat.ModEq.trans ?_ (he'.pow 2).symm)
    rw [mul_pow, mul_pow]; exact (h.same x hx y hy).mul_left _
  · intro z hz a u he
    obtain ⟨x,hx,hm,_,_⟩ := rep z hz
    have em := (he.of_mul_left r).trans ((hm.mul_left a).pow 2)
    rw [← mul_assoc] at em
    obtain ⟨y,hy,ey⟩ := h.full x hx (a*r) u em
    rw [mul_assoc] at ey
    have er := he.of_mul_right m
    rw [mul_pow] at er
    have er' := er.trans ((rsq z hz).mul_left (a^2))
    rw [← mul_pow] at er'
    rcases roots hr er' with e|e
    · exact ⟨f y, mem_union_left _ (mem_image_of_mem _ hy),
        (Nat.modEq_and_modEq_iff_modEq_mul hrm).mp
          ⟨e.trans ((fr y).mul_left a).symm, ey.trans ((fm y).mul_left a).symm⟩⟩
    · refine ⟨g y, mem_union_right _ (mem_image_of_mem _ hy),
        (Nat.modEq_and_modEq_iff_modEq_mul hrm).mp ⟨?_,ey.trans ((gm y hy).mul_left a).symm⟩⟩
      have eg := (gr y hy).mul_left a
      rw [mul_add, mul_zero] at eg
      exact Nat.ModEq.add_right_cancel' _ (e.trans eg.symm)
  · have dis : Disjoint (s.image f) (s.image g) := by
      rw [disjoint_left]
      intro z hz hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,ey⟩ := mem_image.mp hw
      have e := gr y hy
      rw [ey] at e
      have ee := ((fr x).symm.add_right (3*m)).trans e
      rw [show 3*m+3*m = 6*m by ring, Nat.modEq_zero_iff_dvd] at ee
      exact hr.coprime_iff_not_dvd.mp (h6.mul_right hrm) ee
    have fi : Set.InjOn f ↑s := by
      intro x hx y hy e; exact Nat.mul_left_cancel hr.pos (Nat.add_right_cancel e)
    have gi : Set.InjOn g ↑s := by
      intro x hx y hy e
      exact Nat.mul_left_cancel hr.pos (by have := low x hx; have := low y hy; dsimp [g] at e; omega)
    dsimp [t]
    rw [card_union_of_disjoint dis, card_image_of_injOn fi, card_image_of_injOn gi, two_mul]

set_option maxHeartbeats 900000 in
private theorem construct (t i : ℕ) (hi : i ≤ t) (ht : 2*t ≤ 2^t) :
    ∃ m d : ℕ, ∃ s : Finset ℕ, Cluster m d s ∧ s.card = 2^i ∧ d * 2^t ≤ i*m ∧
      m ≤ 2^((2*t+3)*i) ∧ (0 < i → 2^t ≤ m) ∧
      ∀ p : ℕ, p.Prime → 2^(t+3+i) < p → p.Coprime m := by
  induction i with
  | zero =>
    refine ⟨1,0,{1},⟨by decide,by decide,?_,?_,?_,?_,?_⟩,by simp,by simp,by simp,by simp,by simp⟩
    · simp
    · simp [Nat.ModEq]
    · simp
    · intros; exact Nat.modEq_one
    · intro x hx a u _; exact ⟨1,by simp,Nat.modEq_one⟩
  | succ i ih =>
    obtain ⟨m,d,s,h,hs,hd,hm,_,hp⟩ := ih (by omega)
    obtain ⟨r,hr,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(t+3+i)) (by positivity)
    have hrm := hp r hr hlo
    have big : 8*2^t ≤ 2^(t+3+i) := by
      rw [mul_comm, show (8 : ℕ) = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have small : 2*d ≤ m := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^t)
      nlinarith [Nat.mul_le_mul_right m (show 2*i ≤ 2^t by omega)]
    obtain ⟨u,hu,cu⟩ := double h small hr (by omega) hrm
    refine ⟨r*m,r*d+3*m,u,hu,by rw [cu,hs,pow_succ,mul_comm],?_,?_,?_,?_⟩
    · nlinarith [Nat.mul_le_mul_left r hd, Nat.mul_le_mul_right m (show 3*2^t ≤ r by omega)]
    · have er : r ≤ 2^(2*t+3) := by
        rw [mul_comm, ← pow_succ] at hhi
        exact hhi.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.mul_succ, add_comm, pow_add]
      exact Nat.mul_le_mul er hm
    · intro _
      exact le_trans (by omega : 2^t ≤ r) (Nat.le_mul_of_pos_right _ h.pos)
    · intro p hpp hgt
      rw [← add_assoc, pow_succ] at hgt
      exact (Nat.coprime_of_lt_prime hr.ne_zero (by omega : r < p) hpp).mul_right
        (hp p hpp (by omega))

-- Counting close collisions of squares, averaged over the second modulus.
private def hyp (n : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter
  (fun z => 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 ≤ n)

private theorem in_hyp {n x y : ℕ} : (x,y) ∈ hyp n ↔ 0 < x ∧ 0 < y ∧ x*y ≤ n := by
  simp only [hyp, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun h => ⟨⟨Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ h.2.1).trans h.2.2),
    Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ h.1).trans h.2.2)⟩,h⟩⟩

private theorem hyp_bound (L n : ℕ) (h : n ≤ 2^L) : (hyp n).card ≤ n*(L+1) := by
  induction L generalizing n with
  | zero =>
    have sub : hyp n ⊆ (range n).image (fun i => (i+1,1)) := by
      rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy,hxy⟩ := in_hyp.mp hz
      have := (Nat.le_mul_of_pos_left y hx).trans hxy
      have := (Nat.le_mul_of_pos_right x hy).trans hxy
      norm_num at h
      exact mem_image.mpr ⟨x-1,mem_range.mpr (by omega), Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    simpa using (card_le_card sub).trans card_image_le
  | succ L ih =>
    let s := (range n).image (fun i => (1,i+1))
    let t := (range 2 ×ˢ hyp (n/2)).image (fun z => (2*z.2.1 + z.1,z.2.2))
    have sub : hyp n ⊆ s ∪ t := by
      rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy,hxy⟩ := in_hyp.mp hz
      by_cases ex : x = 1
      · subst x; rw [one_mul] at hxy
        exact mem_union_left _ (mem_image.mpr ⟨y-1,mem_range.mpr (by omega),by congr 1; omega⟩)
      have hh : (x/2)*y ≤ n/2 := by
        have := Nat.mul_le_mul_right y (Nat.div_mul_le_self x 2)
        rw [mul_right_comm] at this
        omega
      exact mem_union_right _ (mem_image.mpr ⟨(x % 2,x/2,y),mem_product.mpr
        ⟨mem_range.mpr (by dsimp; omega),in_hyp.mpr ⟨by omega,hy,hh⟩⟩,by dsimp; congr 1; omega⟩)
    have cs : s.card ≤ n := card_image_le.trans (card_range n).le
    have ct : t.card ≤ 2*((n/2)*(L+1)) := by
      refine card_image_le.trans ?_
      rw [card_product, card_range]
      rw [pow_succ] at h
      exact Nat.mul_le_mul_left 2 (ih _ (by omega))
    have := (card_le_card sub).trans (card_union_le _ _)
    nlinarith [Nat.mul_le_mul_right (L+1) (Nat.div_mul_le_self n 2)]

private def bad (m d : ℕ) : Finset (ℕ × ℕ) :=
  let t := hyp (64*d) ×ˢ hyp (64*m)
  (t.image fun z => (z.1.1*z.2.1, (z.2.1*z.2.2 + z.1.1*z.1.2)/2)) ∪
  (t.image fun z => (z.1.1*z.2.1, (z.2.1*z.2.2 - z.1.1*z.1.2)/2))

private theorem bad_bound {L m d : ℕ} (h : 64*m ≤ 2^L) (hd : d ≤ m) :
    (bad m d).card ≤ 8192*d*m*(L+1)^2 := by
  have hh := Nat.mul_le_mul (hyp_bound L (64*d) (by omega)) (hyp_bound L (64*m) h)
  unfold bad
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product]; nlinarith

private theorem isolated {m d a b c : ℕ} (hg : (a,b) ∉ bad m d)
    (hb : b ≤ 32*m) (hc : c ≤ 32*m) (h₁ : b ≤ c+64*d) (h₂ : c ≤ b+64*d)
    (e : b^2 ≡ c^2 [MOD a]) : b = c := by
  by_contra h
  let w := b+c
  let v := max b c - min b c
  have hv : 0 < v ∧ v ≤ 64*d := by unfold v; omega
  have hw : 0 < w ∧ w ≤ 64*m := by unfold w; omega
  have dv : a ∣ v*w := by
    unfold v w
    rcases le_total b c with hbc|hbc
    · rw [max_eq_right hbc, min_eq_left hbc, show (c-b)*(b+c) = c^2-b^2 by
        rw [add_comm, Nat.sub_mul, mul_add, mul_add, pow_two, pow_two, mul_comm b c]; omega]
      exact e.dvd'
    · rw [max_eq_left hbc, min_eq_right hbc, show (b-c)*(b+c) = b^2-c^2 by
        rw [Nat.sub_mul, mul_add, mul_add, pow_two, pow_two, mul_comm b c]; omega]
      exact e.symm.dvd'
  obtain ⟨u,z,⟨i,hi⟩,⟨j,hj⟩,hu⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have hi' : (u,i) ∈ hyp (64*d) := by
    rw [hi] at hv
    exact in_hyp.mpr ⟨Nat.pos_of_mul_pos_right hv.1, Nat.pos_of_mul_pos_left hv.1,hv.2⟩
  have hj' : (z,j) ∈ hyp (64*m) := by
    rw [hj] at hw
    exact in_hyp.mpr ⟨Nat.pos_of_mul_pos_right hw.1, Nat.pos_of_mul_pos_left hw.1,hw.2⟩
  apply hg
  have ht : ((u,i),(z,j)) ∈ hyp (64*d) ×ˢ hyp (64*m) := mem_product.mpr ⟨hi',hj'⟩
  rcases le_total c b with e'|e'
  · apply mem_union_left
    exact mem_image.mpr ⟨_,ht,Prod.ext hu.symm (by dsimp; rw [← hi,← hj]; unfold v w; omega)⟩
  · apply mem_union_right
    exact mem_image.mpr ⟨_,ht,Prod.ext hu.symm (by dsimp; rw [← hi,← hj]; unfold v w; omega)⟩

private structure Cell (m a b : ℕ) : Prop where
  lo : 6*m ≤ a
  hi : a < 12*m
  even : Even a
  cop : a.Coprime m
  small : b < 32*m

private def primes (m : ℕ) := (m*m).primesLE \ m.primesLE

private theorem in_primes {m p : ℕ} : p ∈ primes m ↔ m < p ∧ p ≤ m*m ∧ p.Prime := by
  simp only [primes, mem_sdiff, Nat.mem_primesLE]; grind

private theorem prime_count {L m : ℕ} (hm : 2 ≤ m) (h : m*m ≤ 2^L) :
    m*m ≤ ((primes m).card + m)*(L+1) := by
  have lower : m*m ≤ (m*m).primeCounting * L := by
    have h4 : 4 ≤ m*m := by nlinarith
    have hl := Chebyshev.pi_ge_of_four_le h4
    have hp : 1 < ((m*m : ℕ) : ℝ) := by exact_mod_cast (show 1 < m*m by omega)
    have e := (div_le_iff₀ (Real.log_pos hp)).mp hl
    have el := Real.log_le_log (by linarith : (0:ℝ) < ↑(m*m : ℕ))
      (show ((m*m : ℕ) : ℝ) ≤ (2:ℝ)^L by exact_mod_cast h)
    rw [Real.log_pow] at el
    have eq := e.trans (mul_le_mul_of_nonneg_left el (Nat.cast_nonneg _))
    rw [← mul_assoc] at eq
    exact_mod_cast (le_of_mul_le_mul_right eq (Real.log_pos (by norm_num : (1:ℝ)<2)))
  have sm : m.primesLE.card ≤ m := by
    have sub : m.primesLE ⊆ Icc 1 m := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card sub
  have sub : m.primesLE ⊆ (m*m).primesLE := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans (Nat.le_mul_of_pos_right _ (by omega)),pr⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_sdiff_add_card_eq_card sub] at lower
  exact lower.trans (Nat.mul_le_mul (Nat.add_le_add_left sm _) (by omega))

private theorem solve_mod {x m : ℕ} (h : x.Coprime m) (p : ℕ) : ∃ u, u*x ≡ p [MOD m] := by
  refine ⟨p * ((x : ZMod m)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, mul_assoc, ZMod.val_inv_mul h, mul_one]

private theorem ax_bound {m d a x : ℕ} (hd : 2*d ≤ m) (lo : 6*m ≤ a) (hi : a < 12*m)
    (hx : x ≤ m+d ∧ m ≤ x+d) (hm : 0 < m) : m*m ≤ a*x ∧ a*x < m*(32*m) := by
  have x₁ : m ≤ 2*x := by omega
  have x₂ : x ≤ 2*m := by omega
  constructor
  · nlinarith [Nat.mul_le_mul_right x lo, Nat.mul_le_mul_left m x₁]
  · nlinarith [Nat.mul_le_mul hi.le x₂]

private theorem label {m d : ℕ} {s : Finset ℕ} (h : Cluster m d s) (hd : 2*d ≤ m)
    (z : ℕ × ℕ) (hz : z ∈ s ×ˢ primes m) :
    ∃ w : ℕ × ℕ, Cell m w.1 w.2 ∧ w.1*z.1 = z.2 + m*w.2 ∧ z.2 ≡ w.1*m [MOD 3] := by
  rcases z with ⟨x,p⟩
  obtain ⟨hx,hp⟩ := mem_product.mp hz
  obtain ⟨hp₁,hp₂,hpp⟩ := in_primes.mp hp
  have hm := h.pos
  have h2 := (h.six.of_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 := h.six.of_dvd_right (by decide : 3 ∣ 6)
  obtain ⟨u,hu⟩ := solve_mod (h2.mul_left (h.unit x hx)) p
  obtain ⟨v,hv⟩ := solve_mod ((by decide : Nat.Coprime 2 3).mul_left h3) p
  let t := Nat.chineseRemainder h3 u v
  have ht : t.val < m*3 := Nat.chineseRemainder_lt_mul h3 u v hm.ne' (by decide)
  let a := 2*(t.val + m*3)
  have lo : 6*m ≤ a := by unfold a; omega
  have hi : a < 12*m := by unfold a; omega
  have ep : a*x ≡ p [MOD m] := by
    have f : t.val + m*3 ≡ t.val [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    rw [show a*x = (t.val+m*3)*(2*x) by unfold a; ring]
    exact ((f.trans t.property.1).mul_right _).trans hu
  have e3 : a*m ≡ p [MOD 3] := by
    have f : t.val + m*3 ≡ t.val [MOD 3] := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
    rw [show a*m = (t.val+m*3)*(2*m) by unfold a; ring]
    exact ((f.trans t.property.2).mul_right _).trans hv
  have ha := (Nat.coprime_mul_iff_left.mp
    (unit_mod ep (Nat.coprime_of_lt_prime hm.ne' hp₁ hpp))).1
  obtain ⟨hl,hupp⟩ := ax_bound hd lo hi (h.near x hx) hm
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_exists_eq_add (hp₂.trans hl)).mp ep.symm
  have eb : b < 32*m := Nat.lt_of_mul_lt_mul_left (by omega : m*b < m*(32*m))
  exact ⟨(a,b),⟨lo,hi,even_two_mul _,ha,eb⟩,hb,e3.symm⟩

private def Hit (m a b : ℕ) (s : Finset ℕ) (p : ℕ) : Prop :=
  p ∈ primes m ∧ p ≡ a*m [MOD 3] ∧ ∃ x ∈ s, a*x = p+m*b

set_option maxHeartbeats 1200000 in
private theorem many {m d W : ℕ} {s : Finset ℕ} (h : Cluster m d s) (hd : 2*d ≤ m)
    (big : (bad m d).card*s.card + (12*m)*(32*m)*W < s.card*(primes m).card) :
    ∃ a b : ℕ, Cell m a b ∧ (a,b) ∉ bad m d ∧
      ∃ U : Finset ℕ, W < U.card ∧ ∀ p ∈ U, Hit m a b s p := by
  classical
  let S := s ×ˢ primes m
  choose! f hf using label h hd
  let E := S.filter (fun z => f z ∈ bad m d)
  let G := S.filter (fun z => f z ∉ bad m d)
  have exc : E.card ≤ (bad m d).card*s.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun z => (f z,z.1)) ?_ ?_
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact mem_product.mpr ⟨he,(mem_product.mp hz).1⟩
    · intro z hz y hy he
      have ez := (hf z (mem_filter.mp hz).1).2.1
      have ey := (hf y (mem_filter.mp hy).1).2.1
      obtain ⟨ef,ex⟩ := Prod.mk.inj he
      rw [ef,ex] at ez
      exact Prod.ext ex (Nat.add_right_cancel (ez.symm.trans ey))
  let T := range (12*m) ×ˢ range (32*m)
  have map : ∀ z ∈ G, f z ∈ T := by
    intro z hz
    have c := (hf z (mem_filter.mp hz).1).1
    exact mem_product.mpr ⟨mem_range.mpr c.hi, mem_range.mpr c.small⟩
  have big' : T.card * W < G.card := by
    have e : E.card + G.card = s.card*(primes m).card := by
      rw [← card_product]; exact card_filter_add_card_filter_not _
    unfold T; rw [card_product,card_range,card_range]; omega
  obtain ⟨⟨a,b⟩,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to map big'
  let F := G.filter (fun z => f z = (a,b))
  have info (z) (hz : z ∈ F) : Cell m a b ∧ (a,b) ∉ bad m d ∧
      a*z.1 = z.2+m*b ∧ Hit m a b s z.2 := by
    obtain ⟨hg,he⟩ := mem_filter.mp hz
    obtain ⟨hs,hn⟩ := mem_filter.mp hg
    obtain ⟨hx,hp⟩ := mem_product.mp hs
    have hh := hf z hs
    rw [he] at hh hn
    exact ⟨hh.1,hn,hh.2.1,hp,hh.2.2,z.1,hx,hh.2.1⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < F.card from Nat.zero_lt_of_lt hc)
  obtain ⟨c,hn,_⟩ := info z hz
  refine ⟨a,b,c,hn,F.image Prod.snd,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact hc
    intro x hx y hy e
    have ex := (info x hx).2.2.1
    have ey := (info y hy).2.2.1
    rw [e] at ex
    have ha : 0 < a := by have := c.lo; have := h.pos; omega
    exact Prod.ext (Nat.mul_left_cancel ha (ex.trans ey.symm)) e
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (info x hx).2.2.2

private def key (n i : ℕ) := (i*i % n)*n+i

private theorem key_order {n x y : ℕ} (_hx : x < n) (hy : y < n) (e : key n x ≤ key n y) :
    x*x % n ≤ y*y % n ∧ (x*x % n = y*y % n → x ≤ y) := by
  unfold key at e
  constructor
  · by_contra! bad
    have hh := Nat.mul_le_mul_right n bad
    rw [Nat.succ_mul] at hh
    omega
  · intro h; rw [h] at e; omega

private theorem between {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
    (ex : key n x ≤ key n z) (ey : key n z ≤ key n y) (e : x^2 ≡ y^2 [MOD n]) :
    x ≤ z ∧ z ≤ y ∧ z^2 ≡ y^2 [MOD n] := by
  obtain ⟨a,b⟩ := key_order hx hz ex
  obtain ⟨c,d⟩ := key_order hz hy ey
  simp only [pow_two, Nat.ModEq] at e ⊢
  exact ⟨b (by omega),d (by omega),by omega⟩

private theorem from_eq {a x p m b : ℕ} (e : a*x = p + m*b) :
    p^2 ≡ (a*x)^2 [MOD m] ∧ p^2 ≡ (m*b)^2 [MOD a] := by
  have ep : p ≡ a*x [MOD m] := by rw [e]; exact Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)
  exact ⟨ep.pow 2, negsq (by rw [← e]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))⟩

private theorem same_square {m d a b p r : ℕ} {s : Finset ℕ} (h : Cluster m d s) (c : Cell m a b)
    (hp : Hit m a b s p) (hr : Hit m a b s r) : p^2 ≡ r^2 [MOD a*m] := by
  obtain ⟨x,hx,ex⟩ := hp.2.2
  obtain ⟨y,hy,ey⟩ := hr.2.2
  obtain ⟨ep,fp⟩ := from_eq ex
  obtain ⟨er,fr⟩ := from_eq ey
  refine (Nat.modEq_and_modEq_iff_modEq_mul c.cop).mp ⟨fp.trans fr.symm, ?_⟩
  refine ep.trans (Nat.ModEq.trans ?_ er.symm)
  rw [mul_pow,mul_pow]; exact (h.same x hx y hy).mul_left _

private theorem close {m d a b c p q x y : ℕ} {s : Finset ℕ} (h : Cluster m d s)
    (ha : a < 12*m) (hx : x ∈ s) (hy : y ∈ s)
    (ex : a*x = p+m*b) (ey : a*y = q+m*c) (e : q ≤ p) : b ≤ c+64*d := by
  have he : x ≤ y+2*d := by have := h.near x hx; have := h.near y hy; omega
  have e₁ := Nat.mul_le_mul_left a he
  rw [mul_add,ex,ey] at e₁
  apply Nat.le_of_mul_le_mul_left _ h.pos
  nlinarith [Nat.mul_le_mul_right d ha.le]

private theorem no_prime {m d a b p r z : ℕ} {s : Finset ℕ} (h : Cluster m d s)
    (hd : 2*d ≤ m) (c : Cell m a b) (good : (a,b) ∉ bad m d)
    (hp : Hit m a b s p) (hr : Hit m a b s r) (lp : p ≤ z) (lr : z ≤ r)
    (he : z^2 ≡ p^2 [MOD a*m]) (hz : 3 < a*m-z) : ¬ (a*m-z).Prime := by
  obtain ⟨x,hx,ex⟩ := hp.2.2
  obtain ⟨y,hy,ey⟩ := hr.2.2
  obtain ⟨ep,fp⟩ := from_eq ex
  obtain ⟨u,hu,eu⟩ := h.full x hx a z ((he.of_mul_left a).trans ep)
  obtain ⟨hl,hh⟩ := ax_bound hd c.lo c.hi (h.near u hu) h.pos
  obtain ⟨v,ev⟩ := (Nat.modEq_iff_exists_eq_add (lr.trans ((in_primes.mp hr.1).2.1.trans hl))).mp eu
  have hv : v ≤ 32*m := (Nat.lt_of_mul_lt_mul_left (by omega : m*v < m*(32*m))).le
  have ec := fp.symm.trans (((he.of_mul_right m).symm).trans (from_eq ev).2)
  rw [mul_pow,mul_pow] at ec
  have eb := Nat.ModEq.cancel_left_of_coprime (c.cop.pow_right 2) ec
  have bv := isolated good c.small.le hv (close h c.hi hy hu ey ev lr) (close h c.hi hu hx ev ex lp) eb
  subst v
  have t : a*x ≡ a*u [MOD 3] := ((h.three x hx).trans (h.three u hu).symm).mul_left a
  rw [ex,ev] at t
  have ez := (Nat.ModEq.add_right_cancel' _ t).symm.trans hp.2.1
  intro pr
  exact (Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.coprime_of_lt_prime (by decide) hz pr).symm) ez.dvd'

private theorem reflected {n p : ℕ} (e : p ≤ n) : (n-p)^2 ≡ p^2 [MOD n] :=
  negsq (by rw [Nat.sub_add_cancel e]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))

private theorem gap {m d a b : ℕ} {s U : Finset ℕ} (h : Cluster m d s) (hm : 2 ≤ m)
    (hd : 2*d ≤ m) (c : Cell m a b) (good : (a,b) ∉ bad m d)
    (hU : U.Nonempty) (hu : ∀ p ∈ U, Hit m a b s p) :
    ∃ l u : ℕ, (∀ p ∈ U, l ≤ key (a*m) (a*m-p) ∧ key (a*m) (a*m-p) ≤ u) ∧
      ∀ i : ℕ, i < a*m → i.Prime → ¬ (l ≤ key (a*m) i ∧ key (a*m) i ≤ u) := by
  let A := U.image (fun p => key (a*m) (a*m-p))
  have hn : A.Nonempty := hU.image _
  refine ⟨A.min' hn,A.max' hn,?_,?_⟩
  · intro p hp
    exact ⟨min'_le _ _ (mem_image_of_mem _ hp), le_max' A _ (mem_image_of_mem (fun p => key (a*m) (a*m-p)) hp)⟩
  · intro i hi pr he
    obtain ⟨r,hr,er⟩ := mem_image.mp (min'_mem A hn)
    obtain ⟨p,hp,ep⟩ := mem_image.mp (max'_mem A hn)
    rw [← er,← ep] at he
    have cr := hu r hr
    have cp := hu p hp
    obtain ⟨r₁,r₂,_⟩ := in_primes.mp cr.1
    obtain ⟨p₁,p₂,_⟩ := in_primes.mp cp.1
    have wide : m*m+3 < a*m := by nlinarith [Nat.mul_le_mul_right m c.lo]
    have re := reflected (show r ≤ a*m by omega)
    have pe := reflected (show p ≤ a*m by omega)
    have eq := re.trans ((same_square h c cr cp).trans pe.symm)
    obtain ⟨il,iu,ei⟩ := between (by omega : a*m-r < a*m) (by omega : a*m-p < a*m) hi he.1 he.2 eq
    have zz := (reflected hi.le).trans (ei.trans pe)
    have np := no_prime h hd c good cp cr (by omega) (by omega) zz (by omega)
    rw [Nat.sub_sub_self hi.le] at np
    exact np pr

-- The indicator of an interval has at most two contributing ordered edges.
private def adj (S : Finset ℕ) (K : ℕ → ℕ) (i j : ℕ) :=
  K i < K j ∧ ¬ ∃ z ∈ S, K i < K z ∧ K z < K j

private noncomputable def cost (S : Finset ℕ) (K : ℕ → ℕ) (f : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ i ∈ S, ∑ j ∈ S.filter (fun j => K i < K j ∧ ¬ ∃ z ∈ S, K i < K z ∧ K z < K j),
    (f i-f j)^2

private noncomputable def mark (K : ℕ → ℕ) (l u : ℕ) (i : ℕ) : ℝ :=
  if l ≤ K i ∧ K i ≤ u then 1 else 0

private theorem crossing (S : Finset ℕ) (K : ℕ → ℕ) (inj : Set.InjOn K ↑S) (t : ℕ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => K i < K j ∧ ¬ ∃ z ∈ S, K i < K z ∧ K z < K j),
       if K i < t ∧ t ≤ K j then (1:ℝ) else 0) ≤ 1 := by
  classical
  let E := fun z : ℕ × ℕ => adj S K z.1 z.2 ∧ K z.1 < t ∧ t ≤ K z.2
  have small : ((S ×ˢ S).filter E).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨i,j⟩ h ⟨x,y⟩ g
    rw [mem_filter,mem_product] at h g
    dsimp only [E,adj] at h g
    obtain ⟨⟨hi,hj⟩,⟨_,e⟩,it,tj⟩ := h
    obtain ⟨⟨hx,hy⟩,⟨_,f⟩,xt,ty⟩ := g
    apply Prod.ext
    · apply inj hi hx
      rcases lt_trichotomy (K i) (K x) with a|a|a
      · exact (e ⟨x,hx,a,by omega⟩).elim
      · exact a
      · exact (f ⟨i,hi,a,by omega⟩).elim
    · apply inj hj hy
      rcases lt_trichotomy (K j) (K y) with a|a|a
      · exact (f ⟨j,hj,by omega,a⟩).elim
      · exact a
      · exact (e ⟨y,hy,by omega,a⟩).elim
  calc
    _ = ∑ z ∈ S ×ˢ S, if E z then (1:ℝ) else 0 := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [E,adj]
      split_ifs <;> grind
    _ ≤ 1 := by rw [sum_boole]; exact_mod_cast small

private theorem interval_cost (S : Finset ℕ) (K : ℕ → ℕ) (inj : Set.InjOn K ↑S) (l u : ℕ) :
    cost S K (mark K l u) ≤ 2 := by
  classical
  have le := add_le_add (crossing S K inj l) (crossing S K inj (u+1))
  rw [one_add_one_eq_two, ← sum_add_distrib] at le
  refine le_trans ?_ le
  unfold cost
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have lt := (mem_filter.mp hj).2.1
  unfold mark
  split_ifs <;> norm_num
  all_goals omega

private theorem test_function {P Q T : Finset ℕ} {K : ℕ → ℕ} {l u : ℕ} {R : ℝ}
    (inj : Set.InjOn K ↑Q) (sub : T ⊆ Q) (ht : ∀ i ∈ T, l ≤ K i ∧ K i ≤ u)
    (hp : ∀ i ∈ P, ¬ (l ≤ K i ∧ K i ≤ u)) (ne : 0 < P.card) (card : Q.card ≤ P.card)
    (hr : 0 ≤ R)
    (bound : ∀ f : ℕ → ℝ, (∑ i ∈ P ∪ Q, ∑ j ∈ P ∪ Q, (f i-f j)^2) ≤
      ((P ∪ Q).card : ℝ) * R * (cost P id f + cost Q K f)) : (T.card : ℝ) ≤ 4*R := by
  classical
  let f := mark K l u
  have zero (i) (hi : i ∈ P) : f i = 0 := ite_eq_right (hp i hi)
  have one (i) (hi : i ∈ T) : f i = 1 := ite_eq_left (ht i hi)
  have cz : cost P id f = 0 := by
    unfold cost
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [zero i hi,zero j (mem_filter.mp hj).1]; norm_num
  have ce : cost P id f + cost Q K f ≤ 2 := by
    rw [cz, zero_add]; exact interval_cost Q K inj l u
  have cv : ((P ∪ Q).card : ℝ) ≤ 2*(P.card : ℝ) := by
    exact_mod_cast (show (P ∪ Q).card ≤ 2*P.card by have := card_union_le P Q; omega)
  have low : (T.card : ℝ)*P.card ≤ ∑ i ∈ P ∪ Q, ∑ j ∈ P ∪ Q, (f i-f j)^2 := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ P, (f i-f j)^2 := by
        rw [show (∑ i ∈ T, ∑ j ∈ P, (f i-f j)^2) = ∑ _i ∈ T, ∑ _j ∈ P, (1:ℝ) from
          sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [one i hi,zero j hj]; norm_num]
        simp
      _ ≤ ∑ i ∈ T, ∑ j ∈ P ∪ Q, (f i-f j)^2 := by
        refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg subset_union_left ?_
        exact fun _ _ _ => sq_nonneg _
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (sub.trans subset_union_right) ?_
        exact fun i _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ (by exact_mod_cast ne : (0:ℝ) < P.card)
  calc
    _ ≤ _ := low.trans (bound f)
    _ ≤ ((P ∪ Q).card : ℝ) * R * 2 := mul_le_mul_of_nonneg_left ce (by positivity)
    _ ≤ 2*(P.card : ℝ) * R * 2 := by gcongr
    _ = _ := by ring

open Filter

private theorem dominates (B k : ℕ) : ∀ᶠ t : ℕ in atTop, B*t^k < 2^t := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul (B:ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht
  change (B:ℝ) * ((t:ℝ)^k / 2^t) < 1 at ht
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at ht
  exact_mod_cast ht

private theorem scale (C k N : ℕ) : ∃ t R : ℕ, 10 ≤ t ∧ R = 16*t^2 ∧ N ≤ 2^t ∧
    4*R ≤ 2^t ∧ 32768*t*R^3 ≤ 2^t ∧ 1536*(4*C*R^k)*R < 2^t := by
  have ev : ∀ᶠ t : ℕ in atTop, 10 ≤ t ∧ N ≤ 2^t ∧ 4*(16*t^2) ≤ 2^t ∧
      32768*t*(16*t^2)^3 ≤ 2^t ∧ 1536*(4*C*(16*t^2)^k)*(16*t^2) < 2^t := by
    filter_upwards [eventually_ge_atTop 10, dominates N 0, dominates 64 2,
      dominates (32768*16^3) 7, dominates (1536*4*C*16^(k+1)) (2*k+2)] with t ht hn h₁ h₂ h₃
    refine ⟨ht,by simpa using hn.le,by linarith,by linarith,?_⟩
    rw [mul_pow, ← pow_mul]
    rw [pow_succ, pow_add] at h₃
    linarith only [h₃]
  obtain ⟨t,ht,hh⟩ := ev.exists
  exact ⟨t,16*t^2,ht,rfl,hh⟩

private theorem sizes {t R m : ℕ} (ht : 10 ≤ t) (hr : R = 16*t^2)
    (hm : m ≤ 2^((2*t+3)*t)) : 64*m ≤ 2^(R-1) ∧ 12*m*m ≤ 2^(R-1) := by
  have r₁ : 6+(2*t+3)*t ≤ R-1 := by
    apply Nat.le_sub_one_of_lt; nlinarith
  have r₂ : 4+(2*t+3)*t+(2*t+3)*t ≤ R-1 := by
    apply Nat.le_sub_one_of_lt; nlinarith
  constructor
  · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) r₁
    rw [pow_add] at h₁
    exact (Nat.mul_le_mul_left 64 hm).trans h₁
  · have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) r₂
    rw [pow_add, pow_add] at h₂
    exact (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 12 ≤ 2^4) hm) hm).trans h₂

set_option maxHeartbeats 900000 in
private theorem enough {t R m d W : ℕ} {s : Finset ℕ} (hm : 2 ≤ m) (hsm : 2^t ≤ m)
    (hR : 0 < R) (h₁ : 4*R ≤ 2^t) (h₂ : 32768*t*R^3 ≤ 2^t) (h₃ : 1536*W*R < 2^t)
    (hs : s.card = 2^t) (hd : d*2^t ≤ t*m) (hdm : d ≤ m)
    (p₁ : 64*m ≤ 2^(R-1)) (p₂ : 12*m*m ≤ 2^(R-1)) :
    (bad m d).card*s.card + (12*m)*(32*m)*W < s.card*(primes m).card := by
  have bnd := bad_bound p₁ hdm
  have pnd := prime_count hm (show m*m ≤ 2^(R-1) by nlinarith)
  rw [Nat.sub_add_cancel hR] at bnd pnd
  have e₁ : 4*R*(bad m d).card*2^t ≤ m*m*2^t := by
    calc
      _ ≤ 4*R*(8192*d*m*R^2)*2^t := by gcongr
      _ = (32768*m*R^3)*(d*2^t) := by ring
      _ ≤ (32768*m*R^3)*(t*m) := Nat.mul_le_mul_left _ hd
      _ = m*m*(32768*t*R^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₂
  have e₂ := Nat.mul_lt_mul_of_pos_left h₃ (by positivity : 0 < m*m)
  have e₃ := Nat.mul_le_mul_right (m*2^t) (h₁.trans hsm)
  have e₄ := Nat.mul_le_mul_left (4*2^t) pnd
  rw [hs]
  apply Nat.lt_of_mul_lt_mul_left (a := 4*R)
  nlinarith only [e₁,e₂,e₃,e₄,Nat.zero_le (m*m*2^t)]

end EnergyRefutation

open EnergyRefutation

set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Refuteca2f876942ff2370bc99cb27 : ¬ (by
  classical
  exact
    ∃ C k N : ℕ, 0 < C ∧ 0 < k ∧ 6 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
    let P := (Finset.Icc 2 (n-2)).filter Nat.Prime
    let Q := P.image (fun p => n-p)
    let V := P ∪ Q
    let energy := fun (S : Finset ℕ) (key : ℕ → ℕ) (f : ℕ → ℝ) =>
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => key i < key j ∧ ¬ ∃ z ∈ S, key i < key z ∧ key z < key j), (f i - f j)^2
    ∀ f : ℕ → ℝ, (∑ i ∈ V, ∑ j ∈ V, (f i - f j)^2) ≤
    (V.card : ℝ) * C * (1 + (Nat.log 2 n : ℝ))^k *
    (energy P id f + energy Q (fun j => (j*j % n)*n+j) f)) := by
  classical
  rintro ⟨C,k,N,_,_,_,hall⟩
  obtain ⟨t,R,ht,hr,hn,h₁,h₂,h₃⟩ := scale C k N
  have hR : 0 < R := by nlinarith
  have ht' : 2*t ≤ 2^t := by nlinarith
  obtain ⟨m,d,s,h,hs,hd,hm,hl,_⟩ := construct t t le_rfl ht'
  have hsm := hl (by omega)
  have hm' : 2 ≤ m := by omega
  have hd' : 2*d ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^t)
    nlinarith [Nat.mul_le_mul_right m ht']
  obtain ⟨p₁,p₂⟩ := sizes ht hr hm
  obtain ⟨a,b,c,good,U,hU,hu⟩ := many h hd' (enough hm' hsm hR h₁ h₂ h₃ hs hd (by omega) p₁ p₂)
  have un := card_pos.mp (Nat.zero_lt_of_lt hU)
  obtain ⟨l,u,inside,outside⟩ := gap h hm' hd' c good un hu
  let n := a*m
  have ha := c.lo
  have hn' : N ≤ n := by unfold n; nlinarith
  have large : m*m+3 < n := by unfold n; nlinarith [Nat.mul_le_mul_right m ha]
  have logb : 1 + Nat.log 2 n ≤ R := by
    have en : n ≤ 2^(R-1) := (Nat.mul_le_mul_right m c.hi.le).trans p₂
    have el := Nat.log_mono_right (b := 2) en
    rw [Nat.log_pow (by decide)] at el
    omega
  let P := (Icc 2 (n-2)).filter Nat.Prime
  let Q := P.image (fun p => n-p)
  let T := U.image (fun p => n-p)
  have up : U ⊆ P := by
    intro p hp
    obtain ⟨hlo,hhi,pr⟩ := in_primes.mp (hu p hp).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩
  have pl (i) (hi : i ∈ P) : i < n := by
    have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega
  have ql (i) (hi : i ∈ Q) : i < n := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega
  have inj : Set.InjOn (key n) ↑Q := by
    intro i hi j hj e
    have a₁ := key_order (ql i hi) (ql j hj) e.le
    have a₂ := key_order (ql j hj) (ql i hi) e.ge
    exact le_antisymm (a₁.2 (le_antisymm a₁.1 a₂.1)) (a₂.2 (le_antisymm a₂.1 a₁.1))
  have tr : T.card = U.card := by
    apply card_image_of_injOn
    intro i hi j hj e
    have := pl i (up hi); have := pl j (up hj)
    change n-i = n-j at e; omega
  have tin (i) (hi : i ∈ T) : l ≤ key n i ∧ key n i ≤ u := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact inside p hp
  have pout (i) (hi : i ∈ P) := outside i (pl i hi) (mem_filter.mp hi).2
  let J : ℝ := C * (1 + (Nat.log 2 n : ℝ))^k
  have bnd := hall n hn' (c.even.mul_right m)
  have test : (T.card : ℝ) ≤ 4*J := by
    apply test_function inj (image_subset_image up) tin pout (card_pos.mpr (un.mono up))
      card_image_le (by unfold J; positivity)
    intro f
    unfold J
    rw [← mul_assoc]
    exact bnd f
  rw [tr] at test
  have jj : J ≤ (C:ℝ)*R^k := by
    unfold J
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast logb) k)
      (Nat.cast_nonneg _)
  have fail := test.trans (mul_le_mul_of_nonneg_left jj (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_assoc] at fail
  exact (not_le_of_gt hU) (by exact_mod_cast fail)
