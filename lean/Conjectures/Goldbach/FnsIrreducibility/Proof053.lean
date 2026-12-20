import Conjectures.Goldbach.FnsIrreducibility.Proof052

/- AuxPrimeOrbit13 -/
section
namespace FNSBridge.Descent
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

def rayOK (p k : ℕ) (u : ZMod p) : Prop := u = 0 ∨ u^k=1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

def block13 (p k : ℕ) [Fact p.Prime] : Prop :=
  ∀ t : ZMod p,
    (rayOK p k t → ¬ rayOK p k (-1/1728-t)) ∧
    (rayOK p k t → ¬ rayOK p k (27*(-1/64-t)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block53 : block13 53 4 := by
  unfold block13 rayOK
  rw [show (-1:ZMod 53)/1728=48 by decide +kernel, show (-1:ZMod 53)/64=24 by decide +kernel]
  decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block79 : block13 79 6 := by
  unfold block13 rayOK
  rw [show (-1:ZMod 79)/1728=8 by decide +kernel, show (-1:ZMod 79)/64=58 by decide +kernel]
  decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

local instance : Fact (Nat.Prime 131) := ⟨by decide⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem block131 : block13 131 10 := by
  unfold block13 rayOK
  rw [show (-1:ZMod 131)/1728=110 by decide +kernel, show (-1:ZMod 131)/64=88 by decide +kernel]
  decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

private theorem ray_pow {p k : ℕ} [Fact p.Prime] (e : 13*k=p-1) (t : ZMod p) :
    rayOK p k (t^13) := by
  by_cases h : t=0
  · left; simp [h]
  right
  rw [← pow_mul,e,ZMod.pow_card_sub_one_eq_one h]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

def Weighted13 (A B C w z : ℤ) : Prop :=
  A+B+C=0 ∧ ((w=1728 ∧ z=1) ∨ (w=64 ∧ z=27)) ∧
    (∃ u : ℤ, z*B=u^13) ∧ ∃ v : ℤ, C=v^13
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

theorem Weighted13.dvd {A B C w z a : ℤ} (h : Weighted13 A B C w z)
    (ha : w*A=a^13) {p k : ℕ} [hp : Fact p.Prime] (e : 13*k=p-1) (stop : block13 p k)
    (h0 : (w : ZMod p) ≠ 0) : (p:ℤ) ∣ a := by
  obtain ⟨he,hw,⟨u,hu⟩,v,hv⟩ := h
  by_contra hn
  have hn' : (a:ZMod p) ≠ 0 := fun eq => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
  have hc {x y : ℤ} (hh : x=y) : (x:ZMod p)=y := congrArg (Int.castRingHom (ZMod p)) hh
  have ea := hc ha
  have eb := hc hu
  have ec := hc hv
  have ee := hc he
  push_cast at ea eb ec ee
  have nz : (A:ZMod p) ≠ 0 := right_ne_zero_of_mul (ea ▸ pow_ne_zero 13 hn' :
    (w:ZMod p)*A ≠ 0)
  have rb : rayOK p k ((z:ZMod p)*B/((w:ZMod p)*A)) := by
    rw [eb,ea,← div_pow]
    exact ray_pow e _
  have rt : rayOK p k ((C:ZMod p)/((w:ZMod p)*A)) := by
    rw [ec,ea,← div_pow]
    exact ray_pow e _
  have hs : (z:ZMod p)*B/((w:ZMod p)*A) =
      (z:ZMod p)*(-1/(w:ZMod p)-(C:ZMod p)/((w:ZMod p)*A)) := by
    field_simp
    linear_combination (z:ZMod p)*ee
  rw [hs] at rb
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · push_cast at rb rt
    exact (stop _).1 rt (by simpa using rb)
  · push_cast at rb rt
    exact (stop _).2 rt rb
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in

theorem Weighted13.large {A B C w z a : ℤ} (h : Weighted13 A B C w z)
    (ha : w*A=a^13) (hA : A ≠ 0) : 2^249 ≤ A.natAbs := by
  have hw : w=1728 ∨ w=64 := h.2.1.imp And.left And.left
  have h53 := h.dvd ha (by decide : 13*4=53-1) block53 (by rcases hw with rfl|rfl <;> decide)
  have h79 := h.dvd ha (by decide : 13*6=79-1) block79 (by rcases hw with rfl|rfl <;> decide)
  have h131 := h.dvd ha (by decide : 13*10=131-1) block131 (by rcases hw with rfl|rfl <;> decide)
  have h2 : (2:ℤ) ∣ a := by
    apply (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs)).dvd_of_dvd_pow (n:=13)
    rw [← ha]
    exact dvd_mul_of_dvd_left (by rcases hw with rfl|rfl <;> decide) _
  have hbig : (2*53*79*131:ℤ) ∣ a :=
    (show IsCoprime (2*53*79:ℤ) 131 by rw [Int.isCoprime_iff_gcd_eq_one]; decide).mul_dvd
      ((show IsCoprime (2*53:ℤ) 79 by rw [Int.isCoprime_iff_gcd_eq_one]; decide).mul_dvd
        ((show IsCoprime (2:ℤ) 53 by rw [Int.isCoprime_iff_gcd_eq_one]; decide).mul_dvd h2 h53) h79) h131
  have h0 : w ≠ 0 := by omega
  have hn : a ≠ 0 := fun hh => mul_ne_zero h0 hA (ha.trans (by simp [hh]))
  have he := Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (Int.natAbs_dvd_natAbs.mpr hbig)) 13
  rw [← Int.natAbs_pow a,← ha,Int.natAbs_mul w A] at he
  have lb : 1728 * 2^249 ≤ (2*53*79*131:ℤ).natAbs^13 := by decide +kernel
  have up : w.natAbs ≤ 1728 := by omega
  exact le_of_mul_le_mul_left ((lb.trans he).trans (Nat.mul_le_mul_right _ up)) (by decide)

end FNSBridge.Descent
end

/- SplitOrbit13 -/
section
namespace FNSBridge.Descent
variable {A B C P : ℤ}
set_option maxHeartbeats 650000 in

structure Triad13 (A B C : ℤ) : Prop where
  sum : A+B+C=0
  ab : IsCoprime A B
  ac : IsCoprime A C
  bc : IsCoprime B C
set_option maxHeartbeats 650000 in

theorem Triad13.swap (h : Triad13 A B C) : Triad13 A C B :=
  ⟨by rw [add_right_comm];exact h.sum,h.ac,h.ab,h.bc.symm⟩
set_option maxHeartbeats 650000 in

theorem Triad13.rotate (h : Triad13 A B C) : Triad13 B C A :=
  ⟨by linear_combination h.sum,h.bc,h.ab.symm,h.ac.symm⟩
set_option maxHeartbeats 650000 in

private theorem grow {e x y D : ℤ} {n : ℕ} (hc : IsCoprime x y) (hd : e ∣ x) (he : D=e^n) :
    IsCoprime (D*x) y := by
  rw [he]
  exact (hc.of_isCoprime_of_dvd_left hd).pow_left.mul_left hc
set_option maxHeartbeats 650000 in

private theorem heavy {x y : ℤ} (hc : IsCoprime x y) (h2 : 2 ∣ x) (h3 : 3 ∣ x) :
    IsCoprime (1728*x) y := by
  rw [show 1728*x=64*(27*x) by ring]
  exact grow (grow hc h3 (by decide : (27:ℤ)=3^3)) (dvd_mul_of_dvd_right h2 _)
    (by decide : (64:ℤ)=2^6)
set_option maxHeartbeats 650000 in

private theorem large_of_weights {w z : ℤ} (h : Triad13 A B C) (ha : A ≠ 0)
    (hw : (w=1728 ∧ z=1) ∨ (w=64 ∧ z=27))
    (hab : IsCoprime (w*A) (z*B)) (hac : IsCoprime (w*A) C) (hbc : IsCoprime (z*B) C)
    (eq : 1728*(A*B*C)=P^13) : 2^249 ≤ A.natAbs := by
  have he : (w*A)*(z*B)*C=P^13 := by
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linear_combination eq
  have ho : Odd 13 := by decide
  obtain ⟨a,ea⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hab.mul_right hac) ho
    (by rw [← mul_assoc]; exact he : w*A*(z*B*C)=P^13)
  have eb := Int.eq_pow_of_mul_eq_pow_odd_left (hab.symm.mul_right hbc) ho
    (by rw [← mul_assoc,mul_comm (z*B)];exact he : z*B*(w*A*C)=P^13)
  have ec := Int.eq_pow_of_mul_eq_pow_odd_right (hac.mul_left hbc) ho he
  exact (show Weighted13 A B C w z from ⟨h.sum,hw,eb,ec⟩).large ea ha
set_option maxHeartbeats 650000 in

private theorem split_large (h : Triad13 A B C) (ha : A ≠ 0)
    (h2 : 2 ∣ A) (h3 : 3 ∣ B) (eq : 1728*(A*B*C)=P^13) : 2^249 ≤ A.natAbs := by
  have h64 : (64:ℤ)=2^6 := by decide
  have h27 : (27:ℤ)=3^3 := by decide
  exact large_of_weights (w:=64) (z:=27) h ha (.inr ⟨rfl,rfl⟩)
    (grow (grow h.ab.symm h3 h27).symm h2 h64) (grow h.ac h2 h64) (grow h.bc h3 h27) eq
set_option maxHeartbeats 650000 in

theorem Triad13.big_even (h : Triad13 A B C) (ha : A ≠ 0)
    (h2 : 2 ∣ A) (h3 : 3 ∣ A*B*C) (eq : 1728*(A*B*C)=P^13) : 2^249 ≤ A.natAbs := by
  have hp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases hp.dvd_or_dvd h3 with hab|hc
  · rcases hp.dvd_or_dvd hab with hA|hB
    · apply large_of_weights (w:=1728) (z:=1) h ha (.inl ⟨rfl,rfl⟩) _ (heavy h.ac h2 hA) _ eq
      · rw [one_mul]; exact heavy h.ab h2 hA
      · rw [one_mul]; exact h.bc
    exact split_large h ha h2 hB eq
  exact split_large h.swap ha h2 hc (by rw [mul_right_comm A];exact eq)
set_option maxHeartbeats 650000 in

theorem Triad13.lower (h : Triad13 A B C) (hn : A*B*C ≠ 0)
    (h2 : 2 ∣ A) (h3 : 3 ∣ A*B*C) (eq : 1728*(A*B*C)=P^13) :
    2^497 ≤ (A*B*C).natAbs := by
  have ha := h.big_even (left_ne_zero_of_mul (left_ne_zero_of_mul hn)) h2 h3 eq
  have hb := Int.natAbs_pos.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hc := Int.natAbs_pos.mpr (right_ne_zero_of_mul hn)
  have hz : A.natAbs ≤ B.natAbs+C.natAbs := by
    have hh : -A=B+C := by linear_combination -h.sum
    simpa [← hh] using (Int.natAbs_add_le B C)
  have hk : 2^248 ≤ B.natAbs*C.natAbs := by
    have := Nat.mul_le_mul_left B.natAbs hc
    have := Nat.mul_le_mul_right C.natAbs hb
    omega
  rw [mul_assoc,Int.natAbs_mul,Int.natAbs_mul]
  exact (show (2:ℕ)^497=2^249*2^248 by decide +kernel).le.trans (Nat.mul_le_mul ha hk)
set_option maxHeartbeats 650000 in

theorem Triad13.height (h : Triad13 A B C) (hn : A*B*C ≠ 0)
    (h2 : 2 ∣ A*B*C) (h3 : 3 ∣ A*B*C) (eq : 1728*(A*B*C)=P^13) :
    2^497 ≤ (A*B*C).natAbs := by
  have hp : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases hp.dvd_or_dvd h2 with ab|hc
  · rcases hp.dvd_or_dvd ab with ha|hb
    · exact h.lower hn ha h3 eq
    have hh : A*B*C=B*C*A := by ring
    rw [hh] at hn h3 eq ⊢
    exact h.rotate.lower hn hb h3 eq
  have hh : A*B*C=C*A*B := by ring
  rw [hh] at hn h3 eq ⊢
  exact h.rotate.rotate.lower hn hc h3 eq

end FNSBridge.Descent
end
