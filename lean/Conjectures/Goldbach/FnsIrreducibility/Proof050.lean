import Conjectures.Goldbach.FnsIrreducibility.Proof045
import Conjectures.Goldbach.FnsIrreducibility.Proof047
import Conjectures.Goldbach.FnsIrreducibility.Proof048
import Conjectures.Goldbach.FnsIrreducibility.Proof049

/- RichBounds13 -/
section
namespace CubeprimeHeight.Weighted13
def Support (A B : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ A → A.factorization q = 13 ∧ q ∣ B ∨ 23 ≤ A.factorization q

end CubeprimeHeight.Weighted13
namespace FNSBridge.Joint
open Mazur9 CubeprimeHeight CubeprimeHeight.Binary13 CubeprimeHeight.Weighted13
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
set_option maxHeartbeats 750000 in

def Prices (m n : ℕ) (K : ℝ) : Prop :=
  let H := 1.0057*log ((m:ℝ)^3) + 2.16*log (repeated m)
  H ≤ 497*log 2 + K ∧
  (2^152*n^13 ≤ m^3 → m^3 ≤ 2^240*n^13 → H ≤ 465.62*log 2 + K) ∧
  (2^174*n^13 ≤ m^3 → m^3 ≤ 2^270*n^13 → H ≤ 465.56*log 2 + K)
set_option maxHeartbeats 750000 in

theorem rich_bounds {x y z : ℤ} (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2=y^3+z^13)
    {B v : ℕ} {U : ℝ} (hb : B ∣ z.natAbs) (h2 : 2 ∣ B)
    (supp : ∀ q : ℕ, q.Prime → z.natAbs.factorization q = 1 → q ∣ B)
    (hv : 1 ≤ v) (hd : 2^v ∣ z.natAbs) (cap : U+5/24 ≤ 3/2)
    (slope : 24*U+5 ≤ 13*(v:ℝ)-6)
    (h3 : 3 ∣ z.natAbs) {T : ℝ} (ht : T = 0 ∨ (3^2 ∣ z.natAbs ∧ T = 1/3))
    (hlo : 16384*z.natAbs^13 ≤ y.natAbs^3) (hmin : 2^300 ≤ y.natAbs^3) :
    Prices y.natAbs z.natAbs (60*((5/24)*log B - (U+5/24)*log 2 - T*log 3)) := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hBp := Nat.pos_of_dvd_of_pos hb hz'
  have hs : Support (z.natAbs^13) B := by
    intro q hq hdiv
    have hpos := hq.factorization_pos_of_dvd hz'.ne' (hq.dvd_of_dvd_pow hdiv)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases h : z.natAbs.factorization q = 1
    · exact Or.inl ⟨by omega,supp q hq h⟩
    exact Or.inr (by omega)
  have hval : 13*(v:ℝ) ≤ ((z.natAbs^13).factorization 2 : ℝ) := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hz'.ne').mp hd
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left 13 h
  have cred : Credit13 (z.natAbs^13) B U := by
    refine ⟨by linarith [show (1:ℝ) ≤ v by exact_mod_cast hv],cap,by linarith,?_,by norm_num,?_⟩
    · exact_mod_cast Nat.Prime.factorization_pos_of_dvd Nat.prime_two hBp.ne' h2
    intro p C hn
    have hd' := Nat.dvd_of_factorization_pos (show (z.natAbs^13).factorization p.val ≠ 0 by
      intro h; exact hn (by unfold C; rw [h,Nat.cast_zero]))
    unfold deficit C
    refine max_le ?_ (by positivity)
    rcases hs p.val p.property hd' with ⟨h,h'⟩|h
    · have he' : (1:ℝ) ≤ B.factorization p.val := by
        exact_mod_cast p.property.factorization_pos_of_dvd hBp.ne' h'
      rw [h,Nat.cast_ofNat]
      linarith
    have hC : (23:ℝ) ≤ (z.natAbs^13).factorization p.val := by exact_mod_cast h
    exact (by linarith : 18-(((z.natAbs^13).factorization p.val):ℝ) ≤ 0).trans (by positivity)
  obtain ⟨_,_,hh⟩ := input13 (by decide : 0 < 13) hz hyz he
  have hg := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨b,c,hy',hc,hf⟩ := normalize23 hh ((Full.pow hz' 13).mono (by decide))
  have sav : Credit13 c.natAbs B U := by rwa [hc]
  have h3z : 3 ∣ c.natAbs := by rw [hc]; exact dvd_pow h3 (by decide)
  have ht' : T = 0 ∨ (26 ≤ (c.natAbs.factorization 3 : ℝ) ∧ T = 1/3) := by
    rcases ht with ha | ⟨h9,ha⟩
    · exact Or.inl ha
    refine Or.inr ⟨?_,ha⟩
    have hv3 := (Nat.prime_three.pow_dvd_iff_le_factorization hz'.ne').mp h9
    rw [hc,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left 13 hv3
  have big : 150 ≤ log ((b.natAbs:ℝ)^3) := by
    rw [hy']
    have hlog := log_le_log (by positivity : (0:ℝ) < 2^300)
      (show (2:ℝ)^300 ≤ (y.natAbs:ℝ)^3 by exact_mod_cast hmin)
    rw [log_pow,Nat.cast_ofNat] at hlog
    linarith only [hlog,log_two_gt_d9]
  have p := richRough hg hf sav h3z ht' big
  have q := richFar hg hf sav h3z ht' big
  have r := richWide hg hf sav h3z ht' big
  rw [hc,hy'] at p q r
  exact ⟨p hlo,q,r⟩

end FNSBridge.Joint
end
