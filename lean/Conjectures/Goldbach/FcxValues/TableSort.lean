import Conjectures.Goldbach.FcxValues.TableProof
import Conjectures.Goldbach.FctBalanced.BConjecture

/-
SPDX-License-Identifier: Apache-2.0
Beal eliminates the cases without a square.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

structure CaseData (x a y b z c : ℕ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  ha : 2 ≤ a
  hb : 2 ≤ b
  hc : 2 ≤ c
  hxB : x^a ≤ B
  hyB : y^b ≤ B
  hzB : z^c ≤ B
  hyp : a*b+b*c+c*a < a*b*c
  co : (x^a).Coprime (y^b)
  wrong : bad (x^a) (y^b) (z^c)

variable {x a y b z c : ℕ}
theorem CaseData.flip (d : CaseData x a y b z c) : CaseData y b x a z c := by
  refine ⟨d.hy,d.hx,d.hz,d.hb,d.ha,d.hc,d.hyB,d.hxB,d.hzB,?_,d.co.symm,bad_flip d.wrong⟩
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using d.hyp

theorem CaseData.rev (d : CaseData x a y b z c) : CaseData x a z c y b := by
  refine ⟨d.hx,d.hz,d.hy,d.ha,d.hc,d.hb,d.hxB,d.hzB,d.hyB,?_,bad_cop d.wrong d.co,bad_rev d.wrong⟩
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using d.hyp

theorem CaseData.sorted (d : CaseData x a y b z c) (hs : suite) (hab : a ≤ b) (hbc : b ≤ c) :
    False := by
  have ha := d.ha
  have ht := d.hyp
  have hyz := d.flip.rev.co
  have hb : 3 ≤ b := by
    by_contra! h
    have h1 : a = 2 := by omega
    have h2 : b = 2 := by omega
    rw [h1,h2] at ht; omega
  have hc : 4 ≤ c := by
    by_contra! h
    have h1 : b = 3 := by omega
    have h2 : c = 3 := by omega
    rw [h1,h2] at ht; omega
  have ha₂ : a ≤ 2 := by
    by_contra! ha₃
    have hb₃ : 3 ≤ b := by omega
    have hc₃ : 3 ≤ c := by omega
    have absurd {u v w i j k : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
        (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) (h : u^i + v^j = w^k)
        (co : (u^i).Coprime (v^j)) : False := by
      obtain ⟨p,hp,hpu,hpv,_⟩ := OAI.NumberTheory.Beal.imbalanced_beal u v w i j k
        hu hv hw hi hj hk h
      have hd := Nat.dvd_gcd (dvd_pow hpu (show i ≠ 0 by omega))
        (dvd_pow hpv (show j ≠ 0 by omega))
      rw [co.gcd_eq_one] at hd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
    rcases d.wrong with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
    · exact absurd d.hy d.hz d.hx hb₃ hc₃ ha₃ he.symm hyz
    · exact absurd d.hx d.hz d.hy ha₃ hc₃ hb₃ he.symm d.rev.co
    exact absurd d.hx d.hy d.hz ha₃ hb₃ hc₃ he.symm d.co
  refine run_all hs ha ha₂ hb hbc hc ?_ d.hx d.hy d.hz d.hyB d.hzB hyz d.wrong
  intro he he'
  rw [he,he'] at ht; omega

theorem CaseData.impossible (d : CaseData x a y b z c) (hs : suite) : False := by
  rcases le_total a b with hab|hab
  · rcases le_total b c with hbc|hbc
    · exact d.sorted hs hab hbc
    rcases le_total a c with hac|hac
    · exact d.rev.sorted hs hac hbc
    exact d.rev.flip.sorted hs hac hab
  · rcases le_total a c with hac|hac
    · exact d.flip.sorted hs hab hac
    rcases le_total b c with hbc|hbc
    · exact d.flip.rev.sorted hs hbc hac
    exact d.flip.rev.flip.sorted hs hbc hab

theorem finish (hs : suite) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ht : a*b+b*c+c*a < a*b*c)
    (hco : x.Coprime y) (hxy : x^a ≤ y^b) (he : x^a + y^b = z^c)
    (hzB : z^c ≤ B) : (x^a,y^b,z^c) ∈ table := by
  by_contra hn
  have bad0 : bad (x^a) (y^b) (z^c) := by
    refine .inr (.inr ⟨he.symm,?_⟩)
    simp [good,min_eq_left hxy,max_eq_right hxy,hn]
  exact CaseData.impossible ⟨hx,hy,hz,ha,hb,hc,by omega,by omega,hzB,ht,hco.pow a b,bad0⟩ hs

end ValueCheck
