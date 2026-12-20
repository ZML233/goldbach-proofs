import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.DyadicPrimePartition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UniformHyperbolaBlock

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TruncatedPrimeHyperbola.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def truncatedPrimeHyperbola (b c : ℕ → ℂ) (N Z : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z < p),
    ∑ m ∈ Ioc Z (N/p), b p*c m*additivePhase (θ*p*m)

theorem truncated_prime_hyperbola_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (b c : ℕ → ℂ) (N Z H q a : ℕ),
    0 < N → 0 < Z → 0 < H → 0 < q → a.Coprime q →
    (∀ p, p.Prime → ‖b p‖ ≤ Real.log p) → (∀ m, ‖c m‖ ≤ 1) →
    ‖truncatedPrimeHyperbola b c N Z ((a:ℝ)/q)‖ ≤
      (1+Real.log N/Real.log 2)*(N:ℝ)*
        (Real.log 4*(2/(H:ℝ)+2/(Z:ℝ)) + H*Real.sqrt
          (C*rationalHyperbolaBudget N Z (Real.log (2*(N:ℝ))) q)) := by
  classical
  obtain ⟨C,hC,hblock⟩ := uniform_prime_hyperbola_block_bound
  refine ⟨C,hC,?_⟩
  intro b c N Z H q a hN hZ hH hq ha hb hc
  let P := (Nat.primesLE (N/Z)).filter (fun p => Z < p)
  let J := Nat.log 2 N+1
  let T := (N:ℝ)*(Real.log 4*(2/(H:ℝ)+2/(Z:ℝ)) + H*Real.sqrt
    (C*rationalHyperbolaBudget N Z (Real.log (2*(N:ℝ))) q))
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hZR : (0:ℝ) < Z := by exact_mod_cast hZ
  have hL : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg (by
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hcover (p : ℕ) (hp : p ∈ P) : Z < p ∧ p ≤ 2^J*Z := by
    obtain ⟨hp0,hpZ⟩ := mem_filter.mp hp
    refine ⟨hpZ,?_⟩
    exact (Nat.mem_primesLE.mp hp0).1.trans
      ((Nat.div_le_self N Z).trans (dyadic_cover_integer N Z hZ))
  have he := sum_dyadic_blocks P
    (fun p => ∑ m ∈ Ioc Z (N/p), b p*c m*additivePhase ((a:ℝ)/q*p*m)) Z J hcover
  unfold truncatedPrimeHyperbola
  change ‖∑ p ∈ P, _‖ ≤ _
  rw [he]
  have hsum : ‖∑ j ∈ range J, ∑ p ∈ P.filter
      (fun p => 2^j*Z < p ∧ p ≤ 2^(j+1)*Z),
      ∑ m ∈ Ioc Z (N/p), b p*c m*additivePhase ((a:ℝ)/q*p*m)‖ ≤ (J:ℝ)*T := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range J, T := by
        apply sum_le_sum
        intro j hj
        let W := 2^j*Z
        let S := P.filter (fun p => W < p ∧ p ≤ 2*W)
        have heS : P.filter (fun p => 2^j*Z < p ∧ p ≤ 2^(j+1)*Z) = S := by
          dsimp [S,W]
          congr 2
          funext p
          rw [pow_succ]
          ring_nf
        rw [heS]
        by_cases hS : S=∅
        · simpa [hS] using hT
        obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hS
        obtain ⟨hpP,hpW,hpQ⟩ := mem_filter.mp hp
        obtain ⟨hpPrime,hpZ⟩ := mem_filter.mp hpP
        have hpNZ := (Nat.mem_primesLE.mp hpPrime).1
        have hW0 : 0 < W := Nat.mul_pos (pow_pos (by norm_num) j) hZ
        have hZW : Z ≤ W := by
          dsimp [W]
          exact Nat.le_mul_of_pos_left Z (pow_pos (by norm_num) j)
        have hWN : W ≤ N := hpW.le.trans (hpNZ.trans (Nat.div_le_self N Z))
        have hQU : ((2*W:ℕ):ℝ)*((N/W:ℕ):ℝ) ≤ 2*(N:ℝ) := by
          have hh : (2*W)*(N/W) ≤ 2*N := by
            simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (Nat.mul_div_le N W)
          exact_mod_cast hh
        have hU : ((N/W:ℕ):ℝ) ≤ (N:ℝ)/Z := by
          exact (nat_div_cast_le N W hW0).trans
            (div_le_div_of_nonneg_left hNR.le hZR (by exact_mod_cast hZW))
        have hQZ : ((2*W:ℕ):ℝ) ≤ 2*(N:ℝ)/Z := by
          have hwN : (W:ℝ) ≤ ((N/Z:ℕ):ℝ) := by exact_mod_cast hpW.le.trans hpNZ
          have hw := hwN.trans (nat_div_cast_le N Z hZ)
          push_cast
          calc
            2*(W:ℝ) ≤ 2*((N:ℝ)/Z) := mul_le_mul_of_nonneg_left hw (by norm_num)
            _ = _ := by ring
        have hlog : Real.log ((2*W:ℕ):ℝ) ≤ Real.log (2*(N:ℝ)) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast Nat.mul_le_mul_left 2 hWN
        have hPS (r : ℕ) (hr : r ∈ S) : r.Prime ∧ r ≤ 2*W := by
          obtain ⟨hrP,hrW,hrQ⟩ := mem_filter.mp hr
          exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hrP).1).2,hrQ⟩
        have hM (r : ℕ) (hr : r ∈ S) : Z ≤ N/r ∧ N/r ≤ N/W := by
          obtain ⟨hrP,hrW,hrQ⟩ := mem_filter.mp hr
          have hrPrime := (Nat.mem_primesLE.mp (mem_filter.mp hrP).1).2
          have hrNZ := (Nat.mem_primesLE.mp (mem_filter.mp hrP).1).1
          constructor
          · apply (Nat.le_div_iff_mul_le hrPrime.pos).mpr
            have hh := (Nat.le_div_iff_mul_le hZ).mp hrNZ
            simpa [mul_comm] using hh
          · apply (Nat.le_div_iff_mul_le hW0).mpr
            exact (Nat.mul_le_mul_left (N/r) hrW.le).trans (Nat.div_mul_le_self N r)
        exact hblock S (fun p => N/p) b c Z (N/W) H (2*W) q a
          N Z (Real.log (2*(N:ℝ))) hH (by omega) hq ha hNR hZR hL hlog hQU hU hQZ
          hPS hM (fun p hp => hb p (hPS p hp).1) hc
      _ = _ := by simp
  apply hsum.trans
  have hj := mul_le_mul_of_nonneg_right (dyadic_block_count_le N) hT
  convert hj using 1
  dsimp [J,T]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeHyperbolaDeletion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma prime_hyperbola_small_m_reindex {R : Type*} [AddCommMonoid R]
    (G : ℕ → ℕ → R) (N Z : ℕ) :
    (∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (min Z (N/p)), G p m) =
      ∑ m ∈ Ioc 0 Z, ∑ p ∈ Nat.primesLE (N/m), G p m := by
  have he (p : ℕ) (hp : p ∈ Nat.primesLE N) :
      (Ioc 0 (min Z (N/p))) = (Ioc 0 Z).filter (fun m => p*m ≤ N) := by
    ext m
    simp only [mem_Ioc,mem_filter,le_min_iff]
    have hp0 := (Nat.mem_primesLE.mp hp).2.pos
    constructor
    · rintro ⟨hm0,hmZ,hmN⟩
      exact ⟨⟨hm0,hmZ⟩,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp0).mp hmN⟩
    · rintro ⟨⟨hm0,hmZ⟩,hmN⟩
      exact ⟨hm0,hmZ,(Nat.le_div_iff_mul_le hp0).mpr (by simpa [mul_comm] using hmN)⟩
  calc
    _ = ∑ p ∈ Nat.primesLE N, ∑ m ∈ (Ioc 0 Z).filter (fun m => p*m ≤ N), G p m := by
      apply sum_congr rfl
      intro p hp
      rw [he p hp]
    _ = ∑ m ∈ Ioc 0 Z, ∑ p ∈ (Nat.primesLE N).filter (fun p => p*m ≤ N), G p m := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      congr 1
      ext p
      simp only [mem_filter,Nat.mem_primesLE]
      have hm0 := (mem_Ioc.mp hm).1
      constructor
      · rintro ⟨⟨hpN,hp⟩,hprod⟩
        exact ⟨(Nat.le_div_iff_mul_le hm0).mpr hprod,hp⟩
      · rintro ⟨hpM,hp⟩
        exact ⟨⟨hpM.trans (Nat.div_le_self N m),hp⟩,(Nat.le_div_iff_mul_le hm0).mp hpM⟩

lemma interval_sum_small_large {R : Type*} [AddCommMonoid R]
    (G : ℕ → R) (M Z : ℕ) :
    (∑ m ∈ Ioc 0 M, G m) =
      (∑ m ∈ Ioc 0 (min Z M), G m) + ∑ m ∈ Ioc Z M, G m := by
  have he : Ioc (min Z M) M = Ioc Z M := by
    ext m
    simp only [mem_Ioc]
    omega
  rw [←he]
  exact (sum_Ioc_consecutive G (Nat.zero_le _) (min_le_right Z M)).symm

lemma prime_hyperbola_split {R : Type*} [AddCommMonoid R]
    (G : ℕ → ℕ → R) (N Z : ℕ) (hZN : Z ≤ N) (hZ : 0 < Z) :
    (∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (N/p), G p m) =
      (∑ p ∈ Nat.primesLE Z, ∑ m ∈ Ioc 0 (N/p), G p m) +
      (∑ m ∈ Ioc 0 Z, ∑ p ∈ Nat.primesLE (N/m), if Z < p then G p m else 0) +
      ∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z < p),
        ∑ m ∈ Ioc Z (N/p), G p m := by
  classical
  let P := (Nat.primesLE N).filter (fun p => Z < p)
  have hsmall : (Nat.primesLE N).filter (fun p => ¬ Z < p) = Nat.primesLE Z := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,not_lt]
    constructor
    · rintro ⟨⟨hpN,hp⟩,hpZ⟩
      exact ⟨hpZ,hp⟩
    · rintro ⟨hpZ,hp⟩
      exact ⟨⟨hpZ.trans hZN,hp⟩,hpZ⟩
  have hs := sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p => Z < p)
    (fun p => ∑ m ∈ Ioc 0 (N/p), G p m)
  rw [hsmall] at hs
  have hsplit : (∑ p ∈ P, ∑ m ∈ Ioc 0 (N/p), G p m) =
      (∑ p ∈ P, ∑ m ∈ Ioc 0 (min Z (N/p)), G p m) +
      ∑ p ∈ P, ∑ m ∈ Ioc Z (N/p), G p m := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    exact interval_sum_small_large (G p) (N/p) Z
  have hfirst : (∑ p ∈ P, ∑ m ∈ Ioc 0 (min Z (N/p)), G p m) =
      ∑ m ∈ Ioc 0 Z, ∑ p ∈ Nat.primesLE (N/m), if Z < p then G p m else 0 := by
    rw [←prime_hyperbola_small_m_reindex]
    dsimp [P]
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    split_ifs <;> simp
  have htail : (∑ p ∈ P, ∑ m ∈ Ioc Z (N/p), G p m) =
      ∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z < p), ∑ m ∈ Ioc Z (N/p), G p m := by
    symm
    apply sum_subset
    · intro p hp
      obtain ⟨hpNZ,hpZ⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hpNZ).1.trans (Nat.div_le_self N Z),(Nat.mem_primesLE.mp hpNZ).2⟩,hpZ⟩
    · intro p hp hn
      have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hlarge : N/Z < p := by
        by_contra h
        apply hn
        exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hprime⟩,(mem_filter.mp hp).2⟩
      have hNp : N/p ≤ Z := by
        by_contra hnZ
        have hh := (Nat.le_div_iff_mul_le hprime.pos).mp (show Z+1 ≤ N/p by omega)
        have hpZ : N < p*Z := (Nat.div_lt_iff_lt_mul hZ).mp hlarge
        nlinarith
      have hempty : Ioc Z (N/p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro m hm
        have hh := mem_Ioc.mp hm
        omega
      rw [hempty,sum_empty]
  rw [←hs]
  change _ = _
  rw [show (∑ p ∈ (Nat.primesLE N).filter (fun p => Z < p), ∑ m ∈ Ioc 0 (N/p), G p m) =
    (∑ p ∈ P, ∑ m ∈ Ioc 0 (N/p), G p m) from rfl,hsplit,hfirst,htail]
  ac_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RationalPrimeHyperbola.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma prime_phase_coefficient_bound (b c : ℕ → ℂ) (θ : ℝ)
    (hb : ∀ p, p.Prime → ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1)
    (p m : ℕ) (hp : p.Prime) :
    ‖b p*c m*additivePhase (θ*p*m)‖ ≤ Real.log p := by
  rw [norm_mul,norm_mul,norm_additivePhase,mul_one]
  exact (mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)).trans (by simpa using hb p hp)

theorem full_prime_hyperbola_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (b c : ℕ → ℂ) (N Z H q a : ℕ),
    0 < N → 0 < Z → Z ≤ N → 0 < H → 0 < q → a.Coprime q →
    (∀ p, p.Prime → ‖b p‖ ≤ Real.log p) → (∀ m, ‖c m‖ ≤ 1) →
    ‖∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (N/p),
      b p*c m*additivePhase ((a:ℝ)/q*p*m)‖ ≤
      2*N*Real.log 4*(1+Real.log Z) +
      (1+Real.log N/Real.log 2)*(N:ℝ)*
        (Real.log 4*(2/(H:ℝ)+2/(Z:ℝ)) + H*Real.sqrt
          (C*rationalHyperbolaBudget N Z (Real.log (2*(N:ℝ))) q)) := by
  obtain ⟨C,hC,htail⟩ := truncated_prime_hyperbola_bound
  refine ⟨C,hC,?_⟩
  intro b c N Z H q a hN hZ hZN hH hq ha hb hc
  let G := fun p m : ℕ => b p*c m*additivePhase ((a:ℝ)/q*p*m)
  have hp : ‖∑ p ∈ Nat.primesLE Z, ∑ m ∈ Ioc 0 (N/p), G p m‖ ≤
      N*Real.log 4*(1+Real.log Z) := by
    apply small_prime_bilinear_norm_le
    intro p hp m hm
    exact prime_phase_coefficient_bound b c _ hb hc p m (Nat.mem_primesLE.mp hp).2
  have hm : ‖∑ m ∈ Ioc 0 Z, ∑ p ∈ Nat.primesLE (N/m), if Z<p then G p m else 0‖ ≤
      N*Real.log 4*(1+Real.log Z) := by
    apply small_integer_bilinear_norm_le (fun p m => if Z<p then G p m else 0)
    intro m hm p hp
    split_ifs
    · exact prime_phase_coefficient_bound b c _ hb hc p m (Nat.mem_primesLE.mp hp).2
    · simpa only [norm_zero] using Real.log_natCast_nonneg p
  have he := prime_hyperbola_split G N Z hZN hZ
  change ‖∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (N/p), G p m‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have ht := htail b c N Z H q a hN hZ hH hq ha hb hc
  change ‖∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z<p), ∑ m ∈ Ioc Z (N/p), G p m‖ ≤ _ at ht
  have hsum := add_le_add (add_le_add hp hm) ht
  convert hsum using 1
  ring

end JointDickman

end OAI

end
