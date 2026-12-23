import Conjectures.LonelyRunner.BsplineLinearExpSieveAssembly
import Conjectures.LonelyRunner.BsplineLinearlyExponentialHeightBound
import Conjectures.LonelyRunner.ExactRatioTwoLacunaryAndSmallSpeed
import Conjectures.LonelyRunner.RationalAttainmentAndZonotopeDuality
import Conjectures.LonelyRunner.GeneralLacunaryAndPrejumpEliminations
import Conjectures.LonelyRunner.ReducedDenominatorTest
import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd
import Conjectures.LonelyRunner.GeneralCodivisorAndSubtwoLacunary
import Conjectures.LonelyRunner.MssZonotopeBinomialVelocityCeiling

open Conjectures.LonelyRunner

set_option maxHeartbeats 1800000 in
theorem Conjectures.LonelyRunner.WaveFourBinomialSieveAssembly : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let TightCoreW3 (n : ℕ) (w : Fin n → ℕ) : Prop :=
    let N : ℕ := n + 1
    let H : ℕ := 2 * n ^ 4
    StrictMono w ∧ (∀ j : Fin n, 0 < w j) ∧
    Finset.univ.gcd w = 1 ∧
    (∃ i j : Fin n, i.val + 1 = j.val ∧ w j < 2 * w i) ∧
    (∀ D : ℕ, 2 ≤ D → D ≤ 2 * N → (∀ j : Fin n, w j % D ≠ 0) →
      N < D ∧ ∀ b : ℕ, 0 < b → b < D → Nat.Coprime b D →
        ∃ j : Fin n, w j % D = b ∨ w j % D = D - b) ∧
    (∀ (p a : ℕ) (last : Fin n),
      (∀ j : Fin n, j ≤ last) →
      p.Prime → N < p → p < 2 * N →
      (∀ j : Fin n, w j % p ≠ 0) →
      (a * w last) % p = 1 →
      let m : ℕ := if 2 * p ≤ 3 * N then 2 else 3
      ∃ j : Fin n, j ≠ last ∧ ρ ((a : ℝ) * (w j : ℝ) / (p : ℝ)) < (m : ℝ) / (p : ℝ)) ∧
    (∀ (p : ℕ) (last : Fin n),
      (∀ j : Fin n, j ≤ last) → p.Prime → p < 2 * N → p - N / 2 ≤ w last) ∧
    (∀ (first last : Fin n),
      (∀ j : Fin n, first ≤ j) → (∀ j : Fin n, j ≤ last) →
      w last ≤ 2 * N - 2 → w first = 1) ∧
    (let V : Submodule ℚ (Fin n → ℚ) :=
      Submodule.span ℚ {y : Fin n → ℚ | ∃ z : Fin n → ℤ,
        (∀ j : Fin n, (z j).natAbs ≤ H) ∧
        (∑ j : Fin n, z j * (w j : ℤ)) = 0 ∧
        ∀ j : Fin n, y j = (z j : ℚ)}
     Module.finrank ℚ V = n - 1) ∧
    (∀ j : Fin n, w j ≤ (2 * n ^ 5) ^ (n - 1))
  let TightCoreW4 (n : ℕ) (w : Fin n → ℕ) : Prop :=
    let N : ℕ := n + 1
    TightCoreW3 n w ∧
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty, T.gcd w) ≤
      (Nat.choose N 2) ^ (n - 1) ∧
    (∀ (prev last : Fin n), prev.val + 1 = last.val → (∀ j : Fin n, j ≤ last) →
      w last < n * w prev) ∧
    (∀ (k : ℕ) (k_prev : Fin n), 1 ≤ k → k < n → n ≤ 2 * k → k_prev.val + 1 = k →
      (((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (n : ℝ) + 1)) /
        (((k : ℝ) + 1) * (N : ℝ) * (w k_prev : ℝ)) ≤
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val),
        (1 : ℝ) / (w j : ℝ)) ∧
    (∀ (k : ℕ) (k_prev : Fin n), 1 ≤ k → k < n → k_prev.val + 1 = k →
      2 * (n - k) *
        ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val)).gcd w <
        (k + 1) * N * w k_prev) ∧
    (∀ (S : Finset (Fin n)) (g : ℕ), S.Nonempty → S ≠ Finset.univ → 2 ≤ g →
      (∀ j : Fin n, j ∉ S → g ∣ w j) →
      g ≤ ∑ i ∈ S, Nat.gcd g (w i) * ((2 * (g / Nat.gcd g (w i)) + n) / N)) ∧
    (48 ≤ N → ∃ i j : Fin n, i.val + 1 = j.val ∧ 10 * w j < 19 * w i)
  let B1Real : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, TightCoreW4 n w →
      ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((w j : ℝ) * t)
  let B1Rat : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, TightCoreW4 n w →
      ∃ (i j : Fin n) (m : ℕ), 1 ≤ m ∧ m < w i + w j ∧
        ∀ k : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((m : ℝ) * (w k : ℝ) / ((w i : ℝ) + (w j : ℝ)))
  let B1Zon : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, TightCoreW4 n w →
      ∀ (U : ((Fin n → ℤ) →ₗ[ℤ] (Fin (n - 1) → ℤ))),
        Function.Surjective U →
        (∀ x : Fin n → ℤ, (U x = 0 ↔ ∃ c : ℤ, ∀ j : Fin n, x j = c * (w j : ℤ))) →
        ∃ (lam : Fin n → ℝ) (y : Fin (n - 1) → ℤ),
          (∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ lam j ∧ lam j ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ)) ∧
          ∀ r : Fin (n - 1),
            (∑ j : Fin n, lam j * (U (Pi.single j 1) r : ℝ)) = (y r : ℝ)
  let Wave3B1 : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, TightCoreW3 n w →
      ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((w j : ℝ) * t)
  exact
    (B1Real →
      (∀ (N : ℕ), 2 ≤ N → ∀ v : Fin N → ℝ, Function.Injective v →
        ∀ i : Fin N, ∃ t : ℝ, 0 < t ∧
          ∀ j : Fin N, j ≠ i → 1 / (N : ℝ) ≤ ρ ((v j - v i) * t)) ∧
      Wave3B1) ∧
    (B1Real ↔ B1Rat) ∧
    (B1Real ↔ B1Zon)) := by
  classical
  intro ρ Core3 Core4 R Q Z Old
  obtain ⟨twice,prime,slow⟩ := ExactRatioTwoLacunaryAndSmallSpeed
  obtain ⟨rat,zon⟩ := RationalAttainmentAndZonotopeDuality
  have ceiling := MssZonotopeBinomialVelocityCeiling.2
  obtain ⟨shift,_,_,_,sparse⟩ := GeneralCodivisorAndSubtwoLacunary
  have hv {n} (hn : 2 ≤ n) : 1 / ((n+1:ℕ) : ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ n+1 by omega))
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro solve
    have all (M : ℕ) (hM : 2 ≤ M) (w : Fin (M-1) → ℕ)
        (mono : StrictMono w) (pos : ∀ i, 0 < w i) (hg : Finset.univ.gcd w = 1) :
        ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / (M:ℝ) ≤ ρ ((w j:ℝ)*t) := by
      induction M using Nat.strong_induction_on with
      | ind M ih =>
        cases M with
        | zero => omega
        | succ n =>
          have dbl (cond : ∀ i j : Fin n, i.val + 1 = j.val → 2*w i ≤ w j) :
              ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / ((n+1:ℕ):ℝ) ≤ ρ ((w j:ℝ)*t) :=
            twice n (by omega) (fun i => (w i:ℝ)) (fun i => by exact_mod_cast pos i)
              (fun i j e => by exact_mod_cast cond i j e)
          by_cases hn : 2 ≤ n
          · by_contra bad
            have ht := BsplineLinearlyExponentialHeightBound n hn
              (fun m hm ml => ih m (by omega) hm) w mono pos hg bad
            obtain ⟨jump,block,period⟩ := TopHalfBlockGapAndFullPeriodGcd n hn
              (fun m hm ml => ih m (by omega) hm) w mono pos
            have size := ceiling n hn (fun m hm ml => ih m (by omega) hm) w mono pos hg bad
            apply bad
            refine solve n hn w ⟨⟨mono,pos,hg,?_,?_,?_,?_,?_,ht.1,ht.2⟩,size,?_,?_,?_,?_,?_⟩
            · by_contra! e
              exact bad (dbl e)
            · intro D hd hD h0
              have ex : ¬ ∃ a : ℕ, 0 < a ∧ a < D ∧ Nat.Coprime a D ∧
                  ∀ i, 1/((n+1:ℕ):ℝ) ≤ ρ ((w i:ℝ)*a/D) := by
                rintro ⟨a,ha,_,_,g⟩
                exact bad ⟨a/(D:ℝ),by positivity,fun i => by rw [←mul_div_assoc]; exact g i⟩
              have no := mt (ReducedDenominatorTest (n+1) D hM hd hD w pos).mpr ex
              constructor
              · exact lt_of_not_ge (fun l => no ⟨h0,Or.inl l⟩)
              · intro b hb hb' cop
                by_contra! fail
                exact no ⟨h0,Or.inr ⟨b,hb,hb',cop,fail⟩⟩
            · intro p a last hl _ hP hp nz h1
              dsimp only
              by_contra! fail
              exact bad ((GeneralLacunaryAndPrejumpEliminations n hn w mono pos).2.2
                p a last hl hP hp nz h1 fail)
            · intro p last hl pp hp
              exact le_of_not_gt (fun e => bad (prime n hn p last pp hp hl w mono pos e))
            · intro first last hf hl e
              have s : ¬2 ≤ w first := fun l => bad
                ⟨1/(2*((n+1:ℕ):ℝ)),by positivity,slow n hn first last hf hl w mono l e⟩
              have := pos first
              omega
            · intro prev last adj max'
              exact lt_of_not_ge (fun e => bad (jump prev last adj max' e))
            · intro k kp hk kn mid adj
              exact le_of_not_gt (fun e => bad (block k kp hk kn mid adj e))
            · intro k kp hk kn adj
              exact lt_of_not_ge (fun e => bad (period k kp hk kn adj e))
            · intro S g ne prop lg dv
              exact le_of_not_gt (fun e => bad (shift n hn (fun m hm ml => ih m (by omega) hm)
                w mono pos S g ne prop lg dv e))
            · intro large
              by_contra! h
              exact bad (sparse n (by omega) (fun i => (w i:ℝ))
                (fun i => by exact_mod_cast pos i) (fun i j he => by exact_mod_cast h i j he))
          · exact dbl (by intro i j h; omega)
    have prev : Old := by
      intro n hn w h
      exact all (n+1) (by omega) w h.1 h.2.1 h.2.2.1
    exact ⟨(BsplineLinearExpSieveAssembly.1 prev).1,prev⟩
  · intro real n hn w h
    exact (rat n (by omega) w h.1.2.1 _).mp (real n hn w h)
  · intro test n hn w h
    exact (rat n (by omega) w h.1.2.1 _).mpr (test n hn w h)
  · intro real n hn w h U hu he
    exact ((zon n hn w h.1.2.1 h.1.2.2.1).2 U hu he _ (by positivity) (hv hn)).mp (real n hn w h)
  · intro test n hn w h
    obtain ⟨⟨U,hu,he⟩,g⟩ := zon n hn w h.1.2.1 h.1.2.2.1
    exact (g U hu he _ (by positivity) (hv hn)).mpr (test n hn w h U hu he)
