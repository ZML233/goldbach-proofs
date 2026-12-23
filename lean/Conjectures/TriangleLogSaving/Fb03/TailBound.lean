import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open Finset Filter
open Real (exp)
open scoped Classical BigOperators

private abbrev MassMul := ∀ {q r u v : ℕ}, 1 ≤ q → 1 ≤ r → 1 ≤ u → 1 ≤ v →
  Nat.Coprime (Nat.lcm q r) (Nat.lcm u v) → mass (q*u) (r*v) = mass q r * mass u v

private abbrev MassPrime := ∀ {p : ℕ}, p.Prime → mass p 1 ≤ 16/(p:ℝ)^2 ∧
  mass 1 p ≤ 16/(p:ℝ)^2 ∧ mass p p ≤ 16/(p:ℝ)^2

private theorem tm_nonneg (q r : ℕ) : 0 ≤ mass q r :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _

private theorem tm_squarefree {q r : ℕ} (h : mass q r ≠ 0) : Squarefree q ∧ Squarefree r := by
  constructor
  · by_contra hq
    exact h (by simp [mass, gram, atom, hq])
  · by_contra hr
    exact h (by simp [mass, gram, atom, hr])

private def encode (a : Finset ℕ) : ℕ := ∏ p ∈ a, p
private def total (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S.powerset, ∑ b ∈ S.powerset, mass (encode a) (encode b)

private theorem encode_info {S a : Finset ℕ} {p : ℕ}
    (hs : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (hps : p ∉ S) (ha : a ∈ S.powerset) :
    1 ≤ encode a ∧ Nat.Coprime p (encode a) ∧ encode (insert p a) = p * encode a := by
  have hsub := mem_powerset.mp ha
  refine ⟨show 0 < encode a from prod_pos fun q hq => (hs q (hsub hq)).pos,
    Nat.coprime_prod_right_iff.mpr ?_, prod_insert (fun h => hps (hsub h))⟩
  intro q hq
  exact (Nat.coprime_primes hp (hs q (hsub hq))).mpr (fun he => hps (he.symm ▸ hsub hq))

private theorem total_insert (hm : MassMul) {S : Finset ℕ} {p : ℕ}
    (hs : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (hps : p ∉ S) :
    total (insert p S) = (1 + mass 1 p + (mass p 1 + mass p p)) * total S := by
  unfold total
  simp_rw [sum_powerset_insert hps]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha₁, ha₂, ha₃⟩ := encode_info hs hp hps ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := encode_info hs hp hps hb
  have hc : Nat.Coprime p (Nat.lcm (encode a) (encode b)) :=
    (ha₂.mul_right hb₂).of_dvd_right (Nat.lcm_dvd_mul _ _)
  have h₁ := hm (q := 1) (r := p) le_rfl hp.pos ha₁ hb₁ (by rwa [Nat.lcm_one_left])
  have h₂ := hm (q := p) (r := 1) hp.pos le_rfl ha₁ hb₁ (by rwa [Nat.lcm_one_right])
  have h₃ := hm (q := p) (r := p) hp.pos hp.pos ha₁ hb₁ (by rwa [Nat.lcm_self])
  rw [one_mul] at h₁ h₂
  rw [ha₃, hb₃, h₁, h₂, h₃]
  ring

private theorem total_bound (hm : MassMul) (hp : MassPrime) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p) :
    total S ≤ exp (∑ p ∈ S, 48 * (1/(p:ℝ)^2)) * mass 1 1 := by
  induction S using Finset.induction_on with
  | empty => simp [total, encode]
  | @insert p S hps ih =>
    have hp' := hs p (mem_insert_self p S)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hb : 1 + mass 1 p + (mass p 1 + mass p p) ≤ exp (48 * (1/(p:ℝ)^2)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      obtain ⟨h₁,h₂,h₃⟩ := hp hp'
      simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
      linarith
    have htot : 0 ≤ total S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => tm_nonneg _ _
    rw [total_insert hm hs' hp' hps, sum_insert hps, Real.exp_add, mul_assoc]
    exact mul_le_mul hb (ih hs') htot (Real.exp_pos _).le

private theorem total_bdd (hm : MassMul) (hp : MassPrime) :
    BddAbove (Set.range (fun N : ℕ => total (Nat.primesLE N))) := by
  let f := fun p : ℕ => (48:ℝ) * (1/(p:ℝ)^2)
  have hf : Summable f :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 48
  refine ⟨exp (∑' p : ℕ, f p) * mass 1 1, ?_⟩
  rintro _ ⟨N,rfl⟩
  refine (total_bound hm hp _ fun _ h => (Nat.mem_primesLE.mp h).2).trans ?_
  apply mul_le_mul_of_nonneg_right _ (tm_nonneg _ _)
  exact Real.exp_le_exp.mpr (hf.sum_le_tsum _ fun _ _ => by positivity)

private def factorPairs (S : Finset ℕ) := S.powerset ×ˢ S.powerset
private def value (z : Finset ℕ × Finset ℕ) := mass (encode z.1) (encode z.2)
private def expandPair (x : ℕ × ℕ) := (x.1.primeFactors, x.2.primeFactors)
private def cut (S : Finset ℕ) := S.powerset.sup encode
private def activePairs (U Q : ℕ) := (Ioc U Q ×ˢ Ioc U Q).filter fun x => mass x.1 x.2 ≠ 0

private theorem total_pairs (S : Finset ℕ) :
    (∑ z ∈ factorPairs S, value z) = total S := sum_product _ _ _

private theorem recover_pair {U Q : ℕ} {x : ℕ × ℕ} (hx : x ∈ activePairs U Q) :
    (encode (expandPair x).1, encode (expandPair x).2) = x := by
  obtain ⟨h₁,h₂⟩ := tm_squarefree (mem_filter.mp hx).2
  exact Prod.ext (Nat.prod_primeFactors_of_squarefree h₁) (Nat.prod_primeFactors_of_squarefree h₂)

private theorem active_sum (U Q : ℕ) :
    (∑ q ∈ Ioc U Q, ∑ r ∈ Ioc U Q, mass q r) =
      ∑ z ∈ (activePairs U Q).image expandPair, value z := by
  have hinj : Set.InjOn expandPair ↑(activePairs U Q) := by
    intro x hx y hy hxy
    exact (recover_pair hx).symm.trans
      ((congrArg (fun z : Finset ℕ × Finset ℕ => (encode z.1, encode z.2)) hxy).trans
        (recover_pair hy))

  calc
    _ = ∑ x ∈ Ioc U Q ×ˢ Ioc U Q, mass x.1 x.2 :=
      (sum_product' _ _ mass).symm
    _ = ∑ x ∈ activePairs U Q, mass x.1 x.2 :=
      (sum_filter_ne_zero (f := fun x : ℕ × ℕ => mass x.1 x.2) (Ioc U Q ×ˢ Ioc U Q)).symm
    _ = ∑ x ∈ activePairs U Q, value (expandPair x) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := recover_pair hx
      unfold value
      rw [show encode (expandPair x).1 = x.1 from congrArg Prod.fst hx',
        show encode (expandPair x).2 = x.2 from congrArg Prod.snd hx']
    _ = _ := (sum_image hinj).symm
private theorem factors_sub {n Q : ℕ} (h : n ≤ Q) :
    n.primeFactors ∈ (Nat.primesLE Q).powerset := by
  refine mem_powerset.mpr fun p hp => Nat.mem_primesLE.mpr ?_
  exact ⟨(Nat.le_of_mem_primeFactors hp).trans h, (Nat.mem_primeFactors.mp hp).1⟩

private theorem active_sub (S : Finset ℕ) (Q T : ℕ) (h : Q ≤ T) :
    (activePairs (cut S) Q).image expandPair ⊆
      factorPairs (Nat.primesLE T) \ factorPairs S := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hq,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨hU,hq⟩ := mem_Ioc.mp hq
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨factors_sub (hq.trans h),
    factors_sub ((mem_Ioc.mp hr).2.trans h)⟩, ?_⟩
  intro hs
  have hle : encode (expandPair x).1 ≤ cut S := le_sup (mem_product.mp hs).1
  exact hU.not_ge ((congrArg Prod.fst (recover_pair hx)).symm.trans_le hle)

private theorem mass_tail_le (N Q : ℕ) :
    (∑ q ∈ Ioc (cut (Nat.primesLE N)) Q,
      ∑ r ∈ Ioc (cut (Nat.primesLE N)) Q, mass q r) + total (Nat.primesLE N) ≤
      total (Nat.primesLE (max N Q)) := by
  have hsub : (Nat.primesLE N).powerset ⊆ (Nat.primesLE (max N Q)).powerset := by
    refine powerset_mono.mpr fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (le_max_left _ _), h₂⟩
  have hpairs : factorPairs (Nat.primesLE N) ⊆ factorPairs (Nat.primesLE (max N Q)) :=
    product_subset_product hsub hsub
  rw [active_sum, ← total_pairs, ← total_pairs, ← sum_sdiff hpairs]
  refine add_le_add ?_ le_rfl
  exact sum_le_sum_of_subset_of_nonneg (active_sub _ _ _ (le_max_right _ _))
    (fun _ _ _ => tm_nonneg _ _)

theorem tail_mass
   (hm : ∀ {q r u v : ℕ}, 1 ≤ q → 1 ≤ r → 1 ≤ u → 1 ≤ v →
      Nat.Coprime (Nat.lcm q r) (Nat.lcm u v) → mass (q*u) (r*v) = mass q r * mass u v)
   (hp : ∀ {p : ℕ}, p.Prime → mass p 1 ≤ 16/(p:ℝ)^2 ∧
      mass 1 p ≤ 16/(p:ℝ)^2 ∧ mass p p ≤ 16/(p:ℝ)^2) :
   TailMass := by
  intro ε hε
  let f := fun N : ℕ => total (Nat.primesLE N)
  have hb : BddAbove (Set.range f) := total_bdd hm hp
  obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup (f := f) (sub_lt_self (⨆ n, f n) hε)
  refine ⟨cut (Nat.primesLE N), fun Q => ?_⟩
  have hQ := (mass_tail_le N Q).trans (le_ciSup hb (max N Q))
  change (⨆ n, f n) - ε < total (Nat.primesLE N) at hN
  linarith

end Rect
end

