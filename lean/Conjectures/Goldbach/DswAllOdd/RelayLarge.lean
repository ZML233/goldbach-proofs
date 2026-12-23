import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.FiberBridge
import Conjectures.Goldbach.DswStepPerturbedSawinSum
import Conjectures.Goldbach.DswAllOdd.RelayAffine
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.Goldbach.DswLarge in CGandGameEngineLearner/goldbach-proofs.
-- Reuse the compatible small-band interface verified with DswResidual.

-- Adapted from dts0, Conjectures.Goldbach.DswAllOdd.RelaySpecial (PR 13384) and Fruit.perturbed_of_traces, goldbach-proofs (Apache-2.0).

open Polynomial Finset Filter
open scoped BigOperators Topology Classical

namespace DswLargeLocal

noncomputable section

variable {F : Type} [Field F] [Fintype F]

abbrev enc {n : ℕ} (x : Fin n → F) : F[X] := OddMonic10.M x

def monics (n : ℕ) : Finset F[X] :=
  (Finset.univ : Finset (Fin n→F)).image enc

theorem monics_mem (n : ℕ) (P : F[X]) :
    P ∈ monics n ↔ P.Monic ∧ P.natDegree=n := by
  classical
  constructor
  · intro hp
    change P ∈ Finset.univ.image (enc (F:=F) (n:=n)) at hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact OddMonic10.spec x
  · rintro ⟨hm,hd⟩
    change P ∈ Finset.univ.image (enc (F:=F) (n:=n))
    exact Finset.mem_image.mpr ⟨OddMonic10.read n P, Finset.mem_univ _, OddMonic10.recover hm hd⟩

theorem sum_monics (n : ℕ) (f : F[X] → ℝ) :
    (∑ P ∈ monics n, f P) = ∑ x : Fin n→F, f (enc x) := by
  classical
  unfold monics
  apply Finset.sum_image
  intro x _ y _ h
  exact OddMonic10.minj h

omit [Fintype F] in
theorem monic_affine {n : ℕ} (x : Fin n→F) (a : F) (h : F[X])
    (hlow : h - Polynomial.C (1-a) * Polynomial.X^n ∈ Polynomial.degreeLT F n) :
    (Polynomial.C a*enc x+h).Monic ∧ (Polynomial.C a*enc x+h).natDegree=n := by
  let L := Polynomial.C a * OddMonic10.V x + (h-Polynomial.C (1-a)*Polynomial.X^n)
  have hv : OddMonic10.V x ∈ Polynomial.degreeLT F n :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_sum_fin_lt x)
  have hCV : Polynomial.C a * OddMonic10.V x ∈ Polynomial.degreeLT F n := by
    rw [← Polynomial.smul_eq_C_mul a]
    exact (Polynomial.degreeLT F n).smul_mem a hv
  have hL := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT F n).add_mem hCV hlow)
  have hEq : Polynomial.C a * enc x + h = Polynomial.X^n + L := by
    change Polynomial.C a*(Polynomial.X^n+OddMonic10.V x)+h = _
    dsimp [L]
    rw [map_sub, map_one]
    ring
  rw [hEq]
  refine ⟨Polynomial.monic_X_pow_add hL, ?_⟩
  calc
    (Polynomial.X^n+L).natDegree = (Polynomial.X^n : F[X]).natDegree := by
      apply Polynomial.natDegree_eq_of_degree_eq
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]
    _ = n := Polynomial.natDegree_X_pow n

theorem count_coordinates (n : ℕ) (a : F) (h : F[X])
    (hlow : h - Polynomial.C (1-a) * Polynomial.X^n ∈ Polynomial.degreeLT F n) :
    ({P : F[X] | (P.Monic ∧ P.natDegree=n ∧ Irreducible P) ∧
          ((Polynomial.C a*P+h).Monic ∧ (Polynomial.C a*P+h).natDegree=n ∧
            Irreducible (Polynomial.C a*P+h))} : Set F[X]).ncard =
      ((Finset.univ : Finset (Fin n→F)).filter
        (fun x=>Irreducible (enc x) ∧ Irreducible (Polynomial.C a*enc x+h))).card := by
  classical
  let A := (Finset.univ : Finset (Fin n→F)).filter
    (fun x=>Irreducible (enc x) ∧ Irreducible (Polynomial.C a*enc x+h))
  have hset :
      {P : F[X] | (P.Monic ∧ P.natDegree=n ∧ Irreducible P) ∧
          ((Polynomial.C a*P+h).Monic ∧ (Polynomial.C a*P+h).natDegree=n ∧
            Irreducible (Polynomial.C a*P+h))} = (↑(A.image enc) : Set F[X]) := by
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨pm,pdeg,pi⟩,⟨_,_,pt⟩⟩
      let x := OddMonic10.read n P
      have he : enc x=P := OddMonic10.recover pm pdeg
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he]; exact ⟨pi,pt⟩⟩,he⟩
    · rintro ⟨x,hx,rfl⟩
      have h := (Finset.mem_filter.mp hx).2
      obtain ⟨pm, pd⟩ := OddMonic10.spec x
      obtain ⟨xm, xd⟩ := monic_affine x a _ hlow
      exact ⟨⟨pm,pd,h.1⟩,⟨xm,xd,h.2⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ OddMonic10.minj]

omit [Fintype F] in
theorem degreeLT_of_natDegree_lt {n : ℕ} {P : F[X]} (_hn : 0<n) (hp : P.natDegree<n) :
    P ∈ Polynomial.degreeLT F n := by
  rw [Polynomial.mem_degreeLT]
  by_cases hz : P = 0
  · simp [hz]
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mp hp

omit [Fintype F] in
theorem mobius_agrees (P : F[X]) :
    (UniqueFactorizationMonoid.moebius P : ℝ) = if Squarefree P then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors P).card else 0 := by
  classical
  by_cases hs : Squarefree P
  · rw [hs.moebius_eq, ite_eq_left hs]
    simp [UniqueFactorizationMonoid.normalizedFactors]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hs, ite_eq_right hs, Int.cast_zero]

omit [Fintype F] in
theorem monic_complement (P J : F[X]) (hp : P.Monic) (hj : J.Monic) (hJP : J ∣ P) :
    (P/J).Monic ∧ (P/J).natDegree=P.natDegree-J.natDegree ∧ (P/J) ∣ P := by
  have hm := EuclideanDomain.mul_div_cancel' hj.ne_zero hJP
  have hm' : (J*(P/J)).Monic := by rwa [hm]
  have hq := hj.of_mul_monic_left hm'
  have hd : P.natDegree=J.natDegree+(P/J).natDegree := by
    rw [← hm, hj.natDegree_mul hq, hm]
  exact ⟨hq,by omega, ⟨J,by rw [mul_comm,hm]⟩⟩

omit [Fintype F] in
theorem complement_involution (P J : F[X]) (hp : P.Monic) (hj : J.Monic) (hJP : J ∣ P) :
    P/(P/J)=J := by
  have hq := monic_complement P J hp hj hJP
  apply mul_left_cancel₀ hq.1.ne_zero
  rw [EuclideanDomain.mul_div_cancel' hq.1.ne_zero hq.2.2, mul_comm, EuclideanDomain.mul_div_cancel' hj.ne_zero hJP]

def weight (N d : ℕ) (Y : F[X]) : ℝ :=
  ∑ x : Fin (N-d)→F, if enc x ∣ Y then (UniqueFactorizationMonoid.moebius (enc x):ℝ) else 0

theorem weight_complement (N d : ℕ) (Y : F[X]) (hY : Y.Monic) (hN : Y.natDegree=N) (hd : d≤N) :
    (∑ J ∈ (monics d).filter (fun J=>J ∣ Y),
      (if Squarefree (Y/J) then
        (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y/J)).card else 0)) =
      weight N d Y := by
  classical
  simp_rw [← mobius_agrees]
  have he :
      (∑ J ∈ (monics d).filter (fun J=>J ∣ Y), (UniqueFactorizationMonoid.moebius (Y/J):ℝ)) =
      ∑ Q ∈ (monics (N-d)).filter (fun Q=>Q ∣ Y), (UniqueFactorizationMonoid.moebius Q:ℝ) := by
    refine Finset.sum_bij (fun J _ => Y/J) ?_ ?_ ?_ ?_
    · intro J hJ
      obtain ⟨m, dv⟩ := Finset.mem_filter.mp hJ
      obtain ⟨jm,jd⟩ := (monics_mem d J).mp m
      obtain ⟨qm,qd,qv⟩ := monic_complement Y J hY jm dv
      exact Finset.mem_filter.mpr ⟨(monics_mem _ _).mpr ⟨qm,by rw [qd,hN,jd]⟩,qv⟩
    · intro J hJ U hU h
      obtain ⟨m,dv⟩ := Finset.mem_filter.mp hJ
      obtain ⟨m',dv'⟩ := Finset.mem_filter.mp hU
      have h₁:=complement_involution Y J hY ((monics_mem _ _).mp m).1 dv
      have h₂:=complement_involution Y U hY ((monics_mem _ _).mp m').1 dv'
      rw [h] at h₁
      exact h₁.symm.trans h₂
    · intro Q hQ
      obtain ⟨m,dv⟩ := Finset.mem_filter.mp hQ
      obtain ⟨qm,qd⟩ := (monics_mem _ _).mp m
      obtain ⟨jm,jd,jv⟩ := monic_complement Y Q hY qm dv
      exact ⟨Y/Q,Finset.mem_filter.mpr
        ⟨(monics_mem _ _).mpr ⟨jm,by omega⟩,jv⟩,complement_involution Y Q hY qm dv⟩
    · intros; rfl
  rw [he, Finset.sum_filter, sum_monics]
  rfl

theorem program_coordinates (N d : ℕ) (g a : F[X]) (hd : d≤N) :
    (∑ Y ∈ (monics N).filter (fun Y=>g ∣ Y-a),
      ∑ J ∈ (monics d).filter (fun J=>J∣Y),
        if Squarefree (Y/J) then
          (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y/J)).card else 0) =
    ∑ x : Fin N→F, if g ∣ enc x-a then weight N d (enc x) else 0 := by
  classical
  rw [Finset.sum_filter, sum_monics]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight_complement N d (enc x) (OddMonic10.spec x).1 (OddMonic10.spec x).2 hd]

end
end DswLargeLocal

namespace DswLargeLocal

open scoped BigOperators Topology Classical

private abbrev SawinFact : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    5 ≤ ringChar K → 1087 ≤ q → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ u v : ℝ, 1/3 ≤ u → u ≤ v → v ≤ 4*u-1 → 5*v+2*u ≤ 3 → 3/8 ≤ v →
    ∀ r d m : ℕ, 2 ≤ m → m ≤ r → d < m →
    |(r : ℝ) - n| ≤ δ*n → |(d : ℝ) - u*n| ≤ δ*n → |(m : ℝ) - (1-v)*n| ≤ δ*n →
    ∀ g ∈ M m, Squarefree g → ∀ a : Polynomial K, IsCoprime a g →
      |prog r d g a| ≤ q^(r-m) * Real.exp (-(n : ℝ)/10000))

open Fruit in
private theorem largeSawin : SawinFact := by
  classical
  have h : Fruit.traceProperty :=
    Fruit.of_localCap (Fruit.Marked.localCap_of_models (Fruit.Marked.family_of_operators
      (Fruit.Marked.operators_of_echo (Fruit.Pivot.to_echo (Fruit.Pivot.local_of_exact Fruit.ordered_exact)))))
  intro K _ _ q' M U mu G phi mean' prog hp hq
  have he : 1087 ≤ Fintype.card K := by
    change 1087 ≤ (Fintype.card K:ℝ) at hq
    exact_mod_cast hq
  have ho := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F:=K) (by omega))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (window_of_traces (h K (.inl ⟨hp,hq⟩)) ho (q_lower (.inl he)))
  refine ⟨1/100000,by norm_num,N,?_⟩
  intro n hn u v hu hv h₁ h₂ h₃ r d m hm hmr hd hr hclose hg g hgm hsq a ha
  have hw : window (q K) n r d m :=
    ⟨hm,hmr,hd,u,v,⟨hu,hv,h₁,h₂,.inl ⟨hq,h₃⟩⟩,hr,hclose,hg⟩
  have hfinal := hN n hn r d m hw g hgm hsq a ha
  have hbig : 1087 ≤ q K := hq
  rw [exponent,ite_eq_right (show q K ≠ 625 by linarith),
    show -(n:ℝ) * (1/10000) = -(n:ℝ)/10000 by ring] at hfinal
  exact hfinal

private abbrev SieveFact : Prop := (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let near := fun (τ : ℝ) (n N m d : ℕ) =>
      0 < N ∧ N ≤ n ∧ n ≤ 2*N ∧ 2 ≤ m ∧ m ≤ N ∧ d < m ∧
      ∃ u v : ℝ, (1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
        (if Fintype.card F = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)) ∧
        |(d:ℝ)/N-u| ≤ τ ∧ |1-(m:ℝ)/N-v| ≤ τ
    let budget := fun n : ℕ =>
      let box := (Finset.range (2*n+1)).biUnion (fun i => (Finset.univ : Finset (Fin i → F)).image (enc i))
      let A := box.sup (fun T => (box.filter (fun K => K ∣ T^K.natDegree)).card)
      let B := box.sup (fun Z => (box.filter (fun K => K ∣ Z)).card)
      ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)
    let μ := fun Y : Polynomial F => UniqueFactorizationMonoid.moebius Y
    let gap := fun (N m d : ℕ) (g a : Polynomial F) =>
      let wt := fun Y : Polynomial F =>
        ∑ x : Fin (N-d) → F, if enc _ x ∣ Y then (μ (enc _ x):ℝ) else 0
      let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card
      let main := ∑ x : Fin N → F, if g ∣ enc _ x - a then wt (enc _ x) else 0
      let avg := ∑ x : Fin N → F, if IsCoprime (enc _ x) g then wt (enc _ x) else 0
      |main - avg / phi| / q^(N-m)
    ∀ τ ε η : ℝ, 0 < τ → 0 < ε → 0 < η →
      ∃ K : ℝ, ∃ b : ℕ, 0 < K ∧
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
          let cnt := ((Finset.univ : Finset (Fin n → F)).filter
            (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F)*enc n x+h))).card
          ∃ I : ℕ, ∃ (N m d : Fin I → ℕ) (g a : Fin I → Polynomial F) (w : Fin I → ℝ),
            (∀ i, near τ n (N i) (m i) (d i) ∧ (g i).Monic ∧ Squarefree (g i) ∧
              (g i).natDegree=m i ∧ IsCoprime (a i) (g i) ∧ 0 ≤ w i) ∧
            (∑ i, w i) ≤ K*((n:ℝ)+1)^b*q^(η*(n:ℝ))*budget n ∧
            |(n:ℝ)^2 * (cnt:ℝ) / (q^n*sing h) - 1| ≤ ε +
              ∑ i, w i * gap (N i) (m i) (d i) (g i) (a i))

private theorem poly_decay (A C : ℝ) (b : ℕ) :
    Filter.Tendsto (fun n : ℕ => A*C*((n:ℝ)+1)^b*Real.exp (-(3:ℝ)/100000*n))
      Filter.atTop (nhds 0) := by
  let r := Real.exp (-(3:ℝ)/100000)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h₀ := tendsto_pow_const_mul_const_pow_of_abs_lt_one b (r := r)
    (by rwa [abs_of_pos hr0])
  have h₁ := ((Filter.tendsto_add_atTop_iff_nat 1).mpr h₀).div_const r
  have h₂ : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)^b * r^n) Filter.atTop (nhds 0) := by
    have h₃ := h₁.congr (f₂ := fun n : ℕ => ((n:ℝ)+1)^b * r^n) (fun n => by
      simp only [Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp)
    simpa using h₃
  have h₃ := h₂.const_mul (A*C)
  simp only [mul_zero] at h₃
  convert h₃ using 1
  funext n
  rw [show r^n = Real.exp (-(3:ℝ)/100000*n) by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring]
  ring

private theorem rate_of_support (q A C : ℝ) (b : ℕ) (budget : ℕ→ℝ)
    (hq : 1 < q) (hA : 0 < A) (hC : 0 < C)
    (hB : ∀ n, budget n ≤ C*q^((1/(100000*(1+Real.log q)))*(n:ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      A*((n:ℝ)+1)^b*q^((1/(100000*(1+Real.log q)))*(n:ℝ))*budget n*Real.exp (-(n:ℝ)/20000) ≤ ε := by
  let η : ℝ := 1/(100000*(1+Real.log q))
  change ∀ᶠ n : ℕ in Filter.atTop,
    A*((n:ℝ)+1)^b*q^(η*(n:ℝ))*budget n*Real.exp (-(n:ℝ)/20000) ≤ ε
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hl : 0 ≤ Real.log q := Real.log_nonneg hq.le
  have hη : η*Real.log q ≤ 1/100000 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  filter_upwards [(poly_decay A C b).eventually (Iic_mem_nhds hε)] with n hn
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hrw : q^(η*(n:ℝ))*q^(η*(n:ℝ))*Real.exp (-(n:ℝ)/20000) ≤ Real.exp (-(3:ℝ)/100000*n) := by
    rw [← Real.rpow_add hq0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hη hn0
    nlinarith only [hh]
  calc
    _ ≤ A*((n:ℝ)+1)^b*q^(η*(n:ℝ))*(C*q^(η*(n:ℝ)))*Real.exp (-(n:ℝ)/20000) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n) (by positivity)) (by positivity)
    _ = A*C*((n:ℝ)+1)^b*(q^(η*(n:ℝ))*q^(η*(n:ℝ))*Real.exp (-(n:ℝ)/20000)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrw (by positivity)).trans hn

private theorem absorb_weights {I : Type*} [Fintype I] (w avg : I→ℝ) (r M ε : ℝ)
    (_hr : 0≤r) (hM : 0<M) (hε : 0≤ε)
    (hw : ∀ i, 0≤w i) (hm : (∑ i,w i)≤M) (ha : ∀ i, M*avg i ≤ ε) :
    (∑ i, w i * (r+avg i)) ≤ ((∑ i,w i)*r)+ε := by
  simp_rw [mul_add]
  rw [sum_add_distrib,← Finset.sum_mul]
  gcongr
  calc
    _ ≤ ∑ i, w i*(ε/M) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hM).mpr (by simpa [mul_comm] using ha i)) (hw i)
    _ = (∑ i, w i)*(ε/M) := by rw [Finset.sum_mul]
    _ ≤ M*(ε/M) := mul_le_mul_of_nonneg_right hm (div_nonneg hε hM.le)
    _ = ε := by field_simp


private theorem dsw_assemble (saw : SawinFact) (sieve : SieveFact) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    (5 ≤ ringChar K ∧ 1087 ≤ q) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ 0 + ε) := by
  classical
  intro F _ _ q S prime count hcard ε hε
  let Q : ℝ := (Fintype.card F : ℝ)
  have hcardNat : 1087 ≤ Fintype.card F := hcard.2
  have hQlarge : 1087 ≤ Q := by
    change 1087 ≤ (Fintype.card F:ℝ)
    exact_mod_cast hcardNat
  have hQ : 1<Q := by linarith
  have hQ0 : 0<Q := zero_lt_one.trans hQ
  have hpchar : 5 ≤ ringChar F := hcard.1
  have hodd := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F:=F) (by omega))
  have h2 : (2:F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro h
    have he := (FiniteField.even_card_iff_char_two (F := F)).mp h
    have := Nat.odd_iff.mp hodd
    omega
  have hcase : 1087 ≤ Fintype.card F ∨ Fintype.card F = 625 := Or.inl hcardNat
  obtain ⟨δ,hδ,N₀,hSawin⟩ := saw F hpchar hQlarge
  let τ := min δ (1/28:ℝ)
  let η : ℝ := 1/(100000*(1+Real.log Q))
  let e := ε/3
  have hτ : 0<τ := lt_min hδ (by norm_num)
  have hτδ : τ≤δ := min_le_left _ _
  have hτ28 : τ≤1/28 := min_le_right _ _
  have hql : 0 ≤ Real.log Q := Real.log_nonneg hQ.le
  have hη : 0<η := one_div_pos.mpr (by positivity)
  have hηsmall : η≤1/100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have he : 0<e := by positivity
  let budget (n : ℕ) : ℝ :=
    let box := (Finset.range (2*n+1)).biUnion (fun i =>
      (Finset.univ : Finset (Fin i→F)).image (enc (n:=i)))
    let A := box.sup (fun T => (box.filter (fun K => K∣T^K.natDegree)).card)
    let B := box.sup (fun Z => (box.filter (fun K => K∣Z)).card)
    ((1+A:ℕ):ℝ)*((1+B:ℕ):ℝ)
  let Mass (A : ℝ) (b n : ℕ) (r : ℝ) := A*((n:ℝ)+1)^b*Q^(r*(n:ℝ))*budget n
  let den (N m : ℕ) : ℝ := Q^(N-m)
  let φ (m : ℕ) (g : F[X]) : ℝ :=
    ((Finset.univ : Finset (Fin m→F)).filter (fun x =>
      IsCoprime (∑ i : Fin m, Polynomial.C (x i)*Polynomial.X^(i:ℕ)) g)).card
  let raw (N d : ℕ) (g a : F[X]) : ℝ :=
    ∑ x : Fin N→F, if g ∣ enc x-a then weight N d (enc x) else 0
  let centered (N m d : ℕ) (g : F[X]) : ℝ :=
    (∑ x : Fin N→F, if IsCoprime (enc x) g then weight N d (enc x) else 0)/φ m g
  let avg (N m d : ℕ) (g : F[X]) : ℝ := |centered N m d g|/den N m
  let gap (N m d : ℕ) (g a : F[X]) : ℝ := |raw N d g a-centered N m d g|/den N m
  obtain ⟨A,b,hA,hSieve⟩ := sieve F hodd hcase τ e η hτ he hη
  have hMean := Conjectures.TwinPrimes.OddtwinCoprimeMeanDecay F hodd hcase A b e hA he
  obtain ⟨C,hC,hBudget⟩ := Conjectures.TwinPrimes.OddtwinJointSupportBudget F h2 η hη
  have hRate := rate_of_support Q A C b budget hQ hA hC hBudget e he
  have hnLarge : ∀ᶠ n : ℕ in Filter.atTop, 2*N₀≤n := eventually_ge_atTop _
  have hnPos : ∀ᶠ n : ℕ in Filter.atTop, 1≤n := eventually_ge_atTop _
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ a : F, a≠0 → ∀ h : F[X], h≠0 →
      (h-Polynomial.C (1-a)*Polynomial.X^n).natDegree<n →
      |(n:ℝ)^2*(count n a h:ℝ)/(Q^n*S h)-1| ≤ 0+ε := by
    filter_upwards [hSieve,hMean,hRate,hnLarge,hnPos] with n hs hm hrt hnl hnp
    intro a ha h hh hlo
    let s : Fˣ := Units.mk0 a ha
    have hscoe : (s:F)=a := rfl
    have hGood := degreeLT_of_natDegree_lt (F:=F) (show 0<n by omega) hlo
    obtain ⟨I,N,m,d,g,u,w,hData,hWeight,hSieveBound⟩ :=
      hs s h ⟨hh,by rw [hscoe]; exact hGood⟩
    have hW : (∑ i,w i) ≤ Mass A b n η := hWeight
    have hMass0 : 0<Mass A b n (1/100) := by dsimp [Mass,budget]; positivity
    have hMass : Mass A b n η ≤ Mass A b n (1/100) := by
      dsimp only [Mass]
      have heq : η*(n:ℝ) ≤ (1/100:ℝ)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right hηsmall (Nat.cast_nonneg n)
      apply mul_le_mul_of_nonneg_right _ (by dsimp [budget]; positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le heq) (by positivity)
    have hNear (i : Fin I) :
        |raw (N i) (d i) (g i) (u i)| / den (N i) (m i) ≤ Real.exp (-(n:ℝ)/20000) ∧
        Mass A b n (1/100)*avg (N i) (m i) (d i) (g i) ≤ e := by
      have hi := hData i
      obtain ⟨hne,hgm,hgsq,hgdeg,hcop,_⟩ := hi
      obtain ⟨hN0,hNn,hn2,hm2,hmN,hdm,p,v,hRange,hdclose,hmclose⟩ := hne
      obtain ⟨hp0,hpv,hv4,hv5,hLast⟩ := hRange
      have hvRange : 5*v+2*p≤3 := by linarith
      have hlast : 3/8 ≤ v := by simpa [show Fintype.card F ≠ 625 by omega] using hLast
      have hNref : N₀≤N i := by omega
      have hNr : 0<(N i : ℝ) := by exact_mod_cast hN0
      have hDδ : |(d i:ℝ)-p*(N i:ℝ)|≤δ*(N i:ℝ) := by
        calc
          _ = |((d i:ℝ)/(N i:ℝ)-p)*(N i:ℝ)| := by
            congr 1
            field_simp
          _ = _ := by rw [abs_mul,abs_of_pos hNr]
          _ ≤ τ*(N i:ℝ) := mul_le_mul_of_nonneg_right hdclose hNr.le
          _ ≤ _ := mul_le_mul_of_nonneg_right hτδ hNr.le
      have hMδ : |(m i:ℝ)-(1-v)*(N i:ℝ)|≤δ*(N i:ℝ) := by
        calc
          _ = |(-((1:ℝ)-(m i:ℝ)/(N i:ℝ)-v))*(N i:ℝ)| := by
            congr 1
            field_simp
            ring
          _ = _ := by rw [abs_mul,abs_neg,abs_of_pos hNr]
          _ ≤ τ*(N i:ℝ) := mul_le_mul_of_nonneg_right hmclose hNr.le
          _ ≤ _ := mul_le_mul_of_nonneg_right hτδ hNr.le
      have hdHalf : 2*d i≤N i := by
        have hp347 : p≤3/7 := by linarith
        have hh : (d i:ℝ)/(N i:ℝ)≤1/2 := by
          have h := (abs_le.mp hdclose).2
          linarith
        have hh' := (div_le_iff₀ hNr).mp hh
        exact_mod_cast (show (2:ℝ)*(d i:ℝ) ≤ (N i:ℝ) by linarith)
      have hraw := hSawin (N i) hNref p v hp0 hpv hv4 hvRange hlast
        (N i) (d i) (m i) hm2 hmN hdm (by simp [mul_nonneg hδ.le hNr.le])
          hDδ hMδ (g i) ((monics_mem _ _).mpr ⟨hgm,hgdeg⟩) hgsq (u i) hcop
      have hhraw : |raw (N i) (d i) (g i) (u i)| ≤ den (N i) (m i)*Real.exp (-(N i:ℝ)/10000) := by
        change |∑ Y ∈ (monics (N i)).filter (fun Y=>g i ∣ Y-u i),
            ∑ J ∈ (monics (d i)).filter (fun J=>J∣Y),
                if Squarefree (Y/J) then
                  (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y/J)).card else 0| ≤ _ at hraw
        rw [program_coordinates _ _ _ _ (by omega)] at hraw
        exact hraw
      refine ⟨?_, hm (N i) (m i) (d i) (g i) hN0 hNn hn2 hm2 hmN hdHalf hgm hgsq hgdeg⟩
      have hpos : 0<den (N i) (m i) := pow_pos hQ0 _
      have hdv : |raw (N i) (d i) (g i) (u i)| / den (N i) (m i) ≤
          Real.exp (-(N i:ℝ)/10000) :=
        (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hhraw)
      refine hdv.trans (Real.exp_le_exp.mpr ?_)
      have hh2 : (n:ℝ) ≤ 2*(N i:ℝ) := by exact_mod_cast hn2
      linarith
    have hsum : (∑ i,w i*gap (N i) (m i) (d i) (g i) (u i))≤e+e := by
      have hW₀ : ∀ i, 0≤w i := fun i => (hData i).2.2.2.2.2
      have hic (i : Fin I) : gap (N i) (m i) (d i) (g i) (u i) ≤
          Real.exp (-(n:ℝ)/20000)+avg (N i) (m i) (d i) (g i) := by
        have hpos : 0<den (N i) (m i) := pow_pos hQ0 _
        dsimp only [gap, avg]
        have h₁ : |raw (N i) (d i) (g i) (u i)-centered (N i) (m i) (d i) (g i)| ≤
            |raw (N i) (d i) (g i) (u i)| + |centered (N i) (m i) (d i) (g i)| := by
          simpa only [sub_eq_add_neg,abs_neg] using
            abs_add_le (raw (N i) (d i) (g i) (u i)) (-(centered (N i) (m i) (d i) (g i)))
        exact ((div_le_div_of_nonneg_right h₁ hpos.le).trans_eq
          (add_div _ _ _)).trans (add_le_add (hNear i).1 le_rfl)
      calc
        _ ≤ ∑ i,w i*(Real.exp (-(n:ℝ)/20000)+avg (N i) (m i) (d i) (g i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hic i) (hW₀ i)
        _ ≤ (∑ i,w i)*Real.exp (-(n:ℝ)/20000)+e :=
          absorb_weights w (fun i => avg (N i) (m i) (d i) (g i)) _ _ e (by positivity)
            hMass0 he.le hW₀ (hW.trans hMass) (fun i=>(hNear i).2)
        _ ≤ e+e := add_le_add ((mul_le_mul_of_nonneg_right hW (by positivity)).trans hrt) le_rfl
    let cnt := ((Finset.univ : Finset (Fin n→F)).filter
      (fun x => Irreducible (enc x) ∧ Irreducible (Polynomial.C (s:F)*enc x+h))).card
    let sing := ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
      if P.val ∣ h then (1-(Q^P.val.natDegree)⁻¹)⁻¹
      else 1-((Q^P.val.natDegree)-1)⁻¹^2
    have hc : count n a h = cnt := by
      rw [← hscoe]
      exact count_coordinates n (s:F) h (by rw [hscoe]; exact hGood)
    have hs' : S h = sing := by
      dsimp only [S,sing]
      apply tprod_congr
      intro P
      simp only [one_div, inv_pow, q, Q]
    have hrawSieve :
        |(n:ℝ)^2*(cnt:ℝ)/(Q^n*sing)-1| ≤ e+∑ i,w i*gap (N i) (m i) (d i) (g i) (u i) :=
      hSieveBound
    calc
      _ ≤ e+∑ i,w i*gap (N i) (m i) (d i) (g i) (u i) := by rw [hc,hs']; exact hrawSieve
      _ ≤ e+(e+e) := add_le_add le_rfl hsum
      _ = 0+ε := by dsimp [e]; ring
  exact Filter.eventually_atTop.mp hev

end DswLargeLocal

open DswLargeLocal in
theorem Conjectures.Goldbach.DswAllOdd.RelayLarge : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    (5 ≤ ringChar K ∧ 1087 ≤ q) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ 0 + ε) := by
  exact DswLargeLocal.dsw_assemble DswLargeLocal.largeSawin
    Conjectures.Goldbach.DswAllOdd.RelayAffine
