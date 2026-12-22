import Mathlib
import Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem
import Conjectures.Goldbach.FerrNextLogTracePair
import Conjectures.Goldbach.FerrNextLogLargeCoefficient
namespace GDy
open Finset
open scoped Classical
def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def reps (X N : ℕ) := (primes X).filter (fun p => N-p ∈ primes X ∧ p ≠ N-p)
noncomputable def good (c : ℝ) (X : ℕ) := fun (N : ℕ) (_inst : NeZero N) =>
        letI : NeZero N := _inst
        (let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
        let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
        let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
        let d := (N.totient : ℝ)
        let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
        let h := fun a : (ZMod N)ˣ => w a * w (-a)
        c * (X:ℝ) * d ≤ (T 1).re)
open Filter in
set_option maxHeartbeats 800000 in
lemma countPrimes : ∃ M : ℕ, 4 ≤ M ∧ ∀ X : ℕ, M ≤ X →
    4 ≤ (primes X).card ∧ (X:ℝ) ≤ 2 * Real.log X * (primes X).card := by
  let π := fun x : ℕ => (Icc 2 x).filter Nat.Prime
  have p : Tendsto (fun x : ℕ => ((π x).card:ℝ) / ((x:ℝ) / Real.log x)) atTop (nhds 1) := by
    apply Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem.2.2.congr
    intro x
    unfold π
    congr 4 <;> first | rfl | (ext p; simp only [Finset.mem_filter,Finset.mem_Icc]) | apply Subsingleton.elim
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((p.eventually (lt_mem_nhds (show (9:ℝ)/10 < 1 by norm_num))).and
    (p.eventually (gt_mem_nhds (show (1:ℝ) < 11/10 by norm_num))))
  refine ⟨max m 1024,by omega,?_⟩
  intro X hX
  have hx : (1024:ℝ) ≤ X := by exact_mod_cast (show 1024 ≤ X by omega)
  have xp : (0:ℝ) < X := by linarith
  have lp := Real.log_pos (show (1:ℝ) < X by linarith)
  have l2 := Real.log_pos (show (1:ℝ) < ((2*X:ℕ):ℝ) by push_cast;linarith)
  have a := (lt_div_iff₀ (div_pos (show (0:ℝ) < ((2*X:ℕ):ℝ) by push_cast;positivity) l2)).mp (hm (2*X) (by omega)).1
  have b := (div_lt_iff₀ (div_pos xp lp)).mp (hm X (by omega)).2
  rw [← mul_div_assoc,div_lt_iff₀ l2] at a
  rw [← mul_div_assoc,lt_div_iff₀ lp] at b
  push_cast at a
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) xp.ne'] at a
  have r := Real.log_le_log (by norm_num : (0:ℝ)<2^10) (show (2:ℝ)^10 ≤ X by norm_num;omega)
  rw [Real.log_pow] at r
  norm_num at r
  have cut := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (π (2*X)).card)
  have hx2 : π (2*X) = π X ∪ primes X := by
    ext n
    simp only [π,primes,mem_union,mem_filter,mem_Icc,mem_Ioc]
    by_cases hp : n.Prime <;> simp only [hp, and_true, and_false, or_false] <;> omega
  have sep : Disjoint (π X) (primes X) := by
    apply Finset.disjoint_left.mpr
    intro n h1 h2
    exact (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Icc.mp (mem_filter.mp h1).1).2
  rw [hx2,card_union_of_disjoint sep,Nat.cast_add] at cut a
  have h : (X:ℝ) ≤ 2 * Real.log X * (primes X).card := by linarith
  refine ⟨?_,h⟩
  by_contra! e
  have e' : ((primes X).card:ℝ) ≤ 3 := by exact_mod_cast (show (primes X).card ≤ 3 by omega)
  have u := Real.log_le_sub_one_of_pos (show (0:ℝ) < X / 20 by positivity)
  rw [Real.log_div xp.ne' (by norm_num)] at u
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 20 by norm_num)]
set_option maxHeartbeats 1500000 in
lemma dyTrace {X N : ℕ} (hx : 4 ≤ X) (hn : N ∈ Finset.Ioc (2*X) (4*X)) (he : Even N)
    (hb : (X:ℝ) ≤ 32 * (Real.log X)^2 * (reps X N).card) :
    ∃ h : NeZero N, good (1/32) X N h := by
  classical
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
  letI inst : NeZero N := ⟨by omega⟩
  letI : Fact (1 < N) := ⟨by omega⟩
  refine ⟨inst,?_⟩
  unfold good
  intro w F T d E h
  let f := fun a : (ZMod N)ˣ => (w a : ℂ)
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  have trace (η : DirichletCharacter ℂ N) : T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f a * f (-a) * η (a : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (F χ)*(∑ b : (ZMod N)ˣ, f b * (χ*η) (b:ZMod N))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (∑ a : (ZMod N)ˣ, f a * χ (a:ZMod N)) * (f b * (χ*η) (b:ZMod N))) = _
    simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : (ZMod N)ˣ, (f b*f a*η (b:ZMod N)) * (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ ((↑(-b)):ZMod N))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have hf : star (f a) = f a := by simp [f]
      have neg : χ ((↑(-b)):ZMod N)=χ (-1)*χ (b:ZMod N) := by rw [←map_mul]; simp
      rw [hf, MulChar.mul_apply, neg]
      ring
    · simp only [ort]; simp <;> ring
  have hw (a : (ZMod N)ˣ) : 0 ≤ w a := by
    unfold w
    split
    · rename_i q
      exact Real.log_nonneg (by exact_mod_cast q.one_le)
    · exact le_rfl
  let A := (univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a:ZMod N).val ∈ reps X N)
  have ca : A.card = (reps X N).card := by
    apply Finset.card_bij (fun (a : (ZMod N)ˣ) _ => (a:ZMod N).val)
    · exact fun _ h => (mem_filter.mp h).2
    · intro a _ b _ eq
      exact Units.ext (ZMod.val_injective N eq)
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
      obtain ⟨i,pr⟩ := mem_filter.mp h1
      have lt : p < N := lt_of_le_of_lt (mem_Ioc.mp i).2 lo
      have hc : Nat.Coprime p N := by
        apply pr.coprime_iff_not_dvd.mpr
        intro div
        have q := (mem_filter.mp h2).2
        have dd : p ∣ N-p := Nat.dvd_sub div (dvd_refl _)
        exact h3 ((Nat.dvd_prime q).mp dd |>.resolve_left pr.ne_one)
      let a := ZMod.unitOfCoprime p hc
      have e : (a:ZMod N).val = p := ZMod.val_natCast_of_lt lt
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hp⟩,e⟩
  have hsum : (reps X N).card * (Real.log X)^2 ≤ ∑ a, h a := by
    calc
      _ = ∑ _ ∈ A, (Real.log X)^2 := by rw [sum_const,nsmul_eq_mul,ca]
      _ ≤ ∑ a ∈ A, h a := by
        apply sum_le_sum
        intro a ha
        haveI : NeZero (a:ZMod N) := ⟨a.ne_zero⟩
        obtain ⟨h1,h2,_⟩ := mem_filter.mp (mem_filter.mp ha).2
        obtain ⟨i,pr⟩ := mem_filter.mp h1
        obtain ⟨j,qr⟩ := mem_filter.mp h2
        simp only [h,w,Units.val_neg,ZMod.val_neg_of_ne_zero,pr,qr,ite_true,sq]
        have pos : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
        exact mul_le_mul (Real.log_le_log (by linarith) (Nat.cast_le.mpr (mem_Ioc.mp i).1.le))
          (Real.log_le_log (by linarith) (Nat.cast_le.mpr (mem_Ioc.mp j).1.le))
          (Real.log_nonneg pos) (Real.log_nonneg (by exact_mod_cast pr.one_le))
      _ ≤ ∑ a, h a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => mul_nonneg (hw a) (hw _))
  have ht : (T 1).re = d * ∑ a, h a := by
    rw [trace]
    simp [MulChar.one_apply,f,h,d,Complex.re_sum]
  rw [ht,mul_comm d]
  exact mul_le_mul_of_nonneg_right (by linarith only [hb,hsum]) (Nat.cast_nonneg _)
lemma total (X : ℕ) : (primes X).card * ((primes X).card-1) ≤
    ∑ N ∈ Ioc (2*X) (4*X), (reps X N).card := by
  let P := primes X
  let U := Ioc (2*X) (4*X)
  have mp (p) (h : p ∈ P) := mem_Ioc.mp (mem_filter.mp h).1
  have eq (N : ℕ) : (reps X N).card =
      ∑ p ∈ P, if N-p ∈ P ∧ p ≠ N-p then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [reps,P]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ P, (P.card-1) := by simp [P]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← card_erase_of_mem hp]
      apply card_le_card_of_injOn (fun q => p+q)
      · intro q hq
        obtain ⟨e,m⟩ := mem_erase.mp hq
        have := mp q m
        have := mp p hp
        apply mem_filter.mpr
        exact ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,by simpa using And.intro m e.symm⟩
      · exact fun _ _ _ _ e => Nat.add_left_cancel e

lemma grouped (X : ℕ) (hx : 4 ≤ X) (hk : 4 ≤ (primes X).card)
    (hl : (X:ℝ) ≤ 2 * Real.log X * (primes X).card)
    (dyTrace : ∀ {N : ℕ}, N ∈ Ioc (2*X) (4*X) → Even N →
      (X:ℝ) ≤ 32 * (Real.log X)^2 * (reps X N).card → ∃ h : NeZero N, good (1/32) X N h) :
    (1/32:ℝ)*X ≤ Real.log X * (((Ioc (2*X) (4*X)).filter
      (fun N => Even N ∧ ∃ h : NeZero N, good (1/32) X N h)).card:ℝ) := by
  let U := Ioc (2*X) (4*X)
  let G := fun N => Even N ∧ ∃ h : NeZero N, good (1/32) X N h
  let K := (primes X).card
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hK : (4:ℝ) ≤ K := by exact_mod_cast hk
  have le (N : ℕ) (hn : N ∈ U) :
      (reps X N).card * (8*X) ≤ K^2 + (if G N then K*(8*X) else 0) := by
    by_cases g : G N
    · rw [ite_eq_left g]
      have t : (reps X N).card ≤ K := card_filter_le _ _
      exact (Nat.mul_le_mul_right _ t).trans (Nat.le_add_left _ _)
    rw [ite_eq_right g,add_zero]
    by_contra! e
    have pos : 0 < (reps X N).card := Nat.pos_of_ne_zero fun t => by rw [t,zero_mul] at e;omega
    obtain ⟨p,hp⟩ := card_pos.mp pos
    obtain ⟨a,b,_⟩ := mem_filter.mp hp
    obtain ⟨pa,pr⟩ := mem_filter.mp a
    obtain ⟨pb,qr⟩ := mem_filter.mp b
    have := (mem_Ioc.mp pa).1
    have := (mem_Ioc.mp pb).1
    obtain ⟨i,hi⟩ := pr.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := qr.odd_of_ne_two (by omega)
    have ev : Even N := ⟨i+j+1,by omega⟩
    apply g
    refine ⟨ev,dyTrace hn ev ?_⟩
    have ee : (K:ℝ)^2 ≤ ((reps X N).card:ℝ)*(8*X) := by exact_mod_cast e.le
    have sq := pow_le_pow_left₀ hx0.le hl 2
    apply le_of_mul_le_mul_right _ hx0
    change (X:ℝ)^2 ≤ (2 * Real.log X * K)^2 at sq
    nlinarith only [sq,mul_le_mul_of_nonneg_left ee (sq_nonneg (Real.log X))]
  have s := Nat.mul_le_mul_right (8*X) (total X) 
  rw [sum_mul] at s
  replace s := s.trans (sum_le_sum le)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    show U.card = 2*X by unfold U;rw [Nat.card_Ioc];omega] at s
  change K*(K-1)*(8*X) ≤ (2*X)*K^2 + (U.filter G).card * (K*(8*X)) at s
  have cnt : K ≤ 2*(U.filter G).card := by
    have k0 : 0 < K := by unfold K;omega
    have mx := Nat.le_of_mul_le_mul_right (show (4*(K-1))*(2*X*K) ≤
        (K+4*(U.filter G).card)*(2*X*K) from by
      convert s using 1 <;> ring) (by positivity : 0 < 2*X*K)
    unfold K at *
    omega
  have l0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have e : (K:ℝ) ≤ 2*((U.filter G).card:ℝ) := by exact_mod_cast cnt
  change (1/32:ℝ)*X ≤ Real.log X * ((U.filter G).card:ℝ)
  change (X:ℝ) ≤ 2*Real.log X*K at hl
  nlinarith [mul_le_mul_of_nonneg_left e l0]
noncomputable def peak (c : ℝ) (X : ℕ) := fun (N : ℕ) (_inst : NeZero N) =>
        letI : NeZero N := _inst
        (let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
        let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
        let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
        let d := (N.totient : ℝ)
        let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
        let h := fun a : (ZMod N)ˣ => w a * w (-a)
        ∃ η ∈ E, c * (X:ℝ) * Real.log (X:ℝ) * d^2 ≤ ‖T η‖^2)
set_option maxHeartbeats 800000 in
lemma oddProd (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    (∏ p ∈ s, ((p:ℝ)/(p-1))^2) ≤ 2*(s.card:ℝ)+1 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let p := s.max' h
      have pm : p ∈ s := Finset.max'_mem _ _
      have hp := (hs p pm).2
      let t := s.erase p
      have odd (q : ℕ) (hq : q ∈ s) : q % 2 = 1 := by
        have a := (hs q hq).1.eq_two_or_odd
        have := (hs q hq).2
        exact a.resolve_left (by omega)
      have cnt : t.card ≤ (Finset.Ico 1 (p/2)).card := by
        apply Finset.card_le_card_of_injOn (fun q : ℕ => q/2)
        · intro q hq
          obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
          have le : q ≤ p := Finset.le_max' _ _ m
          have := (hs q m).2
          have := odd q m
          change q/2 ∈ Finset.Ico 1 (p/2)
          exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
        · intro a ha b hb e
          have := odd a (Finset.mem_erase.mp ha).2
          have := odd b (Finset.mem_erase.mp hb).2
          change a / 2 = b / 2 at e
          omega
      rw [Nat.card_Ico] at cnt
      have op := odd p pm
      have lp : 2*(t.card:ℝ)+3 ≤ (p:ℝ) := by exact_mod_cast (show 2*t.card+3 ≤ p by omega)
      have step := ih t (Finset.erase_ssubset pm) (fun q m => hs q (Finset.mem_erase.mp m).2)
      have cs : s.card = t.card+1 := (Finset.card_erase_add_one pm).symm
      rw [← Finset.mul_prod_erase _ _ pm,cs,Nat.cast_add,Nat.cast_one]
      apply le_trans (mul_le_mul_of_nonneg_left step (sq_nonneg _))
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (by linarith : (0:ℝ)<p-1))]
      have l : (0:ℝ) ≤ t.card := by positivity
      nlinarith only [l,mul_nonneg (sub_nonneg.mpr lp) (show 0 ≤ (p:ℝ) by positivity)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h];simp
open Finset
lemma phiSq (N : ℕ) (hn : 4 ≤ N) : (N:ℝ)^2 ≤ 100 * Real.log N * (N.totient:ℝ)^2 := by
  let f := fun p : ℕ => (p:ℝ)/((p:ℝ)-1)
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors h).two_le
  have hN : 0 < N := by omega
  have ha : (2:ℕ)^N.primeFactors.card ≤ N := by
    calc
      _ = ∏ _ ∈ N.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod' hp
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hc := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ N.primeFactors.card)
    (by exact_mod_cast ha : (2:ℝ)^N.primeFactors.card ≤ N)
  rw [Real.log_pow] at hc
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ N) : (2:ℝ) ≤ N)
  have ht : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have ho := oddProd (N.primeFactors.erase 2) (by
    intro p h
    obtain ⟨ne,h⟩ := mem_erase.mp h
    exact ⟨Nat.prime_of_mem_primeFactors h, by have := hp p h; omega⟩)
  have hb : (∏ p ∈ N.primeFactors, f p ^ 2) ≤ 100 * Real.log N := by
    have hh : ((N.primeFactors.erase 2).card:ℝ) ≤ N.primeFactors.card := by
      exact_mod_cast card_le_card (erase_subset 2 N.primeFactors)
    have hh' : (N.primeFactors.card:ℝ) * (1/2) ≤ Real.log N := (mul_le_mul_of_nonneg_left ht (by positivity)).trans hc
    change (∏ p ∈ N.primeFactors.erase 2, f p ^ 2) ≤ _ at ho
    by_cases h2 : 2 ∈ N.primeFactors
    · rw [← mul_prod_erase _ (fun p => f p ^ 2) h2, show f 2 = 2 by norm_num [f]]
      linarith
    · rw [erase_eq_of_notMem h2] at ho
      linarith
  have he : (N.totient:ℝ) * ∏ p ∈ N.primeFactors, f p = N := by
    unfold f
    rw [prod_div_distrib, ← mul_div_assoc, div_eq_iff]
    · have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.totient_mul_prod_primeFactors N)
      simp only [Nat.cast_mul, Nat.cast_prod] at h
      rw [h]
      congr 1
      exact prod_congr rfl fun p h => by rw [Nat.cast_sub (by have := hp p h; omega), Nat.cast_one]
    · exact prod_ne_zero_iff.mpr fun p h => by
        have hh : (2:ℝ) ≤ p := by exact_mod_cast hp p h
        linarith
  rw [Finset.prod_pow] at hb
  calc
    _ = ((∏ p ∈ N.primeFactors, f p)^2) * (N.totient:ℝ)^2 := by rw [← mul_pow,mul_comm,he]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
open Filter in
lemma dyPi : ∀ᶠ X : ℕ in Filter.atTop, Real.log X * (((Finset.Icc 2 (4*X)).filter Nat.Prime).card:ℝ) ≤ 8 * X := by
  let π := fun x : ℕ => (Finset.Icc 2 x).filter Nat.Prime
  have p : Tendsto (fun x : ℕ => ((π x).card:ℝ) / ((x:ℝ) / Real.log x)) atTop (nhds 1) := by
    apply Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem.2.2.congr
    intro x
    unfold π
    congr 4 <;> first | rfl | (ext p; simp only [Finset.mem_filter,Finset.mem_Icc]) | apply Subsingleton.elim
  obtain ⟨m,hm⟩ := eventually_atTop.1 (p.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))
  refine eventually_atTop.2 ⟨max m 4,?_⟩
  intro X hX
  have hx : (4:ℝ) ≤ X := by exact_mod_cast (show 4 ≤ X by omega)
  have xp : (0:ℝ) < X := by linarith
  have xp4 : (1:ℝ) < ((4*X:ℕ):ℝ) := by push_cast;linarith
  have l := Real.log_pos xp4
  have a := (div_lt_iff₀ (div_pos (zero_lt_one.trans xp4) l)).mp (hm (4*X) (by omega))
  rw [← mul_div_assoc,lt_div_iff₀ l] at a
  have r := Real.log_le_log xp (show (X:ℝ) ≤ ((4*X:ℕ):ℝ) by push_cast;linarith)
  have cut := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (((Finset.Icc 2 (4*X)).filter Nat.Prime).card))
  unfold π at a
  push_cast at a cut
  linarith
set_option maxHeartbeats 800000 in
private lemma size {x b d l : ℝ} (xp : 0 < x) (dp : 0 < d) (lp : 100000 ≤ l)
    (up : l*b ≤ 8*x) (lo : (2*x)^2 ≤ 200*l*d^2) : 2*b ≤ d := by
  by_contra! lt
  have hl : 0 < l := by linarith
  have t : l*d < 16*x := by linarith only [up,mul_lt_mul_of_pos_left lt hl]
  have a := mul_self_lt_mul_self (show 0 ≤ l*d by positivity) t
  have w := mul_le_mul_of_nonneg_left lo hl.le
  nlinarith only [a,w,mul_le_mul_of_nonneg_right lp (sq_nonneg x),sq_pos_of_pos xp]

private lemma floor {x b d l t u : ℝ} (xp : 0 < x) (dp : 0 < d) (lp : 0 < l)
    (up : l*b ≤ 8*x) (lo : 1/32*x*d ≤ t) (v : t^2 ≤ 2*b*u^2) :
    1/16384*x*l*d^2 ≤ u^2 := by
  have a := mul_self_le_mul_self (show 0 ≤ 1/32*x*d by positivity) lo
  apply le_of_mul_le_mul_left _ xp
  linarith only [mul_le_mul_of_nonneg_left a lp.le, mul_le_mul_of_nonneg_left v lp.le,mul_le_mul_of_nonneg_right up (sq_nonneg u)]

set_option maxHeartbeats 1800000 in
lemma peakOfGood {X N : ℕ} (hx : 4 ≤ X) (hn : N ∈ Ioc (2*X) (4*X)) (he : Even N)
    (hl : 100000 ≤ Real.log X)
    (hp : Real.log X * (((Icc 2 (4*X)).filter Nat.Prime).card:ℝ) ≤ 8 * X)
    (phi : (N:ℝ)^2 ≤ 100 * Real.log N * (N.totient:ℝ)^2)
    (inst : NeZero N) (hg : good (1/32) X N inst) : peak (1/16384) X N inst := by
  classical
  letI : NeZero N := inst
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
  have hN : 4 ≤ N := by omega
  unfold peak
  intro w F T d E h
  change 1/32 * (X:ℝ) * d ≤ (T 1).re at hg
  let B := (univ : Finset (ZMod N)ˣ).filter (fun a => 0 < h a)
  have pos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have dp : 0 < d := by unfold d;exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
  have lp : 0 < Real.log X := by linarith
  have up : Real.log X * (B.card:ℝ) ≤ 8 * X := by
    apply le_trans _ hp
    apply mul_le_mul_of_nonneg_left _ lp.le
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun a : (ZMod N)ˣ => (a:ZMod N).val)
    · intro a ha
      have z := (mem_filter.mp ha).2
      have pr : (a:ZMod N).val.Prime := by
        by_contra bad
        simp [h,w,bad] at z
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,(ZMod.val_lt _).le.trans hi⟩,pr⟩
    · intro a _ b _ eq
      exact Units.ext (ZMod.val_injective N eq)
  have sl : Real.log N ≤ 2 * Real.log X := by
    have g : (N:ℝ) ≤ (X:ℝ)^2 := by
      exact_mod_cast (hi.trans (show 4*X ≤ X^2 by nlinarith))
    rw [show 2 * Real.log X = Real.log ((X:ℝ)^2) by rw [Real.log_pow];norm_num]
    exact Real.log_le_log (by positivity) g
  have lo' : (2*(X:ℝ))^2 ≤ 200*Real.log X*d^2 := by
    have b := pow_le_pow_left₀ (show 0 ≤ 2*(X:ℝ) by positivity) (show 2*(X:ℝ) ≤ N by exact_mod_cast lo.le) 2
    change (N:ℝ)^2 ≤ 100 * Real.log N * d^2 at phi
    linarith only [phi,b,mul_le_mul_of_nonneg_right sl (sq_nonneg d)]
  have bound : 2*B.card ≤ N.totient := by
    exact_mod_cast (size pos dp hl up lo' : 2*(B.card:ℝ) ≤ (N.totient:ℝ))
  have bp : 0 < B.card := by
    by_contra! le
    have zero (a : (ZMod N)ˣ) : h a = 0 := by
      have hh : ¬ 0 < h a := fun g => (Nat.not_lt.mpr le) (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
      have pp (a : (ZMod N)ˣ) : 0 ≤ w a := by
        unfold w;split
        · rename_i p;exact Real.log_nonneg (by exact_mod_cast p.one_le)
        · exact le_rfl
      exact le_antisymm (le_of_not_gt hh) (mul_nonneg (pp _) (pp _))
    have tr : T 1 = (d:ℂ) * ∑ a : (ZMod N)ˣ, (h a:ℂ) * (1 : DirichletCharacter ℂ N) (a:ZMod N) :=
      Conjectures.Goldbach.FerrNextLogTracePair N hN he 1
    simp only [zero,Complex.ofReal_zero,zero_mul,sum_const_zero,mul_zero] at tr
    rw [tr,Complex.zero_re] at hg
    exact (not_lt.mpr hg) (by positivity)
  obtain ⟨η,hη,hv⟩ := Conjectures.Goldbach.FerrNextLogLargeCoefficient N hN he bp bound
  exact ⟨η,hη,floor pos dp lp up hg hv⟩
end GDy
open Finset Filter GDy
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.FerrNextLogDyadicPeak : (by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let good := fun (N : ℕ) (_inst : NeZero N) =>
        letI : NeZero N := _inst
        (let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
        let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
        let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
        let d := (N.totient : ℝ)
        let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
        let h := fun a : (ZMod N)ˣ => w a * w (-a)
        ∃ η ∈ E, c * (X:ℝ) * Real.log (X:ℝ) * d^2 ≤ ‖T η‖^2)
    c * (X:ℝ) ≤ Real.log (X:ℝ) * ((((Finset.Ioc (2*X) (4*X)).filter (fun N => Even N ∧ ∃ hN : NeZero N, good N hN)).card : ℝ))) := by
  classical
  obtain ⟨M,hm,h⟩ := GDy.countPrimes
  have hl : ∀ᶠ X : ℕ in atTop, 100000 ≤ Real.log X :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _)
  obtain ⟨K,hk⟩ := eventually_atTop.1 (hl.and dyPi)
  refine ⟨1/16384,by norm_num,max M K,by omega,?_⟩
  intro X hx target
  have hm' : M ≤ X := by omega
  obtain ⟨a,b⟩ := h X hm'
  obtain ⟨l,p⟩ := hk X (by omega)
  have h4 := hm.trans hm'
  have c := GDy.grouped X h4 a b (GDy.dyTrace h4)
  have xp : 0 ≤ (X:ℝ) := by positivity
  refine le_trans (show 1/16384*(X:ℝ) ≤ 1/32*(X:ℝ) by linarith) (le_trans c ?_)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro N hn
  obtain ⟨i,e,inst,hg⟩ := mem_filter.mp hn
  have hN : 4 ≤ N := by have := (mem_Ioc.mp i).1;omega
  exact mem_filter.mpr ⟨i,e,inst,peakOfGood h4 i e l p (phiSq N hN) inst hg⟩
