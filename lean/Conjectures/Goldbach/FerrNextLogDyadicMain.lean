import Mathlib
import Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem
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
end GDy

theorem Conjectures.Goldbach.FerrNextLogDyadicMain : (by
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
        c * (X:ℝ) * d ≤ (T 1).re)
    c * (X:ℝ) ≤ Real.log (X:ℝ) * ((((Finset.Ioc (2*X) (4*X)).filter (fun N => Even N ∧ ∃ hN : NeZero N, good N hN)).card : ℝ))) := by
  classical
  obtain ⟨M,hm,h⟩ := GDy.countPrimes
  refine ⟨1/32,by norm_num,M,by omega,?_⟩
  intro X hx
  have hx4 := hm.trans hx
  obtain ⟨a,b⟩ := h X hx
  exact GDy.grouped X hx4 a b (GDy.dyTrace hx4)
