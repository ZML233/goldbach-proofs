import Conjectures.Goldbach.ZwsAll.Batch05
import Conjectures.Goldbach.ZwsAll.Batch03
import Conjectures.Goldbach.ZwsAll.Batch01

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventPrime -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Quadratic
open ArithmeticFunction Finset
open scoped Classical

def primeRows (N : ℕ) (z : ℝ) (q : ℕ) : Average :=
  weightedRows N (range N) id fun n =>
    if q ∣ N-n then starWeight N (starPrimes N z q) n / ((N:ℝ)/6) else 0

variable {N q n : ℕ} {z : ℝ}

theorem mask_value (P : List ℕ) (hn : n < N) :
    prefixMask N P (residue N n) =
      if ∀ p ∈ P, p ∣ N ∨ ¬ p ∣ N-n then 1 else 0 := by
  induction P with
  | nil => simp [prefixMask]
  | cons p P ih =>
    have he : n  %  p = N  %  p ↔ p ∣ N-n := Nat.modEq_iff_dvd' hn.le
    rw [prefixMask,SignedStep.extend,ih]
    by_cases hd : p ∣ N
    · simp [hit,hd]
    by_cases hp : p ∣ N-n <;> simp [hit,residue,he,hd,hp]

theorem mask_rough {P : List ℕ} (he : Even N) (hn : n < N)
    (hp : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hw : starWeight N (starPrimes N z q) n ≠ 0) :
    (∀ p ∈ P, p ∣ N ∨ ¬ p ∣ N-n) ↔ rough z (N-n) := by
  have hpow : IsPrimePow n := by
    by_contra h
    simp [starWeight,vonWeight,vonMangoldt_eq_zero_iff.mpr h] at hw
  have hgood (p : ℕ) (hpr : p.Prime) (hd : p ∣ N-n) : ¬ p ∣ N := by
    intro hd'
    have hpn : p ∣ n := (Nat.dvd_sub_iff_right hn.le hd').mp hd
    have hbase : p = n.minFac := by
      rw [← hpow.minFac_pow_factorization_eq] at hpn
      exact (Nat.prime_dvd_prime_iff_eq hpr (Nat.minFac_prime hpow.ne_one)).mp
        (hpr.dvd_of_dvd_pow hpn)
    have hmem : n.minFac ∈ starPrimes N z q := by
      rw [← hbase,mem_starPrimes (by omega : 0 < N)]
      exact ⟨hpr,Or.inr (Or.inl hd')⟩
    exact hw (ite_eq_left hmem)
  constructor
  · intro h p hm
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hnd := hgood p hpr hd
    have h3 : 3 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp he)
      have := hpr.two_le
      omega
    exact lt_of_not_ge fun hz => ((h p ((hp p).mpr ⟨hpr,h3,hz⟩)).resolve_left hnd) hd
  · intro h p hm
    obtain ⟨hpr,_,hz⟩ := (hp p).mp hm
    exact Or.inr fun hd => (h p (hpr.mem_primeFactors hd (by omega))).not_ge hz

theorem primeRows_root {P : List ℕ} (he : Even N)
    (hp : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    primeRows N z q (prefixMask N P) = starred N z q / ((N:ℝ)/6) := by
  unfold primeRows starred
  rw [Finset.sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then starWeight N (starPrimes N z q) n /
    ((N:ℝ)/6) else 0) * prefixMask N P (residue N n)) = _
  apply sum_congr rfl
  intro n hn
  rw [mask_value P (mem_range.mp hn)]
  by_cases hw : starWeight N (starPrimes N z q) n = 0
  · simp [hw]
  simp only [mask_rough he (mem_range.mp hn) hp hw]
  by_cases hd : q ∣ N-n <;> by_cases hr : rough z (N-n) <;> simp [hd,hr]

open SpectralChen.Intervals.Rows (V B V_pos B_pos)

def primeSample (N : ℕ) (z : ℝ) (q : ℕ) (P : List ℕ) (key : ℝ) (ref : Average) : Sample :=
  ⟨N,q,false,key,V N z / v (P ++ seven),primeRows N z q,ref,P⟩

structure PrimeInput (N : ℕ) (z : ℝ) (q : ℕ) (P : List ℕ) (key : ℝ) (ref : Average) : Prop where
  cover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  reference : ref (prefixMask N (P ++ seven)) = V N z / (q.totient:ℝ)
  clock : key / v (P ++ seven) ≤ 1.005 * (0.089 * Real.log N)
  estimates : (primeSample N z q P key ref).Estimates

namespace PrimeInput
variable {P : List ℕ} {key : ℝ} {ref : Average} (h : PrimeInput N z q P key ref)
include h

theorem v_positive : 0 < v (P ++ seven) :=
  v_pos h.estimates.odd

theorem identity (hn : 4 ≤ N) (he : Even N) (hq : 0 < q) :
    starred N z q * (q.totient : ℝ) = B .first N z *
      (1 + 1.005 * ((primeSample N z q P key ref).node P []).2) := by
  have hv := h.v_positive
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (primeSample N z q P key ref).factor [] =
      q.totient / ((V N z / v (P ++ seven)) * (1:ℝ)) * 1 := rfl
  simp only [Sample.node,state,Sample.E,SignedStep.measure,hfac]
  simp only [primeSample,mul_one,LinearMap.sub_apply,
    SignedStep.packet,B]
  rw [primeRows_root he h.cover,h.reference]
  field_simp
  ring

theorem scale {i : ℕ} (hn : 4 ≤ N)
    (hi : x i ≤ (0.496 - Real.log q / Real.log N) / (1.005*0.089)) :
    x i ≤ ((primeSample N z q P key ref).node P []).1 := by
  have hN := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hk : 0 < key := h.estimates.positive
  have hv := h.v_positive
  have hx : 0 ≤ x i := by unfold x; positivity
  have hclock := mul_le_mul_of_nonneg_left h.clock hx
  change x i ≤ (0.496 * Real.log N - (Real.log q + 0)) / (key / v (P ++ seven))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ (by norm_num)] at hi
  have hu := mul_le_mul_of_nonneg_right hi hN.le
  rw [sub_mul,div_mul_cancel₀ _ hN.ne'] at hu
  linarith only [hclock,hu]

theorem marked (hn : 4 ≤ N) (he : Even N) (hq : Nat.Prime q)
    {i : ℕ} (hi : 32 ≤ i) (hi' : i ≤ 180)
    (hs : x i ≤ (0.496 - Real.log q / Real.log N) / (1.005*0.089)) :
    starred N z q ≤ B .first N z * (1 + 1.005*((points false i:ℝ)/1000000000)) *
      (1/((q:ℝ)-1)) := by
  have h1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hp := h.estimates.root (b := false) (i := i) hi hi' (h.scale hn hs)
  have ht := h.identity hn he hq.pos
  rw [Nat.totient_prime hq,Nat.cast_sub hq.one_lt.le,Nat.cast_one] at ht
  rw [← div_eq_mul_one_div,le_div_iff₀ (by linarith : (0:ℝ) < q-1),ht]
  apply mul_le_mul_of_nonneg_left _ (B_pos hn .first z).le
  change ((primeSample N z q P key ref).node P []).2 ≤ (points false i:ℝ)/1000000000 at hp
  linarith only [hp]

end PrimeInput

theorem PrimeInput.unmarked {P : List ℕ} {key : ℝ} {ref : Average}
    (h : PrimeInput N z 1 P key ref) (hn : 4 ≤ N) (he : Even N) :
    B .first N z * (1 - 1.005*((points true 177:ℝ)/1000000000)) ≤ starred N z 1 := by
  have hs : x 177 ≤ (0.496 - Real.log (1:ℕ) / Real.log N) / (1.005*0.089) := by
    norm_num [x]
  have hp := h.estimates.root (b := true) (i := 177) (by decide) (by decide) (h.scale hn hs)
  have ht := h.identity hn he (by decide)
  rw [Nat.totient_one,Nat.cast_one,mul_one] at ht
  rw [ht]
  apply mul_le_mul_of_nonneg_left _ (B_pos hn .first z).le
  change -((primeSample N z 1 P key ref).node P []).2 ≤ (points true 177:ℝ)/1000000000 at hp
  linarith only [hp]

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventReference -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows (V)
open Finset

def fixBit (p : ℕ) (x : ℝ) (f : Outcome → ℝ) (ω : Outcome) :=
  f (Function.update ω p x)

def independent : List ℕ → Average
  | [] =>
    { toFun := fun f => f 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  | p::P =>
    { toFun := fun f => g p * independent P (fixBit p 1 f) +
        (1-g p) * independent P (fixBit p 0 f)
      map_add' := by
        intro f h
        have hadd (x : ℝ) : fixBit p x (f+h) = fixBit p x f + fixBit p x h := rfl
        rw [hadd,hadd,map_add,map_add]
        ring
      map_smul' := by
        intro c f
        have hsmul (x : ℝ) : fixBit p x (c • f) = c • fixBit p x f := rfl
        rw [hsmul,hsmul,map_smul,map_smul]
        simp only [RingHom.id_apply,smul_eq_mul]
        ring }

private theorem mask_update {p : ℕ} {P : List ℕ} (hn : p ∉ P)
    (N : ℕ) (x : ℝ) (ω : Outcome) :
    prefixMask N P (Function.update ω p x) = prefixMask N P ω := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    simp only [List.mem_cons,not_or] at hn
    obtain ⟨hne,hP⟩ := hn
    simp [prefixMask,SignedStep.extend,hit,Function.update_of_ne (Ne.symm hne),ih hP]

private theorem mask_bit {p : ℕ} {P : List ℕ} (hn : p ∉ P)
    (N : ℕ) (x : ℝ) :
    fixBit p x (prefixMask N (p::P)) =
      (1 - (if p ∣ N then 0 else x)) • prefixMask N P := by
  funext ω
  simp only [fixBit,prefixMask,SignedStep.extend,hit,mask_update hn,
    Function.update_self,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem independent_mask {P : List ℕ} (hP : P.Nodup) (N : ℕ) :
    independent P (prefixMask N P) =
    ∏ p ∈ P.toFinset.filter (fun p => ¬p ∣ N), (1-g p) := by
  induction P with
  | nil => simp [independent,prefixMask]
  | cons p P ih =>
    obtain ⟨hn,hP⟩ := List.nodup_cons.mp hP
    have hnm : p ∉ P.toFinset.filter (fun p => ¬p ∣ N) := by simp [hn]
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,mask_bit hn,map_smul,smul_eq_mul,
      ih hP,List.toFinset_cons,filter_insert]
    by_cases hd : p ∣ N
    · simp [hd]; ring
    · simp [hd,prod_insert hnm]

def primeReference (P : List ℕ) (q : ℕ) : Average :=
  (1 / (q.totient:ℝ)) • independent (P ++ seven)

theorem reference_value {P : List ℕ} {N q : ℕ} {z : ℝ} (hP : (P ++ seven).Nodup)
    (hc : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    primeReference P q (prefixMask N (P ++ seven)) = V N z / q.totient := by
  have hfin : (P ++ seven).toFinset.filter (fun p => ¬ p ∣ N) =
      (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) := by
    ext p
    simp only [mem_filter,List.mem_toFinset,hc,mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpr,h3,hz⟩,hd⟩
      exact ⟨Nat.le_floor hz,hpr,h3,hd⟩
    · rintro ⟨hp,hpr,h3,hd⟩
      have hz : 0 ≤ z := by
        by_contra! h
        rw [Nat.floor_of_nonpos h.le] at hp
        omega
      exact ⟨⟨hpr,h3,(Nat.cast_le.mpr hp).trans (Nat.floor_le hz)⟩,hd⟩
  rw [primeReference,LinearMap.smul_apply,smul_eq_mul,independent_mask hP,hfin,
      mul_comm,←div_eq_mul_one_div]
  rfl

theorem prime_input {P : List ℕ} {N q : ℕ} {z key : ℝ} (hP : (P ++ seven).Nodup)
    (hc : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hk : key / v (P ++ seven) ≤ 1.005 * (0.089 * Real.log N))
    (h : (primeSample N z q P key (primeReference P q)).Estimates) :
    PrimeInput N z q P key (primeReference P q) :=
  ⟨hc,reference_value hP hc,hk,h⟩

def bits (N : ℕ) (J : List ℕ) (ω : Outcome) := (J.map fun p => hit N p ω).prod

theorem bits_update {p N : ℕ} {J : List ℕ} (h : p ∉ J) (x : ℝ) (ω : Outcome) :
    bits N J (Function.update ω p x) = bits N J ω := by
  unfold bits
  congr 1
  apply List.map_congr_left
  intro a ha
  have hne : a ≠ p := by rintro rfl; contradiction
  simp [hit,Function.update_of_ne hne]

theorem independent_hits {P J : List ℕ} {N : ℕ} (hP : P.Nodup)
    (hnd : J.Nodup) (hJ : J ⊆ P) (ha : ∀ p ∈ J, ¬p ∣ N) :
    independent P (bits N J) = (J.map g).prod := by
  induction P generalizing J with
  | nil =>
    have h : J = [] := by
      cases J with
      | nil => rfl
      | cons p J => exact False.elim (by simpa using hJ (List.mem_cons_self ..))
    simp [h,bits,independent]
  | cons p P ih =>
    have hn := (List.nodup_cons.mp hP).2
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hp : p ∈ J
    · have hsub : J.erase p ⊆ P := by
        intro a ha
        obtain ⟨hne,hm⟩ := hnd.mem_erase_iff.mp ha
        exact (List.mem_cons.mp (hJ hm)).resolve_left hne
      have he := ih hn (hnd.erase p) hsub (fun a h => ha a (List.mem_of_mem_erase h))
      have hfix (x : ℝ) : fixBit p x (bits N J) = x • bits N (J.erase p) := by
        funext ω
        have hperm := ((List.perm_cons_erase hp).map
          (fun a => hit N a (Function.update ω p x))).prod_eq
        change (J.map _).prod = _
        rw [hperm,List.map_cons,List.prod_cons]
        change hit N p (Function.update ω p x) * bits N (J.erase p)
            (Function.update ω p x) = _
        rw [bits_update hnd.not_mem_erase]
        simp [hit,ha p hp]
      rw [hfix,hfix,one_smul,zero_smul,map_zero,he,((List.perm_cons_erase hp).map g).prod_eq]
      simp
    · have hsub : J ⊆ P := by
        intro a ha
        exact (List.mem_cons.mp (hJ ha)).resolve_left (by rintro rfl; contradiction)
      have hfix (x : ℝ) : fixBit p x (bits N J) = bits N J := funext (bits_update hp x)
      rw [hfix,hfix,ih hn hnd hsub ha]
      ring

theorem reference_hits {P J : List ℕ} {N q : ℕ} (hP : (P ++ seven).Nodup)
    (hnd : J.Nodup) (hJ : J ⊆ P ++ seven) (ha : ∀ p ∈ J, ¬p ∣ N) :
    primeReference P q (fun ω => (J.map (fun p => hit N p ω)).prod) =
      (1/((q.totient):ℝ)) * (J.map g).prod := by
  rw [primeReference,LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (fun z : ℝ => (1/(q.totient:ℝ))*z) (independent_hits hP hnd hJ ha)

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventLattice -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SignedStep

def restrictBy (F : Average) (B : Outcome → ℝ) : Average where
  toFun f := F (fun ω => B ω * f ω)
  map_add' := by
    intro f h
    simp only [Pi.add_apply,mul_add]
    exact F.map_add (fun ω => B ω*f ω) (fun ω => B ω*h ω)
  map_smul' := by
    intro c f
    have e : (fun ω => B ω * (c • f) ω) = c • (fun ω => B ω*f ω) := by
      funext ω
      simp [mul_left_comm]
    rw [e,map_smul,RingHom.id_apply]

theorem restrictBy_apply (F : Average) (B f : Outcome → ℝ) :
    restrictBy F B f = F (fun ω => B ω * f ω) := rfl

private theorem error_advance {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/8) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 1.25*l*(g*C)) (hb : |b-b₀| ≤ 1.25*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 2.5*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 1.25*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 1.25*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 1.25*l*g + g + 1.25*l + 1 ≤ 1.25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') (sub_nonneg.mpr hl')]
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ha (abs_sub _ _)).trans
  rw [abs_mul (g*l) a,abs_mul (g*l) b,abs_of_nonneg (mul_nonneg hg hl)]
  have hgl := mul_nonneg hg hl
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha' hgl)
    (mul_le_mul_of_nonneg_left hb' hgl))).trans
  linarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hgl hc)]

variable {N : ℕ} {A : List ℕ} {F : Average} {C : ℝ}

def HitsBound (N : ℕ) (F : Average) (A : List ℕ) (C : ℝ) : Prop :=
  ∀ J : List ℕ, J.Sublist A → |F (bits N J)| ≤ C * (J.map g).prod

theorem HitsBound.packet_error (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 9 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      2.5*l i*(C*(A.map g).prod) := by
  induction A generalizing F C i with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self,abs_zero]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    positivity
  | cons p A ih =>
    have ha : ∀ q ∈ A, 9 ≤ q := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    have hp : (9:ℝ) ≤ p := by exact_mod_cast hA p (List.mem_cons_self ..)
    have hg : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    have hg' : g p ≤ 1/8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₀ : HitsBound N F A C := fun J hJ => h J (List.Sublist.cons p hJ)
    let G := restrictBy F (hit N p)
    have h₁ : HitsBound N G A (g p*C) := by
      intro J hJ
      have hj := h (p::J) (List.Sublist.cons_cons p hJ)
      have he : G (bits N J) = F (bits N (p::J)) := by
        unfold G
        rw [restrictBy_apply]
        congr 1
      rw [he]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using hj
    have hp₀ := ih h₀ hc ha (i+1)
    have hp₁ := ih h₁ (mul_nonneg hg hc) ha (i+1)
    have hprod : 0 ≤ (A.map g).prod := by
      apply List.prod_nonneg
      intro a ha'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact (g_pos (show 3 ≤ q by have := ha q hq; omega)).1.le
    have hEq : packet (hit N) g l i (p::A) =
        (1+g p*l i) • (fun ω => hit N p ω * packet (hit N) g l (i+1) A ω) -
        (g p*l i) • packet (hit N) g l (i+1) A := by
      funext ω
      simp only [packet,reading,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hb : F (bits N (p::A)) = G (bits N A) := by
      unfold G
      rw [restrictBy_apply]
      congr 1
    have hr : C * ((p::A).map g).prod = g p * (C * (A.map g).prod) := by
      simp [mul_left_comm]
    rw [hr,hEq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hb]
    apply error_advance hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact h₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)

theorem lam_small {D : Sample} (hL : 1 ≤ D.L) (i : ℕ) :
    0 ≤ D.lam i ∧ D.lam i ≤ 1/100 ∧ D.lam (i+1) = D.lam i / 2 := by
  unfold Sample.lam
  have h : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_,?_⟩
  · have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hL) (pow_nonneg
      (by norm_num : (0:ℝ) ≤ 2) i)
    linarith
  · rw [pow_succ,div_div]
    ring

theorem Sample.packet_estimate {D : Sample} (hL : 1 ≤ D.L)
    {I A : List ℕ} (hA : ∀ p ∈ A, 9 ≤ p) {C : ℝ} (hc : 0 ≤ C)
    (h : HitsBound D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N (I ++ seven))) A C)
    (hf : 0 ≤ D.factor A) :
    -D.E I A ≤ D.factor A *
      (-(restrictBy (D.μ - D.μ₀) (prefixMask D.N (I ++ seven)) (bits D.N A)) +
        (2.5 * D.lam 1) * (C * (A.map g).prod)) := by
  have h₁ := (abs_le.mp (h.packet_error hc hA (lam_small hL) 1)).1
  unfold Sample.E SignedStep.measure
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hf
  simp only [restrictBy_apply] at h₁ ⊢
  linarith only [h₁]

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventMixed -/
section
noncomputable section
namespace SpectralChen.Resolvent
open Finset

def prob (N : ℕ) (I : List ℕ) := independent I (prefixMask N I)

theorem prob_cons {N p : ℕ} {I : List ℕ} (h : (p::I).Nodup) :
    prob N (p::I) = (if p ∣ N then 1 else 1-g p) * prob N I := by
  obtain ⟨hn,hi⟩ := List.nodup_cons.mp h
  have hp : p ∉ I.toFinset.filter (fun p => ¬p ∣ N) := by simp [hn]
  unfold prob
  rw [independent_mask h,independent_mask hi,List.toFinset_cons,filter_insert]
  by_cases hd : p ∣ N <;> simp [hd,prod_insert hp]

theorem prob_range {N : ℕ} {I : List ℕ} (h : I.Nodup) (ho : ∀ p ∈ I, 3 ≤ p) :
    v I ≤ prob N I ∧ prob N I ≤ 1 ∧ 0 < v I := by
  induction I with
  | nil => simp [prob,independent_mask h,v]
  | cons p I ih =>
    rw [v,prob_cons h]
    obtain ⟨h1,h2,h3⟩ := ih (List.nodup_cons.mp h).2 (fun a ha => ho a (List.mem_cons_of_mem p ha))
    have hg := g_pos (ho p List.mem_cons_self)
    have hg1 := sub_pos.mpr hg.2
    have hg2 : 1-g p ≤ 1 := by linarith [hg.1]
    have h4 : 1-g p ≤ if p ∣ N then (1:ℝ) else 1-g p := by split <;> simp [hg2]
    have h5 : (if p ∣ N then (1:ℝ) else 1-g p) ≤ 1 := by split <;> simp [hg2]
    exact ⟨mul_le_mul h4 h1 h3.le (hg1.le.trans h4),
      mul_le_one₀ h5 (h3.le.trans h1) h2,mul_pos hg1 h3⟩

theorem prob_prefix {N : ℕ} {J I : List ℕ} (h : (J ++ I).Nodup)
    (ho : ∀ p ∈ J ++ I, 3 ≤ p) :
    prob N I * v (J ++ I) ≤ prob N (J ++ I) * v I := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.cons_append] at h ho ⊢
    have ht := (List.nodup_cons.mp h).2
    have hu : ∀ a ∈ J ++ I, 3 ≤ a := fun a ha => ho a (List.mem_cons_of_mem _ ha)
    have hv : 0 < v I := (prob_range (N:=N) (ht.sublist (List.sublist_append_right J I))
      (fun a ha => hu a (by simp [ha]))).2.2
    have hp := prob_range (N:=N) ht hu
    have hg := g_pos (ho p List.mem_cons_self)
    have hd : 1-g p ≤ if p ∣ N then (1:ℝ) else 1-g p := by split <;> linarith [hg.1]
    rw [prob_cons h,v]
    linarith only [mul_le_mul_of_nonneg_left (ih ht hu) (sub_nonneg.mpr hg.2.le),
      mul_le_mul_of_nonneg_right hd (mul_nonneg (hp.2.2.le.trans hp.1) hv.le)]

private theorem mask_fixed {p : ℕ} {I : List ℕ} (hn : p ∉ I)
    (N : ℕ) (x : ℝ) (ω : Outcome) :
    prefixMask N I (Function.update ω p x) = prefixMask N I ω := by
  induction I with
  | nil => rfl
  | cons q I ih =>
    simp only [List.mem_cons,not_or] at hn
    simp [prefixMask,SignedStep.extend,hit,Function.update_of_ne (Ne.symm hn.1),ih hn.2]

theorem mixed_hits {N : ℕ} {J I A : List ℕ} (hd : (J ++ I).Nodup)
    (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    independent (J ++ I) (fun ω => prefixMask N I ω * bits N A ω) =
      prob N I * (A.map g).prod := by
  induction ha with
  | slnil => simp [prob,bits]
  | cons p ha ih =>
    rename_i A J
    rw [List.cons_append] at hd ⊢
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hI : p ∉ I := fun h => hn (by simp [h])
    have hp : p ∉ A := fun h => hn (by simp [ha.subset h])
    have hfix (x : ℝ) : fixBit p x (fun ω => prefixMask N I ω * bits N A ω) =
        (fun ω => prefixMask N I ω * bits N A ω) := by
      funext ω
      simp only [fixBit,mask_fixed hI,bits_update hp]
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,hfix,ih ht hact]
    ring
  | cons_cons p ha ih =>
    rename_i A J
    rw [List.cons_append] at hd ⊢
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hI : p ∉ I := fun h => hn (by simp [h])
    have hp : p ∉ A := fun h => hn (by simp [ha.subset h])
    have hc := hact p List.mem_cons_self
    have hx : ∀ a ∈ A, ¬a ∣ N := fun a h => hact a (List.mem_cons_of_mem _ h)
    have hfix (x : ℝ) : fixBit p x (fun ω => prefixMask N I ω * bits N (p::A) ω) =
        x • (fun ω => prefixMask N I ω * bits N A ω) := by
      funext ω
      have hb (u : Outcome) : bits N (p::A) u = hit N p u * bits N A u := rfl
      simp only [fixBit,hb,mask_fixed hI,bits_update hp,Pi.smul_apply,smul_eq_mul]
      simp [hit,hc,mul_left_comm]
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,hfix,one_smul,zero_smul,map_zero,
      ih ht hx,List.map_cons,List.prod_cons]
    ring

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventCap -/
section
noncomputable section
namespace SpectralChen.Resolvent

theorem g_product_pos {A : List ℕ} (ha : ∀ p ∈ A, 3 ≤ p) : 0 < (A.map g).prod := by
  induction A with
  | nil => simp
  | cons p A ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_pos (g_pos (ha p List.mem_cons_self)).1
      (ih fun a h => ha a (List.mem_cons_of_mem _ h))

theorem factor_cancel {A : List ℕ} (ha : ∀ p ∈ A, 3 ≤ p) :
    (A.map (fun p => (p:ℝ)-1)).prod * (A.map g).prod = 1 := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp : (3:ℝ) ≤ p := by exact_mod_cast ha p List.mem_cons_self
    have ht := ih fun a h => ha a (List.mem_cons_of_mem _ h)
    change ((p-1:ℝ)*(A.map (fun p => (p:ℝ)-1)).prod) * (g p * (A.map g).prod) = 1
    rw [mul_mul_mul_comm,ht]
    rw [show g p = 1/((p:ℝ)-1) from rfl]
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith]

namespace Sample

def unitMass (D : Sample) : ℝ := D.M / D.Q.totient

def mixed (N : ℕ) (I J : List ℕ) (ω : Outcome) :=
  prefixMask N (I ++ seven) ω * bits N J ω

variable {D : Sample} {I A : List ℕ} {k : ℝ}

structure LatticeBounds (D : Sample) (I A : List ℕ) (k : ℝ) : Prop where
  large : 1 ≤ D.L
  scale : 1 ≤ D.C
  conductor : 0 < D.Q
  primes : ∀ p ∈ A, 9 ≤ p
  budget : 1 ≤ k
  small : 2.5*D.lam 1*k ≤ 0.005*v (I ++ seven)
  actual : ∀ J : List ℕ, J.Sublist A →
    0 ≤ D.μ (mixed D.N I J) ∧ D.μ (mixed D.N I J) ≤ k * D.unitMass * (J.map g).prod
  reference : ∀ J : List ℕ, J.Sublist A →
    0 ≤ D.μ₀ (mixed D.N I J) ∧ D.μ₀ (mixed D.N I J) ≤ D.unitMass * (J.map g).prod
  main : D.μ₀ (mixed D.N I A) ≤ D.C * v (I ++ seven) * D.unitMass * (A.map g).prod

theorem LatticeBounds.lattice (h : LatticeBounds D I A k) :
    -D.E I A ≤ 1.005 * v (I ++ seven) := by
  have hc : 0 < D.C := lt_of_lt_of_le zero_lt_one h.scale
  have hq := Nat.totient_pos.mpr h.conductor
  have hm : 0 < D.M := by unfold M; split <;> norm_num
  have hu : 0 < D.unitMass := by unfold unitMass; positivity
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.budget
  have ha : ∀ p ∈ A, 3 ≤ p := fun p hp => le_trans (by decide) (h.primes p hp)
  have hG := g_product_pos ha
  have hcancel : D.factor A * (D.unitMass * (A.map g).prod) = 1 / D.C := by
    unfold factor unitMass
    rw [mul_mul_mul_comm, factor_cancel ha]
    field_simp
  have hf : 0 ≤ D.factor A :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) hcancel.ge) (mul_pos hu hG)
  have hbound : HitsBound D.N
      (restrictBy (D.μ - D.μ₀) (prefixMask D.N (I ++ seven))) A (k * D.unitMass) := by
    intro J hj
    have hJ := g_product_pos (A:=J) fun p hp => ha p (hj.subset hp)
    obtain ⟨a,b⟩ := h.actual J hj
    obtain ⟨c,d⟩ := h.reference J hj
    have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le h.budget) hJ.le
    change |D.μ (mixed D.N I J) - D.μ₀ (mixed D.N I J)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a,d,hd],by linarith only [b,c]⟩
  refine (packet_estimate h.large h.primes (mul_pos hk hu).le hbound hf).trans ?_
  change D.factor A * (-(D.μ (mixed D.N I A) - D.μ₀ (mixed D.N I A)) + _) ≤ _
  have ha₀ := (h.actual A (List.Sublist.refl A)).1
  have hM : D.factor A * D.μ₀ (mixed D.N I A) ≤ v (I ++ seven) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h.main hf
    _ = (D.C * v (I ++ seven)) * (D.factor A * (D.unitMass * (A.map g).prod)) := by ring
    _ = _ := by rw [hcancel]; field_simp
  have he : D.factor A * (2.5*D.lam 1*(k*D.unitMass*(A.map g).prod)) ≤
      0.005 * v (I ++ seven) := calc
    _ = (2.5*D.lam 1*k) * (D.factor A * (D.unitMass * (A.map g).prod)) := by ring
    _ ≤ 2.5*D.lam 1*k := by
      rw [hcancel]
      have := (lam_small h.large 1).1
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hc).mpr h.scale)
    _ ≤ _ := h.small
  linarith only [he,hM,mul_nonneg hf ha₀]

end Sample
end SpectralChen.Resolvent

end
end

/- SpectralChen.Samples.GlobalProductAmplitude -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.SignedStep
open Real

structure ModulusCost (F : ℕ → ℝ) : Prop where
  pos : ∀ d, 0 ≤ F d
  down : ∀ p d, 3 ≤ p → F (p*d) ≤ F d
  up : ∀ p d, 3 ≤ p → g p * F d ≤ F (p*d)

def ProductBound (N : ℕ) (Δ : Average) (K : List ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ J : List ℕ, J.Nodup → J ⊆ K → (∀ p ∈ J, ¬p ∣ N) → |Δ (bits N J)| ≤ F J.prod

namespace ProductBound

variable {N : ℕ} {Δ : Average} {K I A J : List ℕ} {F : ℕ → ℝ}

theorem any (h : ProductBound N Δ K F) (hf : ModulusCost F) (hJ : J.Nodup) (hs : J ⊆ K) :
    |Δ (bits N J)| ≤ F J.prod := by
  by_cases ha : ∀ p ∈ J, ¬p ∣ N
  · exact h J hJ hs ha
  push Not at ha
  obtain ⟨p,hp,hd⟩ := ha
  have he : bits N J = 0 := by
    funext ω
    have hm : (0:ℝ) ∈ J.map (fun r => hit N r ω) :=
      List.mem_map.mpr ⟨p,hp,by simp [hit,hd]⟩
    exact List.prod_eq_zero hm
  rw [he,map_zero,abs_zero]
  exact hf.pos _

theorem mask_bound (h : ProductBound N Δ K F) (hf : ModulusCost F)
    (ho : ∀ p ∈ I, 3 ≤ p)
    (hd : (I ++ J).Nodup) (hs : I ++ J ⊆ K) :
    |Δ (fun ω => prefixMask N I ω * bits N J ω)| ≤ 2^I.length * F J.prod := by
  induction I generalizing J with
  | nil =>
    simp only [List.nil_append] at hd hs
    simpa [prefixMask] using h.any hf hd hs
  | cons p I ih =>
    rw [List.cons_append] at hd hs
    have hs' : I ++ J ⊆ K := fun _ hx => hs (List.mem_cons_of_mem _ hx)
    have ho' : ∀ r ∈ I, 3 ≤ r := fun r hr => ho r (List.mem_cons_of_mem p hr)
    have ha := ih (J:=J) ho' (List.nodup_cons.mp hd).2 hs'
    have hb := ih (J:=p::J) ho' (List.perm_middle.nodup_iff.mpr hd)
      (fun _ hx => hs (List.perm_middle.mem_iff.mp hx))
    have he : (fun ω => prefixMask N (p::I) ω * bits N J ω) =
        (fun ω => prefixMask N I ω * bits N J ω) -
        (fun ω => prefixMask N I ω * bits N (p::J) ω) := by
      funext ω
      simp only [Pi.sub_apply,prefixMask,extend,bits,List.map_cons,List.prod_cons]
      ring
    rw [he,map_sub,List.length_cons,pow_succ]
    rw [List.prod_cons] at hb
    have hprice := mul_le_mul_of_nonneg_left (hf.down p J.prod (ho p List.mem_cons_self))
      (by positivity : (0:ℝ) ≤ 2^I.length)
    exact (abs_sub _ _).trans (by linarith only [ha,hb,hprice])

theorem packet_bound (h : ProductBound N Δ K F) (hf : ModulusCost F)
    (D : Sample) (hL : 1 ≤ D.L)
    (ho : ∀ p ∈ I, 3 ≤ p) (hp : ∀ p ∈ A, 3 ≤ p)
    (hd : (A ++ (I ++ J)).Nodup) (hs : A ++ (I ++ J) ⊆ K) (n : ℕ) :
    |Δ (fun ω => packet (hit N) g D.lam n A ω * (prefixMask N I ω * bits N J ω))| ≤
      (1 + 4 * D.lam n) * (2^I.length * F (A.prod * J.prod)) := by
  induction A generalizing n J with
  | nil =>
    simp only [List.nil_append] at hd hs
    simp only [packet,List.prod_nil,one_mul]
    have hF := hf.pos J.prod
    have hlam : 0 ≤ D.lam n := by unfold Sample.lam; positivity
    exact (h.mask_bound hf ho hd hs).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  | cons p A ih =>
    rw [List.cons_append] at hd hs
    have hp' := g_pos (hp p List.mem_cons_self)
    have hA : ∀ r ∈ A, 3 ≤ r := fun r hr => hp r (List.mem_cons_of_mem p hr)
    have ha := ih (J:=J) hA (List.nodup_cons.mp hd).2
      (fun _ hx => hs (List.mem_cons_of_mem p hx)) (n+1)
    have he' : (A ++ (I ++ p :: J)).Perm (p :: (A ++ (I ++ J))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    have hb := ih (J:=p::J) hA (he'.nodup_iff.mpr hd)
      (fun _ hx => hs (he'.mem_iff.mp hx)) (n+1)
    let T := fun J' : List ℕ => fun ω =>
      packet (hit N) g D.lam (n+1) A ω * (prefixMask N I ω * bits N J' ω)
    let c := g p * D.lam n
    have he : (fun ω => packet (hit N) g D.lam n (p::A) ω * (prefixMask N I ω * bits N J ω)) =
        (1+c) • T (p::J) - c • T J := by
      funext ω
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,T,bits,List.map_cons,List.prod_cons,
        packet,reading,c]
      ring
    have hlam : 0 ≤ D.lam n := by unfold Sample.lam; positivity
    have hc : 0 ≤ c := mul_nonneg hp'.1.le hlam
    have hc' : 2*c ≤ D.lam n := by
      have hh : (3:ℝ) ≤ p := by exact_mod_cast hp p List.mem_cons_self
      have hg : g p ≤ 1/2 := by unfold g; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      unfold c
      linarith only [mul_le_mul_of_nonneg_right hg hlam]
    have hlam' : D.lam (n+1) = D.lam n / 2 := by
      unfold Sample.lam
      rw [pow_succ]
      ring
    have hlam'' : D.lam n ≤ 1/6 := by
      have h₁ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have h₂ : 1 ≤ D.L^2 := one_le_pow₀ hL
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6)
      linarith only [mul_le_mul h₁ h₂ (by norm_num) (by positivity)]
    have hcoef : (1 + c + D.lam n)*(1+4*D.lam (n+1)) ≤ 1 + 4*D.lam n := by
      rw [hlam']
      linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 1+4*(D.lam n/2)),
        mul_le_mul_of_nonneg_right hlam'' hlam]
    rw [List.prod_cons,mul_left_comm A.prod p] at hb
    have hmove := hf.up p (A.prod*J.prod) (hp p List.mem_cons_self)
    have hnext : 0 ≤ 1+4*D.lam (n+1) := by rw [hlam']; positivity
    have hmiss := mul_le_mul_of_nonneg_left hmove
      (by positivity : 0 ≤ D.lam n * (1+4*D.lam (n+1)) * 2^I.length)
    have hF := hf.pos (p*(A.prod*J.prod))
    rw [List.prod_cons,mul_assoc]
    rw [he,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (by linarith : 0 ≤ 1+c)]
    apply (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+c))
      (mul_le_mul_of_nonneg_left ha hc)).trans
    have hh := mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ 2^I.length * F (p*(A.prod*J.prod)))
    unfold c at *
    linarith only [hh,hmiss]

theorem seven_bound (h : ProductBound N Δ K F) (hf : ModulusCost F)
    (D : Sample) (hL : 4600 ≤ D.L) (hp : ∀ p ∈ A, 3 ≤ p)
    (hd : (A ++ seven).Nodup) (hs : A ++ seven ⊆ K) :
    |Δ (fun ω => prefixMask N seven ω * packet (hit N) g D.lam 1 A ω)| ≤
      128 * 1.001 * F A.prod := by
  have ho : ∀ p ∈ seven, 3 ≤ p := by simp [seven]
  have hu := h.packet_bound (I:=seven) (J:=[]) hf D (by linarith) ho hp
    (by simpa only [List.append_nil] using hd) (by simpa only [List.append_nil] using hs) 1
  have hlam : D.lam 1 ≤ 0.00025 := by
    have h1 : 0 < D.L := by linarith only [hL]
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL]
  have hlen : seven.length = 7 := rfl
  simp only [bits,List.map_nil,List.prod_nil,mul_one,hlen] at hu
  simp_rw [mul_comm (prefixMask _ _ _)]
  exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right hlam (hf.pos A.prod)])

end ProductBound
end SpectralChen.Resolvent
end
end

/- SpectralChen.Samples.GlobalLocalBand -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Finset DirichletCharacter SpectralChen.Resolvent
open scoped Classical
local instance weiRootsGlobalLocalBand (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m

variable {p d N : ℕ} {w : ℕ → ℝ} {M ε : ℝ}

theorem off_norm {X Y Z : ℂ} {f e : ℝ} (hf : 1 ≤ f)
    (he : Z + X = (f:ℂ) * (X-Y)) (hx : ‖X‖ ≤ e) (hz : ‖Z‖ ≤ (f-1)*e) :
    ‖Y‖ ≤ (2*(1-1/f))*e := by
  have hf' : 0 < f := by linarith only [hf]
  have h : (f:ℂ) * Y = ((f-1:ℝ):ℂ) * X - Z := by
    push_cast
    linear_combination he
  have hu := norm_sub_le (((f-1:ℝ):ℂ) * X) Z
  rw [← h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hf',abs_of_nonneg (sub_nonneg.mpr hf)] at hu
  apply le_of_mul_le_mul_left _ hf'
  have hl : f * (2*(1-1/f)*e) = 2*(f-1)*e := by field_simp
  rw [hl]
  linarith only [hu,hz,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hf)]

theorem Band.exclude [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hw : Support N (p*d) w) (hc : p.Coprime d) (hN : N.Coprime p)
    (hp : p.Prime) :
    Band N d (off N p w) ((1-g p)*M) (2*(1-g p)*ε) := by
  intro χ
  have hf : 1 ≤ (p.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
  have hg : g p = 1/(p.totient:ℝ) := by
    rw [g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hfn : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  rw [hg]
  refine off_norm hf ?_ (h.restrict hw χ) (h.nonprincipal hc χ)
  have ht := modes hw hN χ
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ,ite_eq_left hχ]
    push_cast
    field_simp
    linear_combination ht
  · simpa [hχ] using ht

theorem Support.drop (hw : Support N (p*d) w) : Support N d w :=
  fun n hn h => (Nat.coprime_mul_iff_right.mp (hw n hn h)).2

theorem Support.exclude (hw : Support N (p*d) w) : Support N d (off N p w) := by
  intro n hn hh
  exact hw.drop n hn (fun he => hh (by simp [off,he]))

theorem Band.widen (h : Band N d w M ε) {δ : ℝ} (hle : ε ≤ δ) :
    Band N d w M δ := fun χ => (h χ).trans hle

theorem Band.ap_bound [NeZero d] (h : Band N d w M ε) (hc : N.Coprime d) :
    |ap N d w - M / d.totient| ≤ ε := by
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have hi : IsUnit (N : ZMod d)⁻¹ := by
    have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
    have h : IsUnit ((N:ℤ) : ZMod d) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  have he : (((d.totient:ℝ)*ap N d w - M:ℝ):ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        (transform N w χ - if χ = 1 then (M:ℂ) else 0) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sub,
      sum_sub_distrib,sum_orthogonal hc,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
      MulChar.one_apply hi,one_mul]
  apply le_of_mul_le_mul_left _ ht
  conv_lhs => lhs; rw [← abs_of_pos ht]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ ht.ne',← Real.norm_eq_abs,← Complex.norm_real,he]
  have hc' : (d.totient:ℝ)*ε = ∑ _χ : DirichletCharacter ℂ d, ε := by
    rw [sum_const,card_univ,char_card,nsmul_eq_mul]
  rw [hc']
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun χ _ => by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    have hh := h χ
    by_cases heq : χ = 1 <;> simpa only [heq, ite_true, ite_false] using hh

end SpectralChen.Intervals.Rows.Quadratic.Local
end
end

/- SpectralChen.Samples.GlobalSignedAmplitude -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.SignedStep

def MonomialBound (N : ℕ) (Δ : Average) (K : List ℕ) (ε : ℝ) : Prop :=
  ∀ J : List ℕ, J.Nodup → J ⊆ K → (∀ p ∈ J, ¬p ∣ N) → |Δ (bits N J)| ≤ ε

namespace MonomialBound
variable {N : ℕ} {Δ : Average} {K A : List ℕ} {ε : ℝ}

theorem seven_bound (h : MonomialBound N Δ K ε) (hε : 0 ≤ ε)
    (D : Sample) (hL : 4600 ≤ D.L) (hp : ∀ p ∈ A, 3 ≤ p)
    (hd : (A ++ seven).Nodup) (hs : A ++ seven ⊆ K) :
    |Δ (fun ω => prefixMask N seven ω * packet (hit N) g D.lam 1 A ω)| ≤
      128 * 1.001 * ε := by
  have hF : ModulusCost (fun _ => ε) :=
    ⟨fun _ => hε,fun _ _ _ => le_rfl,fun _ _ hp =>
      mul_le_of_le_one_left hε (g_pos hp).2.le⟩
  exact ProductBound.seven_bound (F:=fun _ => ε) h hF D hL hp hd hs

end MonomialBound
end SpectralChen.Resolvent
end
end

/- SpectralChen.Prime.GlobalStarRows -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset ArithmeticFunction
open scoped Classical

variable {N t q d : ℕ} {z y : ℝ}

theorem star_nonneg (E : Finset ℕ) (ht : t < N) : 0 ≤ starWeight N E t := by
  unfold starWeight
  split
  · exact le_rfl
  · exact von_nonneg ht

theorem star_le_von (E : Finset ℕ) (ht : t < N) :
    starWeight N E t ≤ vonWeight N t := by
  unfold starWeight
  split
  · exact von_nonneg ht
  · exact le_rfl

theorem star_at_prime (hp : t.Prime) (ht : t < N) (hc : t.Coprime N) (hz : z < (t:ℝ))
    (hq : q ∣ N-t) :
    starWeight N (starPrimes N z q) t = weight .first N t := by
  have hN : 0 < N := by omega
  have hd := hp.coprime_iff_not_dvd.mp hc
  have h0 : t ≠ q := by
    rintro rfl
    exact hd ((Nat.dvd_sub_iff_left ht.le (dvd_refl t)).mp hq)
  have h1 : t ∉ (range (⌊z⌋₊+1)).filter Nat.Prime := by
    intro h
    have ht' := mem_range.mp (mem_filter.mp h).1
    by_cases hzz : 0 ≤ z
    · exact hz.not_ge ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp ht')).trans (Nat.floor_le hzz))
    · rw [Nat.floor_of_nonpos (le_of_not_ge hzz)] at ht'
      exact (not_lt.mpr hp.pos) ht'
  have h2 : t ∉ N.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  have h3 : t ∉ starPrimes N z q := by simp [starPrimes,h1,h2,h0]
  rw [starWeight, hp.minFac_eq, ite_eq_right h3, von_prime hp]
  rfl

theorem weight_first_cap (ht : t ∈ rows .first N z) :
    weight .first N t ≤ Real.log N / 4 := by
  obtain ⟨h,hp,-⟩ := mem_rows.mp ht
  have hlog := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < t)
    (by exact_mod_cast h.le : (t:ℝ) ≤ N)
  have he : weight .first N t = vonWeight N t := (von_prime hp).symm
  rw [he,vonWeight,vonMangoldt_apply_prime hp]
  linarith only [hlog,mul_le_mul_of_nonneg_left (kernel_bounds h).2 (log_natCast_nonneg t)]

theorem band_zero (hq : q ∈ band N z y) (hd : q ∣ N) :
    S .first N z q = 0 := by
  have hp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2.1
  apply sum_eq_zero
  intro t ht
  have ht' := mem_rows.mp ht
  apply ite_eq_right
  intro h
  have hqt : q ∣ t := (Nat.dvd_sub_iff_right ht'.1.le hd).mp h
  exact hp.not_dvd_one (by rw [← ht'.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hqt hd)

theorem marked_le_star (N q : ℕ) (z : ℝ) :
    S .first N z q ≤ starred N z q + (⌊z⌋₊+1:ℕ) * (Real.log N / 4) := by
  let F : ℕ → ℝ := fun n => if q ∣ N-n ∧ rough z (N-n)
    then starWeight N (starPrimes N z q) n else 0
  have hne (n : ℕ) (hn : n < N) : 0 ≤ F n := by
    unfold F
    split
    · exact star_nonneg _ hn
    · exact le_rfl
  have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
  have he : ∑ t ∈ rows .first N z, F t ≤ starred N z q :=
    sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hne _ (mem_range.mp ht)
  let s := (rows .first N z).filter (fun t : ℕ => (t:ℝ) ≤ z)
  have hcard : s.card ≤ ⌊z⌋₊+1 := by
    rw [← card_range (⌊z⌋₊+1)]
    apply card_le_card
    intro t ht
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (mem_filter.mp ht).2))
  calc
    S .first N z q ≤ (∑ t ∈ rows .first N z, F t) + ∑ _t ∈ s, Real.log N / 4 := by
      unfold S s
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨h,hp,hc,_,_,hr⟩ := mem_rows.mp ht
      by_cases hl : (t:ℝ) ≤ z
      · rw [ite_eq_left hl]
        split
        · exact (weight_first_cap ht).trans (le_add_of_nonneg_left (hne t h))
        · exact add_nonneg (hne t h) (div_nonneg (log_natCast_nonneg _) (by norm_num))
      rw [ite_eq_right hl,add_zero]
      split
      · rename_i hq
        exact le_of_eq (show weight .first N t = F t by
          unfold F
          rw [ite_eq_left ⟨hq,hr⟩, star_at_prime hp h hc (lt_of_not_ge hl) hq])
      · exact hne t h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact add_le_add he (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg (log_natCast_nonneg _) (by norm_num)))

theorem proper_power_base {n : ℕ} (hn : n < N) (h : IsPrimePow n) (h' : ¬ n.Prime) :
    n.minFac ≤ ⌊√N⌋₊ := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have hk' : k ≠ 1 := by rintro rfl; simp [hp] at h'
  have hle : p^2 ≤ N := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k)).trans hn.le
  rw [Nat.pow_minFac hk.ne',hp.minFac_eq]
  exact Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast hle))

theorem omitted_powers (hN : 0 < N) :
    (∑ t ∈ range N, if ¬t.Prime then vonWeight N t else 0)
       ≤ (⌊√N⌋₊+1:ℕ) * (Real.log N / 4) := by
  let r := (range (⌊√N⌋₊+1)).filter Nat.Prime
  have hcard : r.card ≤ ⌊√N⌋₊ + 1 := (card_filter_le _ _).trans (by rw [card_range])
  calc
    _ ≤ ∑ p ∈ r, chainMass N p := by
      unfold chainMass
      rw [sum_comm (s:=r)]
      refine sum_le_sum fun t ht => ?_
      have hn := mem_range.mp ht
      have hne (p : ℕ) (_ : p ∈ r) : 0 ≤ if t.minFac = p then vonWeight N t else 0 :=
        ite_nonneg (von_nonneg hn) le_rfl
      split
      · rename_i hp
        by_cases ht' : IsPrimePow t
        · have hm : t.minFac ∈ r := mem_filter.mpr
            ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (proper_power_base hn ht' hp)),
              Nat.minFac_prime ht'.ne_one⟩
          exact (show vonWeight N t = (if t.minFac = t.minFac then vonWeight N t else 0)
            by simp).le.trans (single_le_sum hne hm)
        · simp [vonWeight,vonMangoldt_eq_zero_iff.mpr ht']
      · exact sum_nonneg hne
    _ ≤ ∑ _p ∈ r, Real.log N / 4 :=
      sum_le_sum fun p hp => chainMass_log hN (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem unmarked_le_row (hN : 0 < N) (hz : 53 ≤ z) :
    starred N z 1 ≤ S .first N z 1 + ((⌊√N⌋₊:ℝ)+2) * (Real.log N / 4) := by
  let E := starPrimes N z 1
  let F (n : ℕ) := if n ∈ rows .first N z then weight .first N n else 0
  let G (n : ℕ) := if n = N-1 then Real.log N / 4 else 0
  have hf : ∑ n ∈ range N, F n = S .first N z 1 := by
    have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
    simp only [F,S,one_dvd,ite_true,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  have hg : ∑ n ∈ range N, G n = Real.log N / 4 := by
    simp [G,mem_range,show N-1 < N by omega]
  have hf0 (n : ℕ) : 0 ≤ F n := by
    unfold F
    split
    · exact weight_nonneg ‹_›
    · exact le_rfl
  have hg0 (n : ℕ) : 0 ≤ G n := ite_nonneg
    (div_nonneg (log_natCast_nonneg _) (by norm_num)) le_rfl
  calc
    _ ≤ ∑ n ∈ range N, (F n + (if ¬n.Prime then vonWeight N n else 0) + G n) := by
      refine sum_le_sum fun n hn => ?_
      have hn' := mem_range.mp hn
      have hne := von_nonneg hn'
      by_cases hp : n.Prime
      · simp only [hp,not_true_eq_false,ite_false,add_zero]
        split
        · rename_i hr
          by_cases hb : n ∈ E
          · rw [starWeight,hp.minFac_eq,ite_eq_left hb]
            exact add_nonneg (hf0 _) (hg0 _)
          by_cases h1 : n = N-1
          · apply (star_le_von _ hn').trans
            refine le_trans ?_ (le_add_of_nonneg_left (hf0 n))
            unfold G
            rw [ite_eq_left h1, vonWeight,vonMangoldt_apply_prime hp]
            have hlog := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n)
              (by exact_mod_cast hn'.le : (n:ℝ) ≤ N)
            linarith only [hlog,mul_le_mul_of_nonneg_left (kernel_bounds hn').2
              (log_natCast_nonneg n)]
          have hc : n.Coprime N := hp.coprime_iff_not_dvd.mpr fun hd =>
            hb (mem_union_left _ (mem_union_right _ (hp.mem_primeFactors hd hN.ne')))
          have h53 : 53 < n := by
            by_contra! hlt
            have hz' : (n:ℝ) ≤ z := le_trans (by exact_mod_cast hlt : (n:ℝ) ≤ 53) hz
            exact hb (mem_union_left _ (mem_union_left _ (mem_filter.mpr
              ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hp⟩)))
          have hrow : n ∈ rows .first N z := mem_rows.mpr
            ⟨hn',hp,hc,fun _ => h53,fun _ => by omega,hr.2⟩
          exact (star_le_von _ hn').trans ((show vonWeight N n = F n by
            unfold F
            rw [ite_eq_left hrow,von_prime hp]
            rfl).le.trans (le_add_of_nonneg_right (hg0 n)))
        · exact add_nonneg (hf0 _) (hg0 _)
      · rw [ite_eq_left hp]
        refine le_trans ?_ ((le_add_of_nonneg_left (hf0 n)).trans
          (le_add_of_nonneg_right (hg0 n)))
        split
        · exact star_le_von _ hn'
        · exact hne
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,hf,hg]
      have hv := omitted_powers hN
      push_cast at hv
      linarith only [hv]

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Prime.GlobalStarCosts -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open scoped Classical

variable {N d : ℕ} {z y : ℝ}

theorem progression_cap (N : ℕ) (z : ℝ) (hd : 0 < d) :
    S .first N z d ≤ ((N:ℝ)/d) * (log N/4) := by
  let s := (rows .first N z).filter (fun t => d ∣ N-t)
  have ht (t : ℕ) (h : t ∈ s) : t < N ∧ d ∣ N-t :=
    ⟨(mem_rows.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hc : s.card ≤ N / d := by
    have hi : s.card ≤ (Icc 1 (N/d)).card := by
      refine card_le_card_of_injOn (fun t => (N-t)/d) ?_ ?_
      · intro t h
        obtain ⟨hl,he⟩ := ht t h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-t) he),
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · intro t h u h' e
        obtain ⟨hl,he⟩ := ht t h
        obtain ⟨hl',he'⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ (N:ℝ)/d := (Nat.cast_le.mpr hc).trans (Nat.cast_div_le)
  unfold S
  rw [← sum_filter]
  calc
    _ ≤ ∑ _t ∈ s, log N/4 := sum_le_sum fun t h => weight_first_cap (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem square_piece {q : ℕ} (hp : q.Prime) :
    S .first N z (sq q) ≤
      (N:ℝ) * (log N/4) * (1/((q:ℝ)-1) - 1/(q:ℝ)) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq' : (0:ℝ) < q := by linarith
  have hq'' : 0 < (q:ℝ)-1 := by linarith
  have h : 1/(q:ℝ)^2 ≤ 1/((q:ℝ)-1)-1/(q:ℝ) := by
    field_simp
    linarith
  apply (progression_cap N z (pow_pos hp.pos 2)).trans
  rw [Nat.cast_pow, show (N:ℝ)/(q:ℝ)^2 * (log N/4) =
      (N:ℝ)*(log N/4)*(1/(q:ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity)
    (div_nonneg (log_natCast_nonneg _) (by norm_num)))

theorem S_nonneg (N : ℕ) (z : ℝ) (d : ℕ) : 0 ≤ S .first N z d :=
  sum_nonneg fun _ h => ite_nonneg (weight_nonneg h) le_rfl

theorem debit_sq_le (hy : z ≤ y) (N : ℕ) :
    debit .first N z y ≤ (∑ q ∈ band N z y, S .first N z q)/2 +
        (N:ℝ) * (log N/4) * ∑ q ∈ outer N z, (1/((q:ℝ)-1) - 1/(q:ℝ)) := by
  have he : (outer N z).filter (fun p : ℕ => ¬ (p:ℝ) ≤ y) = outer N y := by
    ext p
    simp only [outer,mem_filter,not_le]
    constructor
    · exact fun ⟨⟨hp,hq,_⟩,h⟩ => ⟨hp,hq,h⟩
    · exact fun ⟨hp,hq,h⟩ => ⟨⟨hp,hq,hy.trans_lt h⟩,h⟩
  have hsum : ∑ q ∈ band N z y, S .first N z (sq q) +
      ∑ q ∈ outer N y, S .first N z (sq q) = ∑ q ∈ outer N z, S .first N z (sq q) := by
    unfold band
    rw [← he]
    exact sum_filter_add_sum_filter_not _ _ _
  simp only [debit]
  apply add_le_add le_rfl
  refine le_trans (b := ∑ q ∈ outer N z, S .first N z (sq q)) ?_ ?_
  · have hne : 0 ≤ ∑ q ∈ band N z y, S .first N z (sq q) :=
      sum_nonneg fun _ _ => S_nonneg _ _ _
    linarith only [hne,hsum]
  rw [mul_sum]
  exact sum_le_sum fun _ h => square_piece (mem_filter.mp h).2.1

def activeBand (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (band N z y).filter fun p => ¬ p ∣ N

theorem active_sum (N : ℕ) (z y : ℝ) :
    ∑ q ∈ band N z y, S .first N z q = ∑ q ∈ activeBand N z y, S .first N z q := by
  unfold activeBand
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  split
  · rfl
  · exact band_zero hq (by tauto)

theorem bound_active_card (N : ℕ) (z : ℝ) (hy : 0 ≤ y) :
    ((activeBand N z y).card:ℝ) ≤ y+1 := by
  have hs : activeBand N z y ⊆ range (⌊y⌋₊+1) := by
    intro q hq
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
      (mem_filter.mp (mem_filter.mp hq).1).2))
  have hc := card_le_card hs
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  exact add_le_add (Nat.floor_le hy) le_rfl

theorem marked_total (N : ℕ) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    ∑ q ∈ band N z y, S .first N z q ≤
      (∑ q ∈ activeBand N z y, starred N z q) + (y+1)*((z+1)*(log N/4)) := by
  rw [active_sum]
  apply (sum_le_sum (s:=activeBand N z y) (fun q _ => marked_le_star N q z)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast
  have h := log_natCast_nonneg N
  exact add_le_add le_rfl (mul_le_mul (bound_active_card N z hy)
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le hz) le_rfl)
      (by positivity)) (by positivity) (by positivity))

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Prime.GlobalPrimeHits -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Quadratic
open Finset Real
open scoped Classical

variable {N q d : ℕ} {z : ℝ} {J : List ℕ}

theorem list_primes_pos (hp : ∀ p ∈ J, Nat.Prime p) : 0 < J.prod := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hp p List.mem_cons_self).pos (ih fun r h => hp r (List.mem_cons_of_mem p h))

theorem list_coprime (h : ∀ p ∈ J, Nat.Coprime q p) : Nat.Coprime q J.prod := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_right]
    exact ⟨h p List.mem_cons_self,ih fun r hr => h r (List.mem_cons_of_mem p hr)⟩

theorem head_coprime (hp : Nat.Prime q) (hd : q ∉ J)
    (hj : ∀ p ∈ J, Nat.Prime p) : q.Coprime J.prod :=
  list_coprime fun p h =>
    (Nat.coprime_primes hp (hj p h)).mpr (fun he => hd (he.symm ▸ h))

theorem hit_prod {n : ℕ} (hn : n < N) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬ p ∣ N) :
    (J.map (fun p => hit N p (residue N n))).prod = if J.prod ∣ N-n then 1 else 0 := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hd,hJ⟩ := List.nodup_cons.mp hJ
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    have ha' : ∀ r ∈ J, ¬ r ∣ N := fun r h => ha r (List.mem_cons_of_mem p h)
    have hc := head_coprime (hp p List.mem_cons_self) hd hp'
    have he : n  %  p = N  %  p ↔ p ∣ N-n := Nat.modEq_iff_dvd' hn.le
    have he' : p * J.prod ∣ N-n ↔ p ∣ N-n ∧ J.prod ∣ N-n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih hJ hp' ha']
    by_cases h : p ∣ N-n <;>
      simp [hit,residue,ha p List.mem_cons_self,he,he',h]

theorem primeRows_hits (hc : q.Coprime J.prod) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬ p ∣ N) :
    primeRows N z q (fun ω => (J.map (fun p => hit N p ω)).prod) =
      ap N (q*J.prod) (starWeight N (starPrimes N z q)) / ((N:ℝ)/6) := by
  unfold primeRows ap
  rw [sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then starWeight N (starPrimes N z q) n /
    ((N:ℝ)/6) else 0) * (J.map (fun p => hit N p (residue N n))).prod) = _
  refine sum_congr rfl fun n hn => ?_
  rw [hit_prod (mem_range.mp hn) hJ hp ha]
  have he' : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hq : q ∣ N-n <;> by_cases hj : J.prod ∣ N-n <;> simp [hq,hj,he']

theorem integer_ap_cap (hd : 0 < d) (N : ℕ) (E : Finset ℕ) :
    ap N d (starWeight N E) ≤ ((N:ℝ)/d) * (log N/4) := by
  let s := (range N).filter fun n => d ∣ N-n
  have ht (n : ℕ) (hn : n ∈ s) : n < N ∧ d ∣ N-n :=
    ⟨mem_range.mp (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hc : s.card ≤ N / d := by
    have hi : s.card ≤ (Icc 1 (N/d)).card := by
      refine card_le_card_of_injOn (fun n => (N-n)/d) ?_ ?_
      · intro n h
        obtain ⟨hl,he⟩ := ht n h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-n) he),
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · intro t h u h' e
        obtain ⟨hl,he⟩ := ht t h
        obtain ⟨hl',he'⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ (N:ℝ)/d := (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  unfold ap
  rw [← sum_filter]
  calc
    _ ≤ ∑ _t ∈ s, log N/4 := by
      apply sum_le_sum
      intro t ht'
      have hn := (ht t ht').1
      apply (star_le_von _ hn).trans
      have hlog : log t ≤ log N := by
        by_cases h : t = 0
        · simp only [h,Nat.cast_zero,log_zero]
          exact log_natCast_nonneg N
        exact log_le_log (by positivity) (by exact_mod_cast hn.le)
      unfold vonWeight
      linarith only [ArithmeticFunction.vonMangoldt_le_log (n:=t),hlog,
        mul_le_mul_of_nonneg_left (kernel_bounds hn).2 (ArithmeticFunction.vonMangoldt_nonneg (n:=t))]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem primeRows_hits_cap (hN : 0 < N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬ p ∣ N) :
    primeRows N z q (fun ω => (J.map (fun p => hit N p ω)).prod) ≤
      (3/2:ℝ)*log N / ((q:ℝ)*(J.prod:ℝ)) := by
  rw [primeRows_hits hc hJ hp ha]
  have hj := list_primes_pos hp
  apply (div_le_div_of_nonneg_right (integer_ap_cap (Nat.mul_pos hq hj) _ _)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans
  rw [Nat.cast_mul]
  field_simp
  linarith

end SpectralChen.Resolvent
end
end
