import Mathlib
namespace ACorr
open Finset
noncomputable section
def c (N t : ℕ) := ∑ j ∈ (t.gcd N).divisors, (j:ℝ) * (ArithmeticFunction.moebius (t/j) : ℝ)
def r (t : ℕ) := (ArithmeticFunction.moebius t : ℝ) / (t.totient:ℝ)
open ArithmeticFunction in
def divFun (N : ℕ) : ArithmeticFunction ℝ := ⟨fun j => if j ∣ N then (j:ℝ) else 0,by simp⟩

open ArithmeticFunction in
lemma cconv (N t : ℕ) : c N t = (divFun N * (moebius : ArithmeticFunction ℝ)) t := by
  by_cases h : t = 0
  · subst t
    simp [c]
  have e : (t.gcd N).divisors = t.divisors.filter fun j => j ∣ N := by
    ext j
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,h,(Nat.gcd_pos_of_pos_left N (Nat.pos_of_ne_zero h)).ne']
  unfold c
  rw [e,sum_filter,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun j k => divFun N j * (moebius : ArithmeticFunction ℝ) k)]
  refine sum_congr rfl fun j _ => ?_
  rw [intCoe_apply]
  change (if j ∣ N then _ else _) = (if j ∣ N then (j:ℝ) else 0) * _
  split <;> simp

open ArithmeticFunction in
theorem cmul (N m n : ℕ) (h : m.Coprime n) : c N (m*n) = c N m * c N n := by
  have hi : (divFun N).IsMultiplicative := by
    refine ⟨by change (if 1 ∣ N then (1:ℝ) else 0) = 1; simp,?_⟩
    intro i j ij
    change (if i*j ∣ N then ((i*j:ℕ):ℝ) else 0) =
      (if i ∣ N then (i:ℝ) else 0) * (if j ∣ N then (j:ℝ) else 0)
    have e : i*j ∣ N ↔ i ∣ N ∧ j ∣ N := ⟨fun p => ⟨(dvd_mul_right i j).trans p,(dvd_mul_left j i).trans p⟩,
      fun p => ij.mul_dvd_of_dvd_of_dvd p.1 p.2⟩
    by_cases a : i ∣ N <;> by_cases b : j ∣ N <;> simp [e,a,b]
  rw [cconv,cconv,cconv]
  exact (hi.mul isMultiplicative_moebius.intCast).2 h

open ArithmeticFunction in
theorem csum (N t : ℕ) : ∑ j ∈ t.divisors, c N j = if t ∣ N then (t:ℝ) else 0 := by
  simp_rw [cconv]
  rw [← coe_mul_zeta_apply,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]
  rfl
open ArithmeticFunction
private def phF (N d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun t => if t.Coprime d then c N t * r t else 0, by simp [r]⟩
private lemma ph1 (N : ℕ) : c N 1 = 1 := by simp [c]
private lemma phM (N d : ℕ) : (phF N d).IsMultiplicative := by
  constructor
  · change (if Nat.Coprime 1 d then c N 1 * r 1 else 0) = 1
    simp [ph1,r]
  intro x y h
  change (if (x*y).Coprime d then c N (x*y) * r (x*y) else 0) =
    (if x.Coprime d then c N x * r x else 0) * (if y.Coprime d then c N y * r y else 0)
  simp only [Nat.coprime_mul_iff_left,cmul _ _ _ h]
  have e : r (x*y) = r x * r y := by
    unfold r
    rw [isMultiplicative_moebius.2 h,Nat.totient_mul h,Int.cast_mul,Nat.cast_mul,mul_div_mul_comm]
  rw [e]
  split_ifs <;> first | ring1 | grind
private def phS (N d m : ℕ) := ∑ t ∈ m.divisors, phF N d t
private lemma phPow (N d p k : ℕ) (hp : p.Prime) :
    phS N d (p^(k+1)) = 1 + (if p.Coprime d then c N p * r p else 0) := by
  unfold phS
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ',sum_range_succ']
  have z (i : ℕ) : phF N d (p^(i+1+1)) = 0 := by
    change (if _ then c N _ * r _ else (0:ℝ)) = 0
    simp [r,moebius_apply_prime_pow hp]
  simp only [z,sum_const_zero,pow_zero,pow_one,(phM N d).1,zero_add]
  rw [add_comm]
  rfl

set_option maxHeartbeats 1500000 in
theorem phiCore (N d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hdn : d.Coprime N) :
    (∑ t ∈ m.divisors.filter (fun t => t.Coprime d), c N t * r t) =
    if m.Coprime N then (m:ℝ)*d.totient / (d*m).totient else 0 := by
  rw [sum_filter]
  change phS N d m = _
  induction m using Nat.recOnPrimeCoprime generalizing d with
  | zero => omega
  | prime_pow p k hp =>
    have dp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have p1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    cases k with
    | zero => simp [phS,(phM N d).1,dp.ne']
    | succ k =>
      simp only [phPow N d p k hp,Nat.coprime_pow_left_iff (Nat.succ_pos k)]
      have ep := csum N p
      rw [hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,ph1] at ep
      have er : r p = -1 / ((p:ℝ)-1) := by
        simp [r,moebius_apply_prime hp,Nat.totient_prime hp,Nat.cast_sub hp.pos]
      have nz : (p:ℝ) - 1 ≠ 0 := by linarith
      by_cases pn : p.Coprime N
      · rw [if_pos pn]
        rw [if_neg (hp.coprime_iff_not_dvd.mp pn)] at ep
        by_cases pd : p.Coprime d
        · rw [if_pos pd,Nat.totient_mul (pd.symm.pow_right _),Nat.totient_prime_pow_succ hp,er]
          have ce : c N p = -1 := by linarith
          rw [ce,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,Nat.cast_pow,Nat.cast_pow]
          field_simp
          <;> ring
        · rw [if_neg pd]
          have dv : p ∣ d := not_not.mp (mt hp.coprime_iff_not_dvd.mpr pd)
          have mul (l : ℕ) : (d*p^l).totient = p^l * d.totient := by
            induction l with
            | zero => simp
            | succ l ih =>
              rw [pow_succ',← mul_assoc,mul_comm d p,mul_assoc,Nat.totient_mul_of_dvd
                (dvd_mul_of_dvd_left dv _),ih,mul_assoc]
          rw [mul,Nat.cast_mul]
          field_simp
          <;> ring
      · have dn : p ∣ N := not_not.mp (mt hp.coprime_iff_not_dvd.mpr pn)
        have pd : p.Coprime d := Nat.Coprime.of_dvd_left dn hdn.symm
        rw [if_pos dn] at ep
        have ce : c N p = p-1 := by linarith
        rw [if_neg pn,if_pos pd,ce,er]
        field_simp
        <;> ring
  | coprime a b ha hb ab ia ib =>
    have mul : phS N d (a*b) = phS N d a * phS N d b := by
      have h := (isMultiplicative_zeta.natCast.mul (phM N d)).2 ab
      simpa only [coe_zeta_mul_apply,phS] using h
    simp only [mul,ia d hd (by omega) hdn,Nat.coprime_mul_iff_left]
    by_cases an : a.Coprime N
    · have e : phS N d b = phS N (d*a) b := by
        apply sum_congr rfl
        intro t ht
        have cop : t.Coprime a := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp ht).1 ab.symm
        change (if t.Coprime d then c N t * r t else 0) =
          (if t.Coprime (d*a) then c N t * r t else 0)
        by_cases h : t.Coprime d
        · rw [if_pos h, if_pos (Nat.coprime_mul_iff_right.mpr ⟨h,cop⟩)]
        · rw [if_neg h, if_neg (fun g => h (Nat.coprime_mul_iff_right.mp g).1)]
      have da := Nat.mul_pos hd (show 0 < a by omega)
      rw [e,ib (d*a) da (by omega) (Nat.coprime_mul_iff_left.mpr ⟨hdn,an⟩)]
      simp only [an,true_and,if_true,mul_assoc,Nat.cast_mul]
      by_cases bn : b.Coprime N <;> simp only [if_pos an,an,bn,true_and,if_true,if_false] <;> split_ifs <;> try contradiction
      · have pos : 0 < ((d*a).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr da
        field_simp
        <;> ring
      all_goals simp_all
    · simp [an]
lemma flipS (T U : Finset ℕ) (p : ℕ → ℕ → Prop) [∀ i j, Decidable (p i j)] (f g : ℕ → ℝ) :
    (∑ i ∈ T, f i * ∑ j ∈ U.filter (p i), g j) =
    ∑ j ∈ U, (∑ i ∈ T.filter (fun i => p i j), f i) * g j := by
  simp only [sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [sum_comm]

lemma divFilt (m H d : ℕ) (hm : m ∈ Icc 1 H) :
    ((Icc 1 H).filter (fun t => t.Coprime d)).filter (fun t => t ∣ m) =
    m.divisors.filter (fun t => t.Coprime d) := by
  obtain ⟨mp,mH⟩ := mem_Icc.mp hm
  ext t
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_,a⟩,b⟩;exact ⟨⟨b,by omega⟩,a⟩
  · rintro ⟨⟨a,_⟩,b⟩
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos a mp,(Nat.le_of_dvd mp a).trans mH⟩,b⟩,a⟩

theorem dense (N d H : ℕ) (a b : ℕ → ℝ) (hd : 1 ≤ d) (hdn : d.Coprime N) :
    let I := Icc 1 H
    let D := I.filter (fun t => t.Coprime d)
    let V := fun t : ℕ => ∑ m ∈ I.filter (fun m => t ∣ m), a m / (m:ℝ)
    let W := fun t : ℕ => ∑ h ∈ I.filter (fun h => t ∣ h ∧ h.Coprime d), b h / (h:ℝ)
    (∑ m ∈ I.filter (fun m => m.Coprime N), a m / ((d*m).totient:ℝ)) =
      (∑ t ∈ D, c N t * r t * V t) / (d.totient:ℝ) ∧
    (∑ h ∈ I.filter (fun h => h.Coprime (d*N)), b h / (h.totient:ℝ)) =
      (∑ t ∈ D, c N t * r t * W t) := by
  intro I D V W
  have dp : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  constructor
  · unfold V
    rw [flipS D I (fun t m => t ∣ m) (fun t => c N t * r t) (fun m => a m / m),div_eq_mul_inv,sum_mul,sum_filter]
    refine sum_congr rfl fun m hm => ?_
    have mp := (mem_Icc.mp hm).1
    have mz : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [divFilt m H d hm,phiCore N d m hd mp hdn]
    split
    · field_simp
    · simp
  · unfold W
    rw [flipS D I (fun t h => t ∣ h ∧ h.Coprime d) (fun t => c N t * r t) (fun h => b h / h),sum_filter]
    refine sum_congr rfl fun m hm => ?_
    have mp := (mem_Icc.mp hm).1
    have mz : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    by_cases e : m.Coprime d
    · have u : D.filter (fun t => t ∣ m ∧ m.Coprime d) = m.divisors.filter (fun t => t.Coprime d) := by
        rw [← divFilt m H d hm]
        exact filter_congr fun t _ => ⟨fun p => p.1,fun p => ⟨p,e⟩⟩
      rw [u,phiCore N d m hd mp hdn,Nat.totient_mul e.symm,Nat.cast_mul]
      by_cases mn : m.Coprime N
      · rw [ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨e,mn⟩),ite_eq_left mn]
        have tp : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr mp).ne'
        field_simp
      · rw [ite_eq_right (fun h => mn (Nat.coprime_mul_iff_right.mp h).2),ite_eq_right mn,zero_mul]
    · simp [Nat.coprime_mul_iff_right,e]

lemma box (T I : Finset ℕ) (p q : ℕ → ℕ → Prop) [∀ i j, Decidable (p i j)] [∀ i j, Decidable (q i j)]
    (f a b : ℕ → ℝ) :
    (∑ i ∈ T, f i * (∑ m ∈ I.filter (p i), a m) * ∑ h ∈ I.filter (q i), b h) =
    ∑ m ∈ I, ∑ h ∈ I, (∑ i ∈ T.filter (fun i => p i m ∧ q i h), f i) * a m * b h := by
  rw [flipS T I q (fun i => f i * ∑ m ∈ I.filter (p i), a m) b]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [flipS _ I p f a,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [filter_filter]
  simp only [and_comm]

lemma sumC (N d H m h : ℕ) (hm : m ∈ Icc 1 H) :
    (∑ t ∈ ((Icc 1 H).filter fun t => t.Coprime d).filter
      (fun t => t ∣ m ∧ t ∣ h ∧ h.Coprime d), c N t) =
    if h.Coprime d ∧ m.gcd h ∣ N then (m.gcd h:ℝ) else 0 := by
  by_cases e : h.Coprime d
  · have gp := Nat.gcd_pos_of_pos_left h (mem_Icc.mp hm).1
    have eq : ((Icc 1 H).filter fun t => t.Coprime d).filter
        (fun t => t ∣ m ∧ t ∣ h ∧ h.Coprime d) = (m.gcd h).divisors := by
      ext t
      simp only [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
      constructor
      · exact fun p => ⟨⟨p.2.1,p.2.2.1⟩,gp.ne'⟩
      · rintro ⟨⟨a,b⟩,_⟩
        have mp := (mem_Icc.mp hm).1
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos a mp,(Nat.le_of_dvd mp a).trans (mem_Icc.mp hm).2⟩,
          Nat.Coprime.of_dvd_left b e⟩,a,b,e⟩
    rw [eq,csum]
    split_ifs <;> grind
  · simp [e]
private lemma countResidue (x L r : ℕ) (hl : 0 < L) :
    |(((Finset.Icc 1 x).filter fun q => q ≡ r [MOD L]).card:ℝ) - (x:ℝ)/L| ≤ 1 := by
  obtain ⟨k,hk,he⟩ : ∃ k < L, L ∣ r+k := by
    by_cases h : r % L = 0
    · exact ⟨0, hl, Nat.dvd_of_mod_eq_zero h⟩
    refine ⟨L - r % L, by omega, ?_⟩
    refine ⟨r / L + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div r L
    have := Nat.mod_lt r hl
    omega
  have eq (q : ℕ) : q ≡ r [MOD L] ↔ L ∣ q+k := by
    rw [← Nat.modEq_zero_iff_dvd]
    have e := Nat.modEq_zero_iff_dvd.mpr he
    exact ⟨fun h => (h.add_right k).trans e, fun h => Nat.ModEq.add_right_cancel' k (h.trans e.symm)⟩
  have e : ((Finset.Icc 1 x).filter fun q => q ≡ r [MOD L]).card = (x+k)/L := by
    rw [← Nat.card_multiples']
    apply Finset.card_bij (fun q _ => q+k)
    · intro q h
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, eq] at *
      exact ⟨by omega, by omega, h.2⟩
    · intro a ha b hb e
      omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb.2.1) hb.2.2
      refine ⟨b-k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, eq, Nat.sub_add_cancel (show k ≤ b by omega)]
      exact ⟨⟨by omega, by omega⟩, hb.2.2⟩
  rw [e, abs_le]
  have a : (L:ℝ) * ↑((x+k)/L) ≤ ↑x + (k:ℝ) := by exact_mod_cast Nat.mul_div_le (x+k) L
  have b : (↑x:ℝ) + k < (L:ℝ) * ↑((x+k)/L) + L := by
    exact_mod_cast (show x+k < L * ((x+k)/L) + L by
      have := Nat.mod_lt (x+k) hl
      have := Nat.mod_add_div (x+k) L
      omega)
  have c : (k:ℝ) < L := by exact_mod_cast hk
  have l : (0:ℝ) < L := by exact_mod_cast hl
  constructor <;> field_simp <;> linarith

theorem ctCore (N d m h x : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hh : 1 ≤ h) (hx : 1 ≤ x) (hn : d*x < N) (hdn : d.Coprime N) :
    |(((Finset.Icc 1 x).filter fun q => m ∣ q ∧ h ∣ N-d*q).card:ℝ) -
      (if h.Coprime d ∧ m.gcd h ∣ N then (x:ℝ)*(m.gcd h)/(m*h:ℝ) else 0)| ≤ 1 := by
  split_ifs with ok
  · obtain ⟨hc,hg⟩ := ok
    obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hc.symm 0 N
    obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
    have gu : m.gcd h ∣ u := by
      apply (hc.of_dvd_left (Nat.gcd_dvd_right m h)).dvd_of_dvd_mul_left
      exact Nat.modEq_zero_iff_dvd.mp ((hz'.of_dvd (Nat.gcd_dvd_right m h)).trans
        (Nat.modEq_zero_iff_dvd.mpr hg))
    obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr gu).symm
    have e : ((Finset.Icc 1 x).filter fun q => m ∣ q ∧ h ∣ N-d*q) =
        ((Finset.Icc 1 x).filter fun q => q ≡ r [MOD m.lcm h]) := by
      apply Finset.filter_congr
      intro q hq
      rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left d (Finset.mem_Icc.mp hq).2).trans hn.le)]
      exact ⟨fun ⟨a,b⟩ => Nat.mod_lcm (a.trans hr.symm)
        ((Nat.ModEq.cancel_left_of_coprime hc (b.trans hz'.symm)).trans hr'.symm),
        fun a => ⟨(a.of_dvd (Nat.dvd_lcm_left m h)).trans hr,
          (((a.of_dvd (Nat.dvd_lcm_right m h)).trans hr').mul_left d).trans hz'⟩⟩
    have hl := Nat.lcm_pos hm hh
    have hg' := Nat.gcd_pos_of_pos_left h hm
    have el : (m:ℝ)*h = (m.gcd h:ℝ)*(m.lcm h:ℝ) := by exact_mod_cast (Nat.gcd_mul_lcm m h).symm
    rw [e,el,show (x:ℝ)*(m.gcd h)/((m.gcd h:ℝ)*(m.lcm h:ℝ)) = x/(m.lcm h:ℝ) by field_simp]
    exact countResidue x _ r hl
  · have e : ((Finset.Icc 1 x).filter fun q => m ∣ q ∧ h ∣ N-d*q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq,a,b⟩ := Finset.mem_filter.mp hq
      have p := (Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left d (Finset.mem_Icc.mp hq).2).trans hn.le)).mpr b
      have aux (k : ℕ) (kh : k ∣ h) (km : k ∣ d*q) : k ∣ N :=
        Nat.modEq_zero_iff_dvd.mp ((p.symm.of_dvd kh).trans (Nat.modEq_zero_iff_dvd.mpr km))
      apply ok
      constructor
      · have t := aux _ (Nat.gcd_dvd_left h d) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right h d) q)
        exact Nat.eq_one_of_dvd_one (hdn.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_right h d) t)
      · exact aux _ (Nat.gcd_dvd_right m h) (dvd_mul_of_dvd_right ((Nat.gcd_dvd_left m h).trans a) d)
    simp [e]
end
end ACorr

theorem Conjectures.Goldbach.RoughAlignedDensitiesForTwoDivisorWeights : (by
  classical
  exact
    ∀ (N d H x : ℕ) (a b : ℕ → ℝ),
    1 ≤ d → 1 ≤ H → 1 ≤ x → d*x < N → d.Coprime N →
    let I := Finset.Icc 1 H
    let D := I.filter (fun t => t.Coprime d)
    let A := fun (v : ℕ → ℝ) (n : ℕ) => ∑ m ∈ I.filter (fun m => m ∣ n), v m
    let V := fun t : ℕ => ∑ m ∈ I.filter (fun m => t ∣ m), a m / (m:ℝ)
    let W := fun t : ℕ => ∑ h ∈ I.filter (fun h => t ∣ h ∧ h.Coprime d), b h / (h:ℝ)
    let c := fun t : ℕ => ∑ j ∈ (t.gcd N).divisors,
      (j:ℝ) * (ArithmeticFunction.moebius (t/j) : ℝ)
    let r := fun t : ℕ => (ArithmeticFunction.moebius t : ℝ) / (t.totient:ℝ)
    (∑ m ∈ I.filter (fun m => m.Coprime N), a m / ((d*m).totient:ℝ)) =
      (∑ t ∈ D, c t * r t * V t) / (d.totient:ℝ) ∧
    (∑ h ∈ I.filter (fun h => h.Coprime (d*N)), b h / (h.totient:ℝ)) =
      (∑ t ∈ D, c t * r t * W t) ∧
    |(∑ q ∈ Finset.Icc 1 x, A a q * A b (N-d*q)) -
      (x:ℝ) * (∑ t ∈ D, c t * V t * W t)| ≤
      (∑ m ∈ I, |a m|) * (∑ h ∈ I, |b h|)) := by
  intro N d H x a b hd hH hx hn hdn I D A V W cf rf
  obtain ⟨ea,eb⟩ := ACorr.dense N d H a b hd hdn
  refine ⟨ea,eb,?_⟩
  let J := Finset.Icc 1 x
  let num := fun m h : ℕ => ((J.filter fun q => m ∣ q ∧ h ∣ N-d*q).card : ℝ)
  let cost := fun m h : ℕ => if h.Coprime d ∧ m.gcd h ∣ N then (x:ℝ)*(m.gcd h)/(m*h:ℝ) else 0
  have left : (∑ q ∈ Finset.Icc 1 x, A a q * A b (N-d*q)) =
      ∑ m ∈ I, ∑ h ∈ I, num m h * a m * b h := by
    simpa only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,A,num,J] using
      ACorr.box J I (fun q m => m ∣ q) (fun q h => h ∣ N-d*q) (fun _ => 1) a b
  have right : (x:ℝ) * (∑ t ∈ D, cf t * V t * W t) =
      ∑ m ∈ I, ∑ h ∈ I, cost m h * a m * b h := by
    unfold V W
    rw [ACorr.box D I (fun t m => t ∣ m) (fun t h => t ∣ h ∧ h.Coprime d)
      cf (fun m => a m / m) (fun h => b h / h),Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    change (x:ℝ) * ((∑ t ∈ D.filter (fun t => t ∣ m ∧ t ∣ h ∧ h.Coprime d), ACorr.c N t) * _ * _) = _
    rw [ACorr.sumC N d H m h hm]
    unfold cost
    split <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  rw [left,right,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro m hm
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro h hh
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul]
  have z : |num m h - cost m h| ≤ 1 :=
    ACorr.ctCore N d m h x hd (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hh).1 hx hn hdn
  exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right z (abs_nonneg (a m))) (abs_nonneg _)
