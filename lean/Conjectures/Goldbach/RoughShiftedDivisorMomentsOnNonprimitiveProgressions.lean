import Mathlib
/- The harmonic estimate below was motivated by the community theorem
Conjectures.Goldbach.PortHarmonicDivisorMoment. Here we prove it directly
by disjoint product fibres, with the sharper rational harmonic base. -/
open Finset
namespace ShiftLocal
noncomputable def tau (n : ℕ) : ℝ := n.divisors.card
lemma tau_nonneg (n) : 0 ≤ tau n := Nat.cast_nonneg _
lemma tau_mul_le (m n) : tau (m*n) ≤ tau m*tau n := by
  simp only [tau,Nat.divisors_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr card_mul_le

lemma harm (r N : ℕ) :
    (∑ n ∈ Icc 1 N, tau n^r/n) ≤ (harmonic N : ℝ)^(2^r : ℕ) := by
  induction r with
  | zero =>
    simp [harmonic_eq_sum_Icc,one_div]
  | succ r ih =>
    let a (n) := tau n ^ r / n
    let Q := Icc 1 N
    let f (z : ℕ × ℕ) := a z.1 * a z.2
    have pos (n) : 0 ≤ a n := div_nonneg (pow_nonneg (tau_nonneg n) _) (Nat.cast_nonneg _)
    have sub : Q.biUnion Nat.divisorsAntidiagonal ⊆ Q ×ˢ Q := by
      intro z hz
      obtain ⟨n,hn,zn⟩ := mem_biUnion.mp hz
      obtain ⟨e,h0⟩ := Nat.mem_divisorsAntidiagonal.mp zn
      obtain ⟨p,b⟩ := mem_Icc.mp hn
      have t : 0 < z.1 * z.2 := e.symm ▸ p
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right t,
          (Nat.le_of_dvd p (e ▸ dvd_mul_right z.1 z.2)).trans b⟩,
        mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left t,
          (Nat.le_of_dvd p (e ▸ dvd_mul_left z.2 z.1)).trans b⟩⟩
    have dis : (Q : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro z x y
      exact ne ((Nat.mem_divisorsAntidiagonal.mp x).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp y).1)
    calc
      _ ≤ ∑ z ∈ Q.biUnion Nat.divisorsAntidiagonal, f z := by
        rw [sum_biUnion dis]
        refine sum_le_sum fun n hn => ?_
        unfold f
        rw [Nat.sum_divisorsAntidiagonal (fun i j => a i * a j)]
        have e : tau n^(r+1)/n = ∑ _i ∈ n.divisors, tau n^r/n := by
          rw [sum_const,nsmul_eq_mul,pow_succ]
          unfold tau
          ring
        rw [e]
        refine sum_le_sum fun i hi => ?_
        have b := Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1
        have t : tau n ≤ tau i * tau (n/i) := by
          simpa only [b] using tau_mul_le i (n/i)
        unfold a
        rw [div_mul_div_comm,← mul_pow,← Nat.cast_mul,b]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg n) t _) (by positivity)
      _ ≤ ∑ z ∈ Q ×ˢ Q, f z := sum_le_sum_of_subset_of_nonneg sub
        (fun z _ _ => mul_nonneg (pos _) (pos _))
      _ = (∑ i ∈ Q, a i)^2 := by
        rw [sum_product,sq,sum_mul]; simp only [f,mul_sum]
      _ ≤ _ := by
        rw [pow_succ (2:ℕ) r,pow_mul]
        exact pow_le_pow_left₀ (sum_nonneg (fun i _ => pos i)) ih _

lemma sum_tau_pow_div_le (r N : ℕ) :
    (∑ n ∈ Icc 1 N, tau n^r/n) ≤ (1+Real.log (max 1 (N:ℝ)))^(2^r:ℕ) := by
  rcases N with _|N
  · simp
  apply (harm r _).trans
  rw [max_eq_right (by norm_cast;omega)]
  exact pow_le_pow_left₀ (by rw [harmonic_eq_sum_Icc];positivity) (harmonic_le_one_add_log _) _
end ShiftLocal

open Finset ShiftLocal
namespace ShiftMean

lemma tmono {a b : ℕ} (h : a ∣ b) (p : 0 < b) : tau a ≤ tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd p.ne' h))

lemma short {n H k : ℕ} (hn : 0 < n) (hH : 0 < H) (b : n ≤ H^k) :
    ∃ d ∈ Icc 1 H, d ∣ n ∧ tau n ≤ (2 * tau d)^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at b
    have : n = 1 := by omega
    exact ⟨1,mem_Icc.mpr ⟨le_rfl,hH⟩,one_dvd _,by simp [this,tau]⟩
  | succ k ih =>
    let S := (Icc 1 H).filter fun d => d ∣ n
    obtain ⟨d,hd,m⟩ := S.exists_max_image id
      ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hH⟩,one_dvd _⟩⟩
    obtain ⟨p,t⟩ := mem_filter.mp hd
    obtain ⟨c,rfl⟩ := t
    have pc : 0 < c := Nat.pos_of_mul_pos_left hn
    
    by_cases eq : c = 1
    · refine ⟨d,p,dvd_mul_right _ _,?_⟩
      subst c
      rw [mul_one]
      have q : 1 ≤ tau d := by simpa [tau] using tmono (one_dvd d) (mem_Icc.mp p).1
      exact le_trans (by linarith : tau d ≤ 2*tau d)
        (le_self_pow₀ (by linarith) (by omega))
    let v := c.minFac
    have pr : Nat.Prime v := Nat.minFac_prime eq
    have vd : v ∣ c := Nat.minFac_dvd c
    obtain ⟨a,ea⟩ := Nat.minFac_dvd c
    change c = v*a at ea
    have pa : 0 < a := Nat.pos_of_mul_pos_left (show 0 < v*a from ea ▸ pc)
    have high : H < d*v := by
      by_contra! low
      have dp := (mem_Icc.mp p).1
      have r : d*v ≤ d := m _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.mul_pos dp pr.pos,low⟩,Nat.mul_dvd_mul_left d vd⟩)
      nlinarith [pr.one_lt]
    have rest : a ≤ H^k := by
      rw [ea,← mul_assoc,pow_succ'] at b
      nlinarith
    obtain ⟨e,u,r,t⟩ := ih pa rest
    have sub : e ∣ d*c := dvd_mul_of_dvd_right (ea.symm ▸ dvd_mul_of_dvd_right r v : e ∣ c) d
    obtain ⟨j,hj,mx⟩ := S.exists_max_image tau ⟨d,hd⟩
    refine ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,?_⟩
    have t2 : tau v = 2 := by
      simp [tau,pr.divisors,card_insert_of_notMem,Ne.symm pr.ne_one]
    calc
      tau (d*c) ≤ tau d * tau c := tau_mul_le _ _
      _ ≤ tau j * (2 * (2*tau j)^k) := by
        apply mul_le_mul (mx d hd) _ (tau_nonneg _) (tau_nonneg _)
        rw [ea]
        apply (tau_mul_le _ _).trans
        rw [t2]
        exact mul_le_mul_of_nonneg_left (t.trans (pow_le_pow_left₀
          (by linarith [tau_nonneg e]) (by linarith [mx e (mem_filter.mpr ⟨u,sub⟩)]) _))
          (by norm_num)
      _ = _ := by rw [pow_succ];ring
end ShiftMean

open Finset ShiftLocal
namespace ShiftMean

def rem (D n : ℕ) := n / D.gcd n
def distN (N u v : ℕ) := ((N:ℤ) - (u:ℤ)*v).natAbs

lemma divides {u v N b : ℕ} : b ∣ distN N u v ↔ u*v ≡ N [MOD b] := by
  rw [Nat.modEq_iff_dvd,Nat.cast_mul,Int.natCast_dvd]
  rfl

lemma distPos {u v N : ℕ} (ne : u*v ≠ N) : 0 < distN N u v := by
  rw [distN,Int.natAbs_pos,sub_ne_zero]
  exact_mod_cast ne.symm

lemma shiftDiv {u v w N D c : ℕ} (h : v ≡ w [MOD D])
    (a : c ∣ D) (b : c ∣ distN N u v) : c ∣ distN N u w :=
  divides.mpr (((h.of_dvd a).symm.mul_left u).trans (divides.mp b))

lemma spacing {u v w N D d : ℕ} (hd : 0 < D)
    (cop : u.Coprime N) (vw : v ≤ w) (h : v ≡ w [MOD D])
    (a : d ∣ rem D (distN N u v)) (b : d ∣ rem D (distN N u w)) :
    D*d ∣ w-v := by
  let g := D.gcd (distN N u v)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have eq : g = D.gcd (distN N u w) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (shiftDiv h (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (shiftDiv h.symm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have dv : g*d ∣ distN N u v :=
    (Nat.mul_dvd_mul_left g a).trans (dvd_of_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_right D _)))
  have dw : g*d ∣ distN N u w := by
    rw [eq]
    exact (Nat.mul_dvd_mul_left _ b).trans (dvd_of_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_right D _)))
  have uv := divides.mp dv
  have m : (g*d).Coprime u := by
    apply Nat.coprime_of_dvd
    intro k pk kd ku
    have kn := (uv.dvd_iff kd).mp (dvd_mul_of_dvd_left ku v)
    have t := Nat.dvd_gcd ku kn
    rw [cop.gcd_eq_one] at t
    exact pk.not_dvd_one t
  have vg := (Nat.modEq_iff_dvd' vw).mp (Nat.ModEq.cancel_left_of_coprime m.gcd_eq_one
      (uv.trans (divides.mp dw).symm))
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd' vw).mp h
  rw [hl] at vg ⊢
  apply Nat.mul_dvd_mul_left
  have dp : d.Coprime (D/g) := (Nat.coprime_div_gcd_div_gcd gp).symm.of_dvd_left a
  apply dp.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left D _)]
  exact vg

lemma apCount {S : Finset ℕ} {M X L : ℕ} (m : 0 < M) (mx : M ≤ X)
    (sub : S ⊆ Ico L (L+X)) (gap : ∀ v ∈ S, ∀ w ∈ S, v ≤ w → M ∣ w-v) :
    (S.card:ℝ) ≤ 2 * X / M := by
  let f (v : ℕ) := (v-L) / M
  have aa (v) (h : v ∈ S) : L+f v*M ≤ v ∧ v < L+(f v+1)*M ∧ f v*M < X := by
    obtain ⟨l,u⟩ := mem_Ico.mp (sub h)
    have t : f v*M ≤ v-L := Nat.div_mul_le_self _ _
    have b := (Nat.div_lt_iff_lt_mul m).mp (show (v-L)/M < f v+1 by unfold f;omega)
    omega
  have inj : Set.InjOn f (↑S) := by
    have p (v) (hv : v ∈ S) (w) (hw : w ∈ S) (vw : v ≤ w) (e : f v = f w) : v = w := by
      have a := aa v hv
      have b := aa w hw
      rw [e] at a
      rw [add_mul,one_mul] at b
      by_contra ne
      have := Nat.le_of_dvd (by omega : 0 < w-v) (gap v hv w hw vw)
      omega
    intro v hv w hw e
    rcases le_total v w with c|c
    · exact p v hv w hw c e
    · exact (p w hw v hv c e.symm).symm
  have sz : S.card ≤ X/M+1 := by
    rw [← card_image_of_injOn inj,← card_range (X/M+1)]
    apply card_le_card
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le m).mpr (aa v hv).2.2.le))
  apply (le_div_iff₀ (by positivity : (0:ℝ) < M)).mpr
  have h : S.card*M ≤ 2*X := calc
    _ ≤ (X/M+1)*M := Nat.mul_le_mul_right _ sz
    _ ≤ _ := by rw [add_mul,one_mul]; linarith [Nat.div_mul_le_self X M]
  exact_mod_cast h
end ShiftMean

open Finset ShiftLocal
namespace ShiftMean

lemma better {D L u N X H k a : ℕ} (hD : 0 < D) (hH : 0 < H) (cop : u.Coprime N)
    (b : D*H ≤ X) (S : Finset ℕ)
    (ss : ∀ v ∈ S, v ∈ Ico L (L+X) ∧ v ≡ a [MOD D] ∧ u*v ≠ N)
    (ub : ∀ v ∈ S, distN N u v ≤ H^k) (r : ℕ) :
    (∑ v ∈ S, tau (distN N u v)^r) ≤
    (2:ℝ)^(k*r+1) * ((X:ℝ)/D) * tau D ^ r * (1 + Real.log H)^(2^(k*r) : ℕ) := by
  let J := Icc 1 H
  let n := distN N u
  let c := tau D ^ r * 2^(k*r)
  have tc : 0 ≤ c := mul_nonneg (pow_nonneg (tau_nonneg _) _) (by positivity)
  let R (v d : ℕ) := d ∣ rem D (n v)
  have pt (v) (hv : v ∈ S) : tau (n v)^r ≤
      ∑ d ∈ J, if R v d then c*tau d^(k*r) else 0 := by
    have pn : 0 < n v := distPos (ss v hv).2.2
    have gp := Nat.gcd_pos_of_pos_left (n v) hD
    have p : 0 < rem D (n v) :=
      Nat.div_pos (Nat.le_of_dvd pn (Nat.gcd_dvd_right _ _)) gp
    obtain ⟨d,t,e,g⟩ := short p hH ((Nat.div_le_self _ _).trans (ub v hv))
    refine le_trans ?_ (single_le_sum (f:= fun j => if R v j then c*tau j^(k*r) else 0)
      (fun j _ => by split; exact mul_nonneg tc (pow_nonneg (tau_nonneg _) _);exact le_rfl)
        (show d ∈ J from t))
    rw [if_pos (show R v d from e)]
    have hi : tau (n v) ≤ tau D * (2*tau d)^k := calc
      _ = tau (D.gcd (n v) * rem D (n v)) := by
        rw [rem,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ ≤ _ := (tau_mul_le _ _).trans
        (mul_le_mul (tmono (Nat.gcd_dvd_left _ _) hD) g (tau_nonneg _) (tau_nonneg _))
    apply (pow_le_pow_left₀ (tau_nonneg _) hi r).trans
    rw [mul_pow,← pow_mul,mul_pow]
    unfold c
    exact le_of_eq (by ring)
  have col (d) (hd : d ∈ J) : (∑ v ∈ S, if R v d then c*tau d^(k*r) else 0) ≤
      (c * (2 * X / D)) * (tau d^(k*r) / d) := by
    obtain ⟨pd,ld⟩ := mem_Icc.mp hd
    let Q := S.filter fun v => R v d
    have bd : (Q.card:ℝ) ≤ 2*X / ((D*d:ℕ):ℝ) := by
      refine apCount (L:=L) (Nat.mul_pos hD pd) ((Nat.mul_le_mul_left D ld).trans b) ?_ ?_
      · exact fun v hv => (ss _ (mem_filter.mp hv).1).1
      intro v hv w hw h
      obtain ⟨p,z⟩ := mem_filter.mp hv
      obtain ⟨q,t⟩ := mem_filter.mp hw
      exact spacing hD cop h ((ss _ p).2.1.trans (ss _ q).2.1.symm) z t
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right bd (mul_nonneg tc (pow_nonneg (tau_nonneg _) _))) ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv];ring)
  calc
    _ ≤ ∑ v ∈ S, ∑ d ∈ J, if R v d then c*tau d^(k*r) else 0 := sum_le_sum pt
    _ ≤ (c*(2*X/D)) * ∑ d ∈ J, tau d^(k*r)/d := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum col
    _ ≤ (c*(2*X/D)) * (1+Real.log H)^(2^(k*r):ℕ) := by
      have t := sum_tau_pow_div_le (k*r) H
      rw [max_eq_right (by exact_mod_cast hH : (1:ℝ) ≤ H)] at t
      exact mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by unfold c; rw [pow_succ (2:ℝ) (k*r)];ring
end ShiftMean

open Finset ShiftLocal ShiftMean in
theorem Conjectures.Goldbach.RoughShiftedDivisorMomentsOnNonprimitiveProgressions : (by
  classical
  exact
    ∀ a L N u D X H k r : ℕ,
    0 < u → 0 < D → 0 < X → 0 < H → 0 < k → u.Coprime N → D * H ≤ X →
    let S := (Finset.Ico L (L + X)).filter fun v => v ≡ a [MOD D] ∧ u * v ≠ N
    let n := fun v : ℕ => ((N : ℤ) - (u : ℤ) * v).natAbs
    let A := k * r
    (∀ v ∈ S, n v ≤ H^k) →
    (∑ v ∈ S, ((n v).divisors.card : ℝ)^r) ≤
      (2 : ℝ)^(A+1) * ((X : ℝ) / D) * (D.divisors.card : ℝ)^(A+1) *
        (1 + Real.log (H : ℝ))^(2^A : ℕ)) := by
  intro a L N u D X H k r _ hD _ hH hk cop b S n A ub
  have t := better (a:=a) (L:=L) hD hH cop b S (fun v hv => mem_filter.mp hv) ub r
  refine t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by positivity)) ?_)
  · have h1 : 1 ≤ tau D := by simpa [tau] using tmono (one_dvd D) hD
    exact pow_le_pow_right₀ h1 ((by simpa using Nat.mul_le_mul_right r hk :
      r ≤ k*r).trans (Nat.le_succ _))
  · have h0 := Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H)
    exact pow_nonneg (by linarith) _
