import Conjectures.Erdos.Oai14OrderTriple.FourthRoots

namespace Emw

def Strong (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n

def Triple (n : ℕ) : Prop := Strong (n-2) ∧ Strong n ∧ Strong (n+2)

def Big (n : ℕ) : Prop := 2^18 ≤ n

def Apex (n b : ℕ) : Prop := n * b^4 < 2^51

end Emw

namespace Emw

def wheel : ℕ := 279734996817854936178276161872067809674997230

def large : ℕ := 136419945745536161434968182656660304431267764518416320282696097376866072958627992538399971585864944556384211390938183008660047279171207590413579322024067055902725008937636466259733059139799062006109160771969313231788958505130766695200086067580052615817435290247450394644293866214246785812292259066138096318075123365781302009436887993882284347857069830672927847714264612577168799451599415698943329708786563761575228996810214445148970848715345300019173378823901456899903721770774926986609287470

def nearSquare (y : Nat) : Bool :=
    (((49947977177929997187468840403834235652209636698053678030891407442649717928742107713297212569320162629731048601184223504718278616776855222476669459 : Nat) >>> (y % 504)) % 2 == 1) &&
    (((28587089395575105601245639680411919695346892796501745068411965233512514067 : Nat) >>> (y % 247)) % 2 == 1) &&
    (((303908791 : Nat) >>> (y % 31)) % 2 == 1) &&
    (((473022961816146413042658758988475 : Nat) >>> (y % 109)) % 2 == 1)
def nearCube (y : Nat) : Bool :=
    (((26391712167905505363031622705443781276327417776177405720900400263117922490144061895310579190424959971258361848492854035069094649757303687074499694428419 : Nat) >>> (y % 504)) % 2 == 1) &&
    (((114017717528809884353855549220539306066188193527377238878667064073263517955 : Nat) >>> (y % 247)) % 2 == 1) &&
    (((1753317655 : Nat) >>> (y % 31)) % 2 == 1) &&
    (((529894126590076699003748065411351 : Nat) >>> (y % 109)) % 2 == 1)
def strip (x : Nat) : Nat :=
  x / x.gcd ((x.gcd large)^52)

def side (x : Nat) : Bool :=
  let y := strip x
  nearSquare y || nearCube y
def rapid (m p : Nat) : Bool :=
  m % ((m.gcd p)^2) == 0
def keep (n : Nat) : Bool :=
  let m := n*n - 4
  rapid m wheel && rapid m large && side (n-2) && side (n+2)
def run (b o s : Nat) : Nat → Bool
  | 0 => true
  | k+1 => !(keep ((o+k*s)^2*b^3)) && run b o s k


def ClearRow (b o s : ℕ) : Prop :=
  ∀ k : ℕ, (o+k*s)^2*b^7 < 2^51 → keep ((o+k*s)^2*b^3) = false

def ClassOK (p r d : ℕ) : Prop :=
  ∀ k : ℕ, (r+k*d)^2 % (p^2) = 2 → (r+k*d)^2 < 2^51 → keep ((r+k*d)^2) = false

def PrimeOK (p : ℕ) : Prop :=
  ClassOK p 5 18 ∧ ClassOK p 13 18 ∧ ClassOK p 3 6

end Emw

namespace Emw

theorem shape {n : ℕ} (hn : 0 < n) (hs : Strong n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a^2*b^3 := by
  let e := fun p : ℕ => n.factorization p / 2 - n.factorization p % 2
  let o := fun p : ℕ => n.factorization p % 2
  refine ⟨∏ p ∈ n.primeFactors, p ^ e p, ∏ p ∈ n.primeFactors, p ^ o p, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · exact Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans (Finset.prod_congr rfl ?_)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have he : 2 ≤ n.factorization p :=
      (hpr.pow_dvd_iff_le_factorization hn.ne').mp (hs p hpr (Nat.dvd_of_mem_primeFactors hp))
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact congrArg (p ^ ·) (show n.factorization p = e p * 2 + o p * 3 by dsimp [e, o]; omega)

theorem roughShape {x : ℕ} (hx : 0 < x) (hB : x ≤ 2^51 + 2) (h : Strong x)
    (hr : ∀ p : ℕ, p.Prime → p ∣ x → 1176 < p) :
    (∃ u : ℕ, x = u^2) ∨ (∃ v : ℕ, x = v^3) := by
  obtain ⟨a, b, ha, hb, he⟩ := shape hx h
  by_cases h1 : a = 1
  · exact Or.inr ⟨b, by simpa only [h1, one_pow, one_mul] using he⟩
  by_cases h2 : b = 1
  · exact Or.inl ⟨a, by simpa only [h2, one_pow, mul_one] using he⟩
  have ha' : 1177 ≤ a := by
    refine (hr _ (Nat.minFac_prime h1) ?_).trans_le (Nat.minFac_le ha)
    rw [he]
    exact dvd_mul_of_dvd_left ((Nat.minFac_dvd a).pow (by decide)) _
  have hb' : 1177 ≤ b := by
    refine (hr _ (Nat.minFac_prime h2) ?_).trans_le (Nat.minFac_le hb)
    rw [he]
    exact dvd_mul_of_dvd_right ((Nat.minFac_dvd b).pow (by decide)) _
  have hlt : 2^51 + 2 < x := by
    rw [he]
    exact lt_of_lt_of_le (by decide : 2^51 + 2 < 1177^2 * 1177^3)
      (Nat.mul_le_mul (Nat.pow_le_pow_left ha' 2) (Nat.pow_le_pow_left hb' 3))
  exact (not_lt_of_ge hB hlt).elim

end Emw

namespace Emw

theorem stripped {x : ℕ} (hx : 0 < x) (hB : x ≤ 2^51 + 2) (h : Strong x)
    (hp : ∀ p : ℕ, p.Prime → p ≤ 1176 → p ∣ large) :
    0 < strip x ∧ strip x ≤ x ∧ Strong (strip x) ∧
      ∀ p : ℕ, p.Prime → p ∣ strip x → 1176 < p := by
  let g := x.gcd large
  let d := x.gcd (g^52)
  have hd : d ∣ x := Nat.gcd_dvd_left _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have hy : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hx hd) hd0
  have rem (p : ℕ) (hpr : p.Prime) (hpy : p ∣ x / d) :
      p ∣ x ∧ ¬ p ∣ g ∧ (x / d).factorization p = x.factorization p := by
    have hpx := hpy.trans (Nat.div_dvd_of_dvd hd)
    have hval : (x / d).factorization p = x.factorization p - d.factorization p := by
      rw [Nat.factorization_div hd, Finsupp.tsub_apply]
    have hpg : ¬ p ∣ g := by
      intro hs
      have hle : x.factorization p ≤ 52 := Nat.factorization_le_of_le_pow
        (hB.trans ((by decide : 2^51 + 2 ≤ 2^52).trans (Nat.pow_le_pow_left hpr.two_le 52)))
      have hpow : p ^ x.factorization p ∣ d :=
        Nat.dvd_gcd ((hpr.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl)
          ((Nat.pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hs 52))
      have hge := (hpr.pow_dvd_iff_le_factorization hd0.ne').mp hpow
      have hypos := hpr.factorization_pos_of_dvd hy.ne' hpy
      omega
    have hpd : ¬ p ∣ d :=
      fun h' => hpg (hpr.dvd_of_dvd_pow (h'.trans (Nat.gcd_dvd_right x (g^52))))
    rw [Nat.factorization_eq_zero_of_not_dvd hpd, Nat.sub_zero] at hval
    exact ⟨hpx, hpg, hval⟩
  refine ⟨hy, Nat.div_le_self x d, ?_, ?_⟩
  · intro p hpr hpy
    obtain ⟨hpx, _, hval⟩ := rem p hpr hpy
    apply (hpr.pow_dvd_iff_le_factorization hy.ne').mpr
    rw [hval]
    exact (hpr.pow_dvd_iff_le_factorization hx.ne').mp (h p hpr hpx)
  · intro p hpr hpy
    obtain ⟨hpx, hpg, _⟩ := rem p hpr hpy
    exact lt_of_not_ge fun hle => hpg (Nat.dvd_gcd hpx (hp p hpr hle))

theorem rapid_true {x w : ℕ} (hx : 0 < x) (h : Strong x) (hw : Squarefree w) :
    rapid x w = true := by
  have hg : x.gcd w ≠ 0 := Nat.gcd_ne_zero_left hx.ne'
  have hsq : Squarefree (x.gcd w) := hw.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have hv : (x.gcd w)^2 ∣ x := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hg) hx.ne').mp
    intro p hpr
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∣ x.gcd w
    · have hpx := hp.trans (Nat.gcd_dvd_left _ _)
      have hl := (Nat.squarefree_iff_factorization_le_one hg).mp hsq p
      have hr := (hpr.pow_dvd_iff_le_factorization hx.ne').mp (h p hpr hpx)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.mul_zero]
      exact Nat.zero_le _
  exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hv)

end Emw

namespace Emw

private def masksBand : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := masksBand k
    x * (if 2 ≤ k+1 ∧ (k+1).gcd x = 1 then k+1 else 1)

private theorem masksStep (k : ℕ) :
    (2 ≤ k+1 ∧ (k+1).gcd (primorial k) = 1) ↔ (k+1).Prime := by
  constructor
  · rintro ⟨h₂, hg⟩
    have hq := Nat.minFac_prime (n := k+1) (by omega)
    refine Nat.prime_def_minFac.mpr ⟨h₂, ?_⟩
    have hle := Nat.minFac_le (n := k+1) (by omega)
    by_contra h
    have hd := Nat.dvd_gcd (Nat.minFac_dvd (k+1)) (hq.dvd_primorial_iff.mpr
      (show (k+1).minFac ≤ k by omega))
    rw [hg] at hd
    exact hq.ne_one (Nat.dvd_one.mp hd)
  · intro hp
    exact ⟨hp.two_le, (hp.coprime_iff_not_dvd.mpr fun h =>
      Nat.not_succ_le_self k (hp.dvd_primorial_iff.mp h)).gcd_eq_one⟩

private theorem masksBand_eq (n : ℕ) : masksBand n = primorial n := by
  induction n with
  | zero => exact primorial_zero.symm
  | succ k ih =>
    rw [masksBand, ih]
    simp only [masksStep]
    simp only [primorial, Finset.prod_filter]
    exact (Finset.prod_range_succ (fun p : ℕ => if p.Prime then p else 1) (k+1)).symm

private theorem masksWheel : wheel = primorial 109 := by
  rw [← masksBand_eq]
  decide +kernel

private theorem masksLarge : large = primorial 1176 := by
  rw [← masksBand_eq]
  decide +kernel

theorem wheel_facts : Squarefree wheel ∧ Squarefree large ∧
    ∀ p : ℕ, p.Prime → p ≤ 1176 → p ∣ large := by
  rw [masksWheel, masksLarge]
  exact ⟨squarefree_primorial 109, squarefree_primorial 1176,
    fun _ hp h => hp.dvd_primorial_iff.mpr h⟩

private theorem masksPower (x k m z : ℕ) (hm : 0 < m)
    (h : ∀ i : Fin m, ((z >>> (i.val^k % m)) % 2 == 1) = true) :
    ((z >>> (x^k % m)) % 2 == 1) = true := by
  rw [Nat.pow_mod]
  exact h ⟨x % m, Nat.mod_lt x hm⟩

theorem square_mask (u : ℕ) : nearSquare (u^2) = true := by
  simp only [nearSquare, Bool.and_eq_true]
  exact ⟨⟨⟨masksPower _ _ _ _ (by decide) (by decide +kernel),
    masksPower _ _ _ _ (by decide) (by decide +kernel)⟩,
    masksPower _ _ _ _ (by decide) (by decide +kernel)⟩,
    masksPower _ _ _ _ (by decide) (by decide +kernel)⟩

theorem cube_mask (v : ℕ) : nearCube (v^3) = true := by
  simp only [nearCube, Bool.and_eq_true]
  exact ⟨⟨⟨masksPower _ _ _ _ (by decide) (by decide +kernel),
    masksPower _ _ _ _ (by decide) (by decide +kernel)⟩,
    masksPower _ _ _ _ (by decide) (by decide +kernel)⟩,
    masksPower _ _ _ _ (by decide) (by decide +kernel)⟩

end Emw

namespace Emw

private theorem crtProducts {x y n : ℕ} :
    x^2 ≡ y^2 [MOD n] ↔ (x+y)*x ≡ (x+y)*y [MOD n] := by
  rw [show (x+y)*x = x*y + x^2 by ring, show (x+y)*y = x*y + y^2 by ring]
  exact ⟨Nat.ModEq.add_left _, Nat.ModEq.add_left_cancel' _⟩

private theorem crtTwoRoots {p x y z : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hx : x^2 % (p^2) = 2) (hy : y^2 % (p^2) = 2) (hz : (y+z) % (p^2) = 0) :
    x ≡ y [MOD p^2] ∨ x ≡ z [MOD p^2] := by
  have hxy : x^2 ≡ y^2 [MOD p^2] := hx.trans hy.symm
  by_cases hs : p ∣ x+y
  · right
    have h0 : p^2 ∣ y+z := Nat.dvd_of_mod_eq_zero hz
    have hsq : y^2 ≡ z^2 [MOD p^2] := by
      apply crtProducts.mpr
      exact (dvd_mul_of_dvd_left h0 y).modEq_zero_nat.trans
        (dvd_mul_of_dvd_left h0 z).zero_modEq_nat
    have hdp : p ∣ p^2 := dvd_pow_self _ (by decide)
    have hnot : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hother : ¬ p ∣ x+z := by
      intro hs'
      have hboth : p ∣ 2*x + (y+z) := by
        rw [show 2*x + (y+z) = (x+y)+(x+z) by ring]
        exact dvd_add hs hs'
      have ht : p ∣ 2*x := (Nat.dvd_add_iff_left (hdp.trans h0)).mpr hboth
      have hd : p ∣ x := (hp.dvd_mul.mp ht).resolve_left hnot
      have hm : x^2 ≡ 2 [MOD p^2] :=
        hx.trans (Nat.mod_eq_of_lt (show 2 < p^2 by nlinarith)).symm
      exact hnot ((hm.dvd_iff hdp).mp (hd.trans (dvd_pow_self _ (by decide))))
    exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hother).pow_left 2)
      (crtProducts.mp (hxy.trans hsq))
  · left
    exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hs).pow_left 2)
      (crtProducts.mp hxy)

private theorem crtUseRow {p r d i k : ℕ} (hd : d.Coprime p) (hi : i < p^2)
    (si : ClearRow 1 (r+i*d) (d*p^2)) (hc : r+k*d ≡ r+i*d [MOD p^2])
    (hB : (r+k*d)^2 < 2^51) : keep ((r+k*d)^2) = false := by
  have hk : k ≡ i [MOD p^2] :=
    Nat.ModEq.cancel_right_of_coprime (hd.symm.pow_left 2)
      (Nat.ModEq.add_left_cancel' r hc)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add
    (hk.symm.le_of_lt_add (by omega))).mp hk.symm
  have ha : r+k*d = r+i*d+t*(d*p^2) := by rw [ht]; ring
  rw [ha] at hB ⊢
  simpa only [one_pow, mul_one] using (si t (by simpa only [one_pow, mul_one] using hB))

theorem liftRoots {p r d i j : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : d.Coprime p)
    (hi : i < p^2) (hj : j < p^2) (hri : (r+i*d)^2 % (p^2) = 2)
    (hrj : (r+i*d+(r+j*d)) % (p^2) = 0)
    (si : ClearRow 1 (r+i*d) (d*p^2)) (sj : ClearRow 1 (r+j*d) (d*p^2)) :
    ClassOK p r d := by
  intro k hk hB
  rcases crtTwoRoots hp h5 hk hri hrj with h | h
  · exact crtUseRow hd hi si h hB
  · exact crtUseRow hd hj sj h hB

theorem noRoots {p : ℕ} (hp : 5 ≤ p) (h : ∀ i : Fin p, i.val^2 % p ≠ 2) :
    PrimeOK p := by
  have hall : ∀ r d : ℕ, ClassOK p r d := by
    intro r d k hk _
    have hroot : (r+k*d)^2 % p = 2 := by
      rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (show 2 ≠ 0 by decide)), hk]
      exact Nat.mod_eq_of_lt (by omega)
    apply False.elim
    exact h ⟨(r+k*d) % p, Nat.mod_lt _ (by omega)⟩ ((Nat.pow_mod _ _ _).symm.trans hroot)
  exact ⟨hall _ _, hall _ _, hall _ _⟩

end Emw

namespace Emw

def CertWindow (b o s l r : ℕ) : Prop :=
  ∀ k : ℕ, l ≤ k → k < r → keep ((o+k*s)^2*b^3) = false

private theorem certGet {b o s k r : ℕ} (h : run b o s r = true) (hk : k < r) :
    keep ((o+k*s)^2*b^3) = false := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ r ih =>
    rw [run, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with he | hl
    · subst k
      exact h.1
    · exact ih h.2 hl

theorem certTake (b o s l m : ℕ) (h : run b (o+l*s) s m = true) :
    CertWindow b o s l (l+m) := by
  intro k hl hr
  have i := certGet h (show k-l < m by omega)
  rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hl] at i
  exact i

theorem certJoin {b o s l m r : ℕ} (u : CertWindow b o s l m)
    (v : CertWindow b o s m r) : CertWindow b o s l r := by
  intro k hl hr
  rcases Nat.lt_or_ge k m with h | h
  · exact u k hl h
  · exact v k h hr

theorem certFinish {b o s m : ℕ} (w : CertWindow b o s 0 m)
    (hm : 2^51 ≤ (o+m*s)^2*b^7) : ClearRow b o s := by
  intro k hk
  apply w k (Nat.zero_le k)
  by_contra! h
  exact (not_le_of_gt hk) (le_trans hm (by gcongr))

end Emw
