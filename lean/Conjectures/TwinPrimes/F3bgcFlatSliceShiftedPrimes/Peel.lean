import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Lower

/-
SPDX-License-Identifier: Apache-2.0
A cube and a squarefree cofactor give unique coordinates on the
flat slice. In particular the transition error is paid only once.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n t w H r k a l D j : ℕ} {P F F' c c' d Z h : R} {p : Pt}

def permitted (n : ℕ) (h : R) :=
  (smallM (n/3)).filter fun c => IsCoprime c h

def remainders (n : ℕ) (c : R) :=
  (flat (n-3*c.natDegree)).filter fun F => Squarefree F

abbrev Code := Σ _c : R, R

def codes (n : ℕ) (h : R) : Finset Code := (permitted n h).sigma (remainders n)
def decode (Z h : R) (u : Code) := revertP Z h u.1 u.2

theorem permit_mem : c ∈ permitted n h ↔ c.Monic ∧ c.natDegree ≤ n/3 ∧ IsCoprime c h := by
  rw [permitted,mem_filter,small_mem,and_assoc]

theorem code_mem {u : Code} :
    u ∈ codes n h ↔ (u.1.Monic ∧ u.1.natDegree ≤ n/3 ∧ IsCoprime u.1 h) ∧
      u.2 ∈ flat (n-3*u.1.natDegree) ∧ Squarefree u.2 := by
  rw [codes,mem_sigma,permit_mem,remainders,mem_filter]

theorem Twist.decode_mem (ht : Twist n Z h) {u : Code} (hu : u ∈ codes n h) :
    decode Z h u ∈ flat n := by
  obtain ⟨⟨hm,hd,_⟩,hf,_⟩ := code_mem.mp hu
  exact ht.rev_mem (mMem.mpr ⟨hm,rfl⟩) (by omega) hf

theorem cube_unique (hp : p ≠ 0) (hc : c.Monic) (hf : slots F)
    (hs : Squarefree F) (he : c^3*F = G p) : c = common p := by
  obtain ⟨q,rfl⟩ := exists_G hf
  have he' : scale c q = p := G_inj ((G_scale _ _).trans he)
  have hd : c ∣ common p := by
    rw [← he']
    exact dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
  exact part_unique hp hc hd ((mul_left_cancel₀ (pow_ne_zero 3 hc.ne_zero)
    (he.trans (part_G hc.ne_zero hd).symm)) ▸ hs)

theorem Twist.decode_inj (ht : Twist n Z h) : Set.InjOn (decode Z h) (codes n h : Set Code) := by
  intro u hu v hv he
  obtain ⟨⟨h₁,hd,_⟩,hf,hs⟩ := code_mem.mp hu
  obtain ⟨⟨h₂,_,_⟩,hf',hs'⟩ := code_mem.mp hv
  have hh : u.1^3*u.2 = v.1^3*v.2 := sub_left_inj.mp (mul_left_cancel₀ ht.zn he)
  obtain ⟨p,hp⟩ := exists_G (fMem.mp (peel_flat ht.okn (mMem.mpr ⟨h₁,rfl⟩)
    hf (by omega))).2
  have hp' : p ≠ 0 := by
    intro hz
    rw [hz,G_zero] at hp
    exact mul_ne_zero (pow_ne_zero 3 h₁.ne_zero) (mMem.mp (fMem.mp hf).1).1.ne_zero hp.symm
  have hc := (cube_unique hp' h₁ (fMem.mp hf).2 hs hp.symm).trans
    (cube_unique hp' h₂ (fMem.mp hf').2 hs' (hh.symm.trans hp.symm)).symm
  rw [hc] at hh
  exact Sigma.ext hc (heq_of_eq (mul_left_cancel₀ (pow_ne_zero 3 h₂.ne_zero) hh))

theorem Twist.cop_prime (ht : Twist n Z h) (hn : 0 < n) (hp : P ∈ M n)
    (hi : Irreducible P) (hc : c.Monic) (hd : c.natDegree ≤ n/3)
    (he : c^3*F = Z*P+h) : IsCoprime c h := by
  refine isCoprime_of_prime_dvd (fun h => hc.ne_zero h.1) ?_
  intro q hq hqc hqh
  have hh := dvd_sub (dvd_mul_of_dvd_left (hqc.trans
    (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0))) F) hqh
  rw [he,add_sub_cancel_right] at hh
  have hZ := (isCoprime_zero_left.mpr (scalar_unit ht.zn ht.zd)).of_isCoprime_of_dvd_left (dvd_zero q)
  have hdiv := hq.irreducible.dvd_symm hi (hZ.dvd_of_dvd_mul_left hh)
  have := natDegree_le_of_dvd (hdiv.trans hqc) hc.ne_zero
  have := (mMem.mp hp).2
  omega

theorem Twist.encode (ht : Twist n Z h) (hn : 0 < n) (hp : P ∈ primeSet (flat n)) :
    ∃ u ∈ codes n h, decode Z h u = P := by
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨hm,hf⟩ := fMem.mp (ht.direct_flat hp)
  obtain ⟨p,he⟩ := exists_G hf
  rw [← he] at hm
  obtain ⟨hm,hd⟩ := mMem.mp hm
  have hpn : p ≠ 0 := by intro h; rw [h,G_zero] at hm; exact hm.ne_zero rfl
  let c := common p
  let F := G (part c p)
  have hc : c.Monic := common_mon hpn
  have heq : c^3*F = G p := part_G hc.ne_zero (dvd_refl _)
  have hm' : F.Monic := part_monic hm hc (dvd_refl _)
  have hs : Squarefree F :=
    (G_sf _).mpr (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (common_ne hpn))
  have hd' : 3*c.natDegree+F.natDegree = n := by
    rw [← natDegree_pow,← (hc.pow 3).natDegree_mul hm',heq,hd]
  have hcop := ht.cop_prime hn (fMem.mp hp).1 hi hc (by omega) (heq.trans he)
  refine ⟨⟨c,F⟩,code_mem.mpr ⟨⟨hc,show c.natDegree ≤ n/3 by omega,hcop⟩,
    fMem.mpr ⟨mMem.mpr ⟨hm',show F.natDegree = n-3*c.natDegree by omega⟩,G_flat _⟩,hs⟩,?_⟩
  change Z*(c^3*F-h) = P
  rw [heq,he,ht.fwd]

def coeff (b : Bool) (c : R) := if b then lam c else if c=1 then (1:ℝ) else 0

theorem coeff_le (b : Bool) (hc : c.Monic) : |coeff b c| ≤ 1 := by
  unfold coeff
  split
  · exact (lam_abs hc).le
  split <;> simp

theorem cube_weight (b : Bool) (hc : c.Monic) (hm : F.Monic) (hs : Squarefree F) :
    wt b (c^3*F) = coeff b c * mu F := by
  unfold wt coeff
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    split
    · rename_i he; simp [he]
    rename_i he
    have hh : ¬Squarefree (c^3*F) := fun h => he (hc.isUnit_iff.mp
      (h c (dvd_mul_of_dvd_left (by rw [← pow_two]; exact pow_dvd_pow _ (by decide)) _)))
    rw [mu_sf,ite_eq_right hh,zero_mul]
  · simp only [↓reduceIte]
    rw [lam_mul (hc.pow 3) hm,show c^3 = c*c*c by ring,lam_mul (hc.mul hc) hc,
      lam_mul hc hc,lam_sq hc,one_mul,mu_sf,ite_eq_left hs]

def target (n : ℕ) (Z h : R) (b : Bool) :=
  ∑ P ∈ primeSet (flat n), wt b (Z*P+h)

theorem target_eq (ht : Twist n Z h) (hn : 0 < n) (b : Bool) :
    target n Z h b =
      ∑ c ∈ permitted n h, coeff b c * primeLine n c.natDegree Z h c := by
  let f (u : Code) := coeff b u.1 * mu u.2
  have he : ∑ u ∈ codes n h with Irreducible (decode Z h u), f u = target n Z h b := by
    refine sum_bij (fun u _ => decode Z h u) ?_ ?_ ?_ ?_
    · exact fun u hu => mem_filter.mpr ⟨ht.decode_mem (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
    · exact fun u hu v hv => ht.decode_inj (mem_filter.mp hu).1 (mem_filter.mp hv).1
    · intro P hp
      obtain ⟨u,hu,he⟩ := ht.encode hn hp
      exact ⟨u,mem_filter.mpr ⟨hu,by rw [he]; exact (mem_filter.mp hp).2⟩,he⟩
    · intro u hu
      obtain ⟨⟨hc,_,_⟩,hf,hs⟩ := code_mem.mp (mem_filter.mp hu).1
      rw [decode,revertP,ht.rev,cube_weight b hc (mMem.mp (fMem.mp hf).1).1 hs]
  rw [← he,codes,filter_sigma,sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [primeLine,mul_sum,remainders,filter_filter,sum_filter,sum_filter]
  refine sum_congr rfl fun F _ => ?_
  simp only [f,decode]
  by_cases hs : Squarefree F
  · simp [hs]
  simp [hs,mu_sf]

theorem charge_sum (ht : Twist n Z h) (W : ℕ → ℝ) :
    ∑ c ∈ permitted n h, chargeLine n c.natDegree Z h c W ≤ seamTotal n W := by
  have he : ∑ c ∈ permitted n h, chargeLine n c.natDegree Z h c W =
      ∑ u ∈ codes n h, if Squarefree (decode Z h u) then seam W (decode Z h u) else 0 := by
    rw [codes,sum_sigma]
    rfl
  rw [he,seamTotal,sum_filter]
  refine sum_inject (decode Z h) (fun _ hu => ht.decode_mem hu)
    (fun _ hu _ hv => ht.decode_inj hu hv) (fun _ _ => le_rfl) ?_
  intro P _
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem short_permitted (h : R) (n a : ℕ) :
    ((permitted n h).filter (fun c => c.natDegree ≤ 10*a)).card ≤ 3^(10*a+1) := by
  refine (card_le_card ?_).trans (vCard _).le
  exact fun _ hc => vOfLe (mem_filter.mp hc).2

def paid (n : ℕ) (Z h : R) (b : Bool) (c : R) :=
  |(n:ℝ) * (coeff b c * primeLine n c.natDegree Z h c)|

theorem paid_le (hc : c.Monic) (n : ℕ) (Z h : R) (b : Bool) :
    paid n Z h b c ≤ |(n:ℝ)*primeLine n c.natDegree Z h c| := by
  rw [paid,mul_left_comm,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (coeff_le b hc)

theorem paid_short (s : Setup n t w H r k a) (ht : Twist n Z h) (b : Bool) :
    ∑ c ∈ permitted n h with c.natDegree ≤ 10*a, paid n Z h b c ≤
      (3:ℝ)^(size n-70*a) + seamTotal n (cutoff n w) := by
  have he (c : R) (hc : c ∈ (permitted n h).filter fun c => c.natDegree ≤ 10*a) :
      paid n Z h b c ≤ (3:ℝ)^(size n-85*a) + chargeLine n c.natDegree Z h c (cutoff n w) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hc
    obtain ⟨hm,_,hh⟩ := permit_mem.mp h₁
    exact (paid_le hm ..).trans (primeLine_bound s ht (mMem.mpr ⟨hm,rfl⟩) h₂ hh)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (sum_pow (short_permitted ..) (fun _ _ => le_rfl)
    (by have := s.big; have := s.size; have := s.cut; omega))
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => chargeLine_nn ..)).trans (charge_sum ht _))

theorem paid_triv (s : Setup n t w H r k a) (ht : Twist n Z h) (b : Bool)
    (hc : c.Monic) (hl : 3*c.natDegree ≤ n) :
    paid n Z h b c ≤ (3:ℝ)^(a+size (n-3*c.natDegree)) := by
  refine (paid_le hc ..).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),pow_add]
  have hn : (n:ℝ) ≤ 3^a := real_pow ((Nat.le_succ n).trans s.tiny.poly)
  refine mul_le_mul hn ?_ (abs_nonneg _) (by positivity)
  exact (abs_sum_card _ _ (fun _ _ => mu_le _)).trans
    (real_pow ((card_filter_le ..).trans (flat_card (ok_sub ht.okn hl)).le))

theorem paid_tail (s : Setup n t w H r k a) (ht : Twist n Z h) (b : Bool) :
    ∑ c ∈ permitted n h with ¬c.natDegree ≤ 10*a, paid n Z h b c ≤
      (3:ℝ)^(size n-8*a) := by
  let C := (permitted n h).filter (fun c => ¬c.natDegree ≤ 10*a)
  have hm (c : R) (hc : c ∈ C) : c.natDegree ∈ range (n+1) := by
    have := (permit_mem.mp (mem_filter.mp hc).1).2.1
    exact mem_range.mpr (by omega)
  change ∑ c ∈ C, paid n Z h b c ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  have := s.size
  have := s.cut
  refine sum_pow (j := size n-9*a) ((card_range _).le.trans s.tiny.poly) ?_ (by omega)
  intro l _
  let T := C.filter fun c => c.natDegree = l
  by_cases hv : T.Nonempty
  · obtain ⟨d,hd⟩ := hv
    obtain ⟨hh,he⟩ := mem_filter.mp hd
    obtain ⟨hh,hn⟩ := mem_filter.mp hh
    have := (permit_mem.mp hh).2.1
    have hl : 3*l ≤ n := by omega
    have ht' : T ⊆ M l := by
      intro c hc
      exact mMem.mpr ⟨(permit_mem.mp (mem_filter.mp (mem_filter.mp hc).1).1).1,(mem_filter.mp hc).2⟩
    refine sum_pow (j := a+size (n-3*l)) ((card_le_card ht').trans (mCard _).le)
      ?_ (by have := size_sub hl; omega)
    intro c hc
    obtain ⟨hm,he⟩ := mMem.mp (ht' hc)
    exact (paid_triv s ht b hm (by omega)).trans (by rw [he])
  change ∑ i ∈ T, paid n Z h b i ≤ _
  rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
  positivity

theorem target_estimate (s : Setup n t w H r k a) (ht : Twist n Z h) (b : Bool) :
    |(n:ℝ)*target n Z h b| ≤ (3:ℝ)^(size n-a) + seamTotal n (cutoff n w) := by
  rw [target_eq ht s.tiny.pos b,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  change ∑ c ∈ permitted n h, paid n Z h b c ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun c => c.natDegree ≤ 10*a)]
  refine (add_le_add (paid_short s ht b) (paid_tail s ht b)).trans ?_
  rw [add_right_comm]
  exact add_le_add (add_pow (by have := s.size; have := s.cut; have := s.big; omega)
    (by have := s.size; have := s.cut; have := s.big; omega)) le_rfl

theorem target_scaled (s : Setup n t w H r k a) (ht : Twist n Z h) (b : Bool) :
    (H:ℝ)*|(n:ℝ)*target n Z h b| ≤ (1+seamConstant)*3^size n := by
  refine (mul_le_mul_of_nonneg_left (target_estimate s ht b) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add,add_mul,one_mul]
  refine add_le_add ?_ (seam_bound s.scale)
  have hh := real_pow (s.scale.hle.trans ((Nat.le_succ _).trans s.tiny.poly))
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [← pow_add,Nat.add_sub_of_le (show a ≤ size n by have := s.size; have := s.cut; omega)]

theorem shifted_result (ε : ℝ) (b : Bool) (heps : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (e : ZMod 3) (h : R), n₀ ≤ n → ok n → e ≠ 0 →
      valid n e h → slots h → |target n (C e) h b| ≤ ε*((3:ℝ)^size n / n) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (max 10000000 ((1+seamConstant)/ε))
  have hl : 10000000 ≤ H := by exact_mod_cast (le_max_left _ _).trans hH.le
  have hε := (div_le_iff₀ heps).mp ((le_max_right _ _).trans hH.le)
  obtain ⟨n₀,hN⟩ := choose_lengths hl
  refine ⟨n₀,?_⟩
  intro n e h hn ho he hh hf
  obtain ⟨t,w,r,k,a,s⟩ := hN n hn ho
  have hh' := (target_scaled s (twist ho he hh hf) b).trans
    (mul_le_mul_of_nonneg_right hε (by positivity))
  have h₀ : (0:ℝ) < H := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast s.tiny.pos
  rw [abs_mul,abs_of_pos hn',mul_assoc (H:ℝ) ε] at hh'
  rw [← mul_div_assoc,le_div_iff₀ hn',mul_comm]
  exact (mul_le_mul_iff_right₀ h₀).mp hh'

end SliceShift
