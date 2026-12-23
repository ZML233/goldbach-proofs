import Conjectures.TriangleLogSaving.Pf17.Setup

-- VDBase
noncomputable section
open scoped Classical symmDiff
namespace PF

abbrev Roots := (p : ℕ) → Finset (ZMod p)
def signP (p : ℕ) (z : ZMod p) : ℝ :=
  if jacobiSym (z.val : ℤ) p = -1 then -1 else 1
def loc (p : ℕ) (S : Finset (ZMod p)) (x : ℕ) :=
  ∏ z ∈ S, signP p (z - x)
def modP (P : Finset ℕ) : ℕ := ∏ p ∈ P, p
def fieldProd (P : Finset ℕ) (S : Roots) (x : ℕ) := ∏ p ∈ P, loc p (S p) x
def diffRoots (S : Roots) (h : ℕ) : Roots := fun p =>
  S p ∆ (S p).image (fun z => z - (h : ZMod p))
def pairRoots (n b : ℕ) (V W : Finset ℕ) : Roots := fun p =>
  (if p ∈ V then {(n : ZMod p)} else ∅) ∆ (if p ∈ W then {(b : ZMod p)} else ∅)
def penalty (S : Roots) (s D p : ℕ) : ℝ :=
  if (S p).Nonempty then (s:ℝ)/p + 14 * D / Real.sqrt p else 1
def LocalBound : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p → ∀ A : Finset (ZMod p), A.Nonempty →
    |∑ x ∈ Finset.range p, loc p A x| ≤ 14 * A.card * Real.sqrt p
def Blocks (X H : ℕ) (P : Finset ℕ) : ℕ → Finset ℕ → Prop
  | 0, D => D = P
  | s+1, D => ∃ A B : Finset ℕ, Disjoint A B ∧ D = A ∪ B ∧ H * modP A ≤ X ∧ Blocks X H P s B
def Envelope (X H : ℕ) (P : Finset ℕ) (s D : ℕ) (S : Roots) : ℝ :=
  1 / (H:ℝ) + (modP P:ℝ) / X + ∏ p ∈ P, penalty S s D p
def scale (X l r : ℕ) (f : ℕ → ℝ) : ℝ :=
  |∑ x ∈ Finset.Ico l r, f x| / (48 * X)
end PF
end

-- VDRoots
noncomputable section
namespace PF
open scoped Classical symmDiff

theorem loc_abs (p x : ℕ) (A : Finset (ZMod p)) : |loc p A x| = 1 := by
  rw [loc, Finset.abs_prod]
  refine Finset.prod_eq_one fun z _ => ?_
  unfold signP
  split <;> simp

theorem loc_symmDiff (p x : ℕ) (A B : Finset (ZMod p)) :
    loc p (A ∆ B) x = loc p A x * loc p B x := by
  have h₁ : loc p (A ∆ B) x * loc p (A ∩ B) x = loc p (A ∪ B) x := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.prod_sdiff (Finset.inter_subset_left.trans Finset.subset_union_left)
  have h₂ : loc p (A ∩ B) x * loc p (A ∩ B) x = 1 := by
    rw [← sq, ← sq_abs, loc_abs, one_pow]
  calc
    _ = loc p (A ∆ B) x * (loc p (A ∩ B) x * loc p (A ∩ B) x) := by rw [h₂,mul_one]
    _ = loc p (A ∪ B) x * loc p (A ∩ B) x := by rw [← mul_assoc,h₁]
    _ = _ := Finset.prod_union_inter

theorem loc_diff (p h x : ℕ) (S : Roots) :
    loc p (diffRoots S h p) x = loc p (S p) x * loc p (S p) (x+h) := by
  rw [diffRoots, loc_symmDiff]
  congr 1
  unfold loc
  rw [Finset.prod_image sub_left_injective.injOn]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Nat.cast_add, sub_sub, add_comm (h:ZMod p)]

theorem loc_period (p x h : ℕ) (A : Finset (ZMod p)) (hd : p ∣ h) :
    loc p A (x+h) = loc p A x := by
  simp only [loc, Nat.cast_add, (ZMod.natCast_eq_zero_iff h p).mpr hd, add_zero]

theorem roots_card (S : Roots) (p h : ℕ) :
    (diffRoots S h p).card ≤ 2*(S p).card := by
  rw [diffRoots, two_mul]
  exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

theorem roots_valid (p h : ℕ) (hp : p.Prime) (S : Roots) (hne : (S p).Nonempty)
    (hsmall : (S p).card < p) (hu : ¬ p ∣ h) : (diffRoots S h p).Nonempty := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hh : (h:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff h p).not.mpr hu
  by_contra he
  have ht := Finset.symmDiff_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)
  obtain ⟨a,ha⟩ := hne
  have orbit (i : ℕ) : a - (i:ZMod p) * h ∈ S p := by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [ht, Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub]
      exact Finset.mem_image.mpr ⟨_,ih,rfl⟩
  have hall : S p = Finset.univ := by
    apply Finset.univ_subset_iff.mp
    intro z _
    have hm := orbit ((a-z)/(h:ZMod p)).val
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hh, sub_sub_cancel] at hm
  rw [hall, Finset.card_univ, ZMod.card] at hsmall
  exact lt_irrefl _ hsmall

end PF
end

-- VDCRT
noncomputable section
namespace PF
open scoped Classical

theorem sum_period_mul {f : ℕ → ℝ} {d : ℕ} (hf : Function.Periodic f d) (k : ℕ) :
    (∑ x ∈ Finset.range (d*k), f x) = k * (∑ x ∈ Finset.range d, f x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq (x : ℕ) : f (d*k+x) = f x := by
      rw [Nat.add_comm, Nat.mul_comm d k]
      exact hf.nat_mul k x
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp_rw [heq]

private theorem crt_mod {f : ℕ → ℝ} {p : ℕ} (hf : Function.Periodic f p) (x : ℕ) :
    f x = f (x % p) := by
  have h : f (x % p + x/p * p) = f (x % p) := hf.nat_mul (x/p) (x % p)
  rwa [Nat.mul_comm (x/p), Nat.mod_add_div] at h

theorem crt_sum (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (f : ℕ → ℕ → ℝ) (per : ∀ p ∈ P, ∀ x, f p (x+p) = f p x) :
    (∑ x ∈ Finset.range (modP P), ∏ p ∈ P, f p x) =
      ∏ p ∈ P, ∑ x ∈ Finset.range p, f p x := by
  let r : ℕ → (p : ℕ) → p ∈ P → ℕ := fun x p _ => x % p
  let T := P.pi (fun p => Finset.range p)
  let S := Finset.range (modP P)
  have hc : T.card = S.card := by simp [T, S, modP]
  have hs : T ⊆ S.image r := by
    intro u hu
    let a := fun p => if h : p ∈ P then u p h else 0
    have hz : ∀ p ∈ P, p ≠ 0 := fun p h => (hp p h).ne_zero
    have hco : Set.Pairwise (P : Set ℕ) Nat.Coprime :=
      fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne
    let x := Nat.chineseRemainderOfFinset a (fun p => p) P hz hco
    refine Finset.mem_image.mpr ⟨x.val, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod a (fun p => p) hz hco)
    · funext p h
      have he : x.val % p = a p % p := x.property p h
      have hu' : u p h < p := Finset.mem_range.mp (Finset.mem_pi.mp hu p h)
      simpa only [r, a, dite_eq_left h, Nat.mod_eq_of_lt hu'] using he
  have heq : T = S.image r :=
    Finset.eq_of_subset_of_card_le hs (Finset.card_image_le.trans hc.ge)
  have hi : Set.InjOn r S := Finset.card_image_iff.mp ((congrArg Finset.card heq.symm).trans hc)
  unfold T at heq
  rw [Finset.prod_sum (κ := fun _ => ℕ) P (fun p => Finset.range p) f, heq, Finset.sum_image hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_attach P (fun p => f p x)]
  exact Finset.prod_congr rfl fun p _ => crt_mod (per p p.prop) x

private theorem crt_sum_Icc {f : ℕ → ℝ} {H : ℕ} (hf : f H = f 0) :
    (∑ x ∈ Finset.Icc 1 H, f x) = ∑ x ∈ Finset.range H, f x := by
  have he : Finset.Icc 1 H = (Finset.range (H+1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  apply add_right_cancel (b := f 0)
  rw [he, Finset.sum_erase_add _ _ (by simp), Finset.sum_range_succ, hf]

theorem crt_multiple (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (H : ℕ) (hH : 1 ≤ H) (hd : modP P ∣ H)
    (f : ℕ → ℕ → ℝ) (per : ∀ p ∈ P, ∀ x, f p (x+p) = f p x) :
    (∑ x ∈ Finset.Icc 1 H, ∏ p ∈ P, f p x) / (H:ℝ) =
      ∏ p ∈ P, (∑ x ∈ Finset.range p, f p x) / (p:ℝ) := by
  let g := fun x => ∏ p ∈ P, f p x
  have hg : Function.Periodic g (modP P) := by
    intro x
    refine Finset.prod_congr rfl fun p h => ?_
    have hd' : p ∣ modP P := Finset.dvd_prod_of_mem (fun p => p) h
    obtain ⟨k,hk⟩ := hd'
    rw [hk, Nat.mul_comm p k]
    exact (show Function.Periodic (f p) p from per p h).nat_mul k x
  obtain ⟨k,rfl⟩ := hd
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by intro h; simp [h] at hH)
  have h0 : g (modP P * k) = g 0 := by
    rw [Nat.mul_comm]
    exact hg.nat_mul_eq k
  rw [crt_sum_Icc h0, sum_period_mul hg, Finset.prod_div_distrib, ← Nat.cast_prod,
    Nat.cast_mul, mul_comm (↑(modP P) : ℝ) (k:ℝ), mul_div_mul_left _ _ hk]
  exact congrArg (fun z : ℝ => z / (modP P : ℝ)) (crt_sum P hp f per)

end PF
end

-- VDStep
noncomputable section
namespace PF

/-- A translate of the restriction to the interval, extended by zero. -/
private def delayed (l r : ℕ) (g : ℕ → ℝ) (s x : ℕ) : ℝ :=
  if x ∈ Finset.Ico (l+s) (r+s) then g (x-s) else 0

private theorem vd_transport {l r s L : ℕ} (hr : r+s ≤ L) (f g : ℕ → ℝ) :
    (∑ x ∈ Finset.range L, f x * delayed l r g s x) =
      ∑ x ∈ Finset.Ico l r, f (x+s) * g x := by
  have hs : Finset.Ico (l+s) (r+s) ⊆ Finset.range L := fun x hx =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hr)
  simp only [delayed, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
    ← Finset.sum_Ico_add']
  simp

private theorem vd_overlap {l r u v L d : ℕ} (hv : r + d*v ≤ L)
    (huv : u ≤ v) (g : ℕ → ℝ) :
    (∑ x ∈ Finset.range L, delayed l r g (d*u) x * delayed l r g (d*v) x) =
      ∑ x ∈ Finset.Ico l (r-d*(v-u)), g x * g (x+d*(v-u)) := by
  rw [vd_transport hv]
  have he : d*v = d*u + d*(v-u) := by rw [← Nat.mul_add, Nat.add_sub_of_le huv]
  have hI : Finset.Ico l (r-d*(v-u)) =
      (Finset.Ico l r).filter (fun x => x + d*v ∈ Finset.Ico (l+d*u) (r+d*u)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [delayed, ite_mul, zero_mul, show x+d*v-d*u = x+d*(v-u) by omega, mul_comm _ (g x)]

private theorem vd_periodic {d : ℕ} {f : ℕ → ℝ} (hp : ∀ x, f (x+d) = f x)
    (u x : ℕ) : f (x+d*u) = f x := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]

private theorem vd_shifts {H d l r L : ℕ} (hr : ∀ u < H, r + d*u ≤ L)
    {f : ℕ → ℝ} (g : ℕ → ℝ) (hp : ∀ x, f (x+d) = f x) :
    (∑ x ∈ Finset.range L, f x * (∑ u ∈ Finset.range H, delayed l r g (d*u) x)) =
      H * ∑ x ∈ Finset.Ico l r, f x * g x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _u ∈ Finset.range H, ∑ x ∈ Finset.Ico l r, f x * g x := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [vd_transport (hr u (Finset.mem_range.mp hu))]
      simp_rw [vd_periodic hp]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Finset.mul_sum]

private theorem vd_gram (S U : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ x ∈ S, (∑ u ∈ U, F u x)^2) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ x ∈ S, F u x * F v x := by
  simp only [sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem vd_subsum {H : ℕ} {B : ℕ → ℝ} (hB : ∀ h, 0 ≤ B h)
    (S : Finset ℕ) (p : ℕ → ℕ) (hinj : Set.InjOn p S) (hp : ∀ v ∈ S, p v ≤ H) :
    (∑ v ∈ S, B (p v)) ≤ ∑ h ∈ Finset.Icc 0 H, B h := by
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hB h)
  intro h hh
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp v hv⟩

private theorem vd_row {H u : ℕ} (hu : u < H) {B : ℕ → ℝ} (hB : ∀ h, 0 ≤ B h)
    {A : ℕ → ℕ → ℝ} (hsymm : ∀ u v, A u v = A v u)
    (hoff : ∀ u v, u ≤ v → v < H → A u v ≤ B (v-u)) :
    (∑ v ∈ Finset.range H, A u v) ≤ 2 * ∑ h ∈ Finset.Icc 0 H, B h := by
  calc
    _ ≤ ∑ v ∈ Finset.range H,
        ((if u ≤ v then B (v-u) else 0) + (if v ≤ u then B (u-v) else 0)) := by
      refine Finset.sum_le_sum fun v hv => ?_
      rcases le_total u v with h | h
      · rw [ite_eq_left h]
        apply (hoff u v h (Finset.mem_range.mp hv)).trans
        exact le_add_of_nonneg_right (ite_nonneg (hB _) le_rfl)
      · rw [ite_eq_left h, hsymm]
        apply (hoff v u h hu).trans
        exact le_add_of_nonneg_left (ite_nonneg (hB _) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, two_mul]
      refine add_le_add (vd_subsum hB _ (fun v => v-u) ?_ ?_)
        (vd_subsum hB _ (fun v => u-v) ?_ ?_)
      · intro v hv w hw h
        dsimp only at h
        simp only [Finset.mem_coe, Finset.mem_filter] at hv hw
        omega
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range] at hv
        omega
      · intro v hv w hw h
        dsimp only at h
        simp only [Finset.mem_coe, Finset.mem_filter] at hv hw
        omega
      · intro v _
        omega

private theorem vd_matrix {H L d l r : ℕ} (hr : ∀ u < H, r + d*u ≤ L)
    (g : ℕ → ℝ) :
    (∑ x ∈ Finset.range L, (∑ u ∈ Finset.range H, delayed l r g (d*u) x)^2) ≤
      H * (2 * ∑ h ∈ Finset.Icc 0 H,
        |∑ x ∈ Finset.Ico l (r-d*h), g x * g (x+d*h)|) := by
  let F (u : ℕ) := delayed l r g (d*u)
  let A (u v : ℕ) := ∑ x ∈ Finset.range L, F u x * F v x
  have hsymm (u v : ℕ) : A u v = A v u :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [vd_gram _ _ F]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (2 * ∑ h ∈ Finset.Icc 0 H,
    |∑ x ∈ Finset.Ico l (r-d*h), g x * g (x+d*h)|) ?_) ?_
  · intro u hu
    refine vd_row (Finset.mem_range.mp hu) (fun h => abs_nonneg _) hsymm ?_
    intro i j hij hj
    exact (vd_overlap (l := l) (hr j hj) hij g).le.trans (le_abs_self _)
  · rw [nsmul_eq_mul, Finset.card_range]

private theorem vd_mass (S : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∑ x ∈ S, f x ^ 2) ≤ (S.card:ℝ) := by
  calc
    _ ≤ ∑ _x ∈ S, (1:ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    _ = _ := by simp

private theorem vd_finish {H X S C : ℝ} (hH : 0 < H) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hi : (H*S)^2 ≤ 3*X * (H * (2 * (2*X + C)))) :
    S^2 ≤ 12*X^2/H + 12*X/H*C := by
  apply le_of_mul_le_mul_left _ (pow_pos hH 2)
  rw [← mul_pow]
  apply hi.trans
  calc
    _ = H^2 * (12*X^2/H + 6*X/H*C) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-- A single van der Corput step for a bounded product with one periodic factor.
Each shift lies in a common window of length 3X. -/
theorem vd_step (X H d l r : ℕ) (hx : 1 ≤ X) (hh : 1 ≤ H) (hs : H*d ≤ X)
    (hr : r ≤ 2*X) (f g : ℕ → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (period : ∀ x, f (x+d) = f x) :
    (∑ x ∈ Finset.Ico l r, f x * g x)^2 ≤
      12*(X:ℝ)^2/H + 12*(X:ℝ)/H *
        ∑ h ∈ Finset.Icc 1 H, |∑ x ∈ Finset.Ico l (r-d*h), g x * g (x+d*h)| := by
  have hH : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hwin (u : ℕ) (hu : u < H) : r + d*u ≤ 3*X := by
    have hd := Nat.mul_le_mul_left d hu.le
    rw [Nat.mul_comm H d] at hs
    omega
  have hF : (∑ x ∈ Finset.range (3*X), f x ^ 2) ≤ 3*(X:ℝ) := by
    simpa using vd_mass (Finset.range (3*X)) hf
  have hG : |∑ x ∈ Finset.Ico l r, g x * g x| ≤ 2*(X:ℝ) := by
    have hnn : 0 ≤ ∑ x ∈ Finset.Ico l r, g x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [← sq, abs_of_nonneg hnn]
    apply (vd_mass (Finset.Ico l r) hg).trans
    rw [Nat.card_Ico]
    exact_mod_cast (show r-l ≤ 2*X by omega)
  let F (x : ℕ) := ∑ u ∈ Finset.range H, delayed l r g (d*u) x
  apply vd_finish hH hX.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [← vd_shifts hwin g period]
  apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (3*X)) f F)
  refine mul_le_mul hF ((vd_matrix (l := l) hwin g).trans ?_)
    (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le H), Finset.sum_cons,
    ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add, Nat.mul_zero, Nat.sub_zero]
  simp only [Nat.add_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hG le_rfl)
    (by norm_num)) (by positivity)

end PF
end

-- VDPower
namespace PF

private theorem vd_mean_pow {I : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ i ∈ I, 0 ≤ g i)
    {A : ℝ} (hA : 0 < A) (hc : (I.card : ℝ) ≤ A) (n : ℕ) :
    ((∑ i ∈ I, g i)/A)^(n+1) ≤ (∑ i ∈ I, g i^(n+1))/A := by
  rw [div_pow]
  calc
    _ ≤ (A^n * ∑ i ∈ I, g i^(n+1))/A^(n+1) := by
      refine div_le_div_of_nonneg_right ((pow_sum_le_card_mul_sum_pow hg n).trans ?_)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _)
        (Finset.sum_nonneg fun i hi => pow_nonneg (hg i hi) _)
    _ = _ := by rw [pow_succ, mul_div_mul_left _ _ (pow_ne_zero n hA.ne')]

/-- Adjoin the diagonal term as one extra summand, then use the power mean
inequality with denominator 2H, which dominates the number of terms. -/
theorem vd_power (H s : ℕ) (hh : 1 ≤ H) (x : ℝ) (f : ℕ → ℝ) (hx : 0 ≤ x)
    (hf : ∀ i ∈ Finset.Icc 1 H, 0 ≤ f i)
    (hb : x^2 ≤ 1/(4*H:ℝ) + (∑ i ∈ Finset.Icc 1 H, f i) / (4*H)) :
    x^(2^(s+1)) ≤ 1/(2*H:ℝ) + (∑ i ∈ Finset.Icc 1 H, f i^(2^s)) / (2*H) := by
  let I := insert 0 (Finset.Icc 1 H)
  let g (i : ℕ) : ℝ := if i = 0 then 1 else f i
  have hz : 0 ∉ Finset.Icc 1 H := by simp
  have hH : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hc : (I.card:ℝ) ≤ 2*H := by
    unfold I
    rw [Finset.card_insert_of_notMem hz, Nat.card_Icc]
    exact_mod_cast (show H+1-1+1 ≤ 2*H by omega)
  have hg : ∀ i ∈ I, 0 ≤ g i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · simp [g, h]
    · have hi0 : i ≠ 0 := by rintro rfl; exact hz h
      simpa only [g, ite_eq_right hi0] using hf i h
  have hsum (r : ℕ) :
      (∑ i ∈ I, g i^r) = 1 + ∑ i ∈ Finset.Icc 1 H, f i^r := by
    unfold I
    rw [Finset.sum_insert hz, show g 0 = 1 by simp [g], one_pow]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hi0 : i ≠ 0 := by rintro rfl; exact hz hi
    rw [show g i = f i from ite_eq_right hi0]
  have hbase : x^2 ≤ (∑ i ∈ I, g i)/(2*H) := by
    have hs := hsum 1
    simp only [pow_one] at hs
    rw [← add_div, ← hs] at hb
    exact hb.trans (div_le_div_of_nonneg_left (Finset.sum_nonneg hg)
      (by positivity) (by linarith))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2^s = n+1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  rw [pow_succ' (2:ℕ) s, pow_mul, ← add_div, ← hsum, hn]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) hbase _).trans
    (vd_mean_pow hg (by positivity) hc n)

end PF

-- VDNorm
namespace PF

private theorem vd_prod_bound (A : Finset ℕ) (S : Roots) (x : ℕ) :
    |fieldProd A S x| ≤ 1 := by
  simp [fieldProd, Finset.abs_prod, loc_abs]

private theorem vd_prod_per (A : Finset ℕ) (S : Roots) (x : ℕ) :
    fieldProd A S (x + modP A) = fieldProd A S x := by
  refine Finset.prod_congr rfl fun p hp => loc_period p x (modP A) (S p) ?_
  exact Finset.dvd_prod_of_mem (fun p => p) hp

private theorem vd_prod_union {A B : Finset ℕ} (ha : Disjoint A B) (S : Roots) (x : ℕ) :
    fieldProd (A ∪ B) S x = fieldProd A S x * fieldProd B S x :=
  Finset.prod_union ha

private theorem vd_prod_diff (B : Finset ℕ) (S : Roots) (h x : ℕ) :
    fieldProd B (diffRoots S h) x = fieldProd B S x * fieldProd B S (x+h) := by
  simp only [fieldProd, loc_diff, Finset.prod_mul_distrib]

private theorem vd_div {H X y t : ℝ} (hH : 0 < H) (hX : 0 < X)
    (h : y^2 ≤ 12*X^2/H + 12*X/H*t) :
    (|y|/(48*X))^2 ≤ 1/(4*H) + (t/(48*X))/(4*H) := by
  rw [div_pow, sq_abs]
  apply (div_le_iff₀ (by positivity)).mpr
  apply h.trans
  field_simp
  linarith only [hX]

/-- Normalize one difference step before applying the power mean inequality.
The bound on the right can be iterated with the remaining factors. -/
theorem vd_norm (X H l r s : ℕ) (hx : 1 ≤ X) (hh : 1 ≤ H) (hr : r ≤ 2*X)
    (S : Roots) (A B : Finset ℕ) (ha : Disjoint A B) (hc : H * modP A ≤ X) :
    scale X l r (fieldProd (A ∪ B) S) ^ (2^(s+1) : ℕ) ≤
      1/(2*H:ℝ) + (∑ h ∈ Finset.Icc 1 H,
        scale X l (r-modP A*h) (fieldProd B (diffRoots S (modP A*h))) ^ (2^s : ℕ)) /
          (2*H) := by
  apply vd_power H s hh
  · unfold scale
    positivity
  · intro i _
    unfold scale
    positivity
  · simp only [scale, vd_prod_union ha, vd_prod_diff]
    rw [← Finset.sum_div]
    exact vd_div (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hx)
      (vd_step X H (modP A) l r hx hh hc hr (fieldProd A S) (fieldProd B S)
        (vd_prod_bound A S) (vd_prod_bound B S) (vd_prod_per A S))

end PF

-- VDInitial
noncomputable section
open scoped Classical
namespace PF

private theorem vd_local_initial (we : LocalBound) (D p : ℕ)
    (hp : p.Prime) (h2 : 2 < p) (S : Roots) (hs : (S p).card ≤ D) :
    |∑ x ∈ Finset.range p, loc p (S p) x| ≤ (p:ℝ) * penalty S 0 D p := by
  by_cases h : (S p).Nonempty
  · have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    rw [penalty, ite_eq_left h, Nat.cast_zero, zero_div, zero_add]
    calc
      _ ≤ 14 * (S p).card * Real.sqrt p := we p hp h2 (S p) h
      _ ≤ 14 * D * Real.sqrt p := by gcongr
      _ = (p:ℝ) * (14 * D / Real.sqrt p) := by
        rw [← mul_div_assoc, eq_div_iff (Real.sqrt_pos.mpr hp').ne', mul_assoc, ← sq,
          Real.sq_sqrt hp'.le, mul_comm]
  · simp [loc, penalty, Finset.not_nonempty_iff_eq_empty.mp h]

private theorem vd_complete_initial (we : LocalBound) (D : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) (S : Roots) (hs : ∀ p ∈ P, (S p).card ≤ D) :
    |∑ x ∈ Finset.range (modP P), fieldProd P S x| ≤
      (modP P:ℝ) * ∏ p ∈ P, penalty S 0 D p := by
  have hc := crt_sum P (fun p h => (hp p h).1) (fun p => loc p (S p))
    (fun p _ x => loc_period p x p (S p) (dvd_refl _))
  unfold fieldProd
  rw [hc, Finset.abs_prod, modP, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p h =>
    vd_local_initial we D p (hp p h).1 (hp p h).2 S (hs p h)

/-- In an initial interval, the final incomplete period costs at most the period length. -/
private theorem vd_prefix_initial {M : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hm : 0 < M) (hf : ∀ x, |f x| = 1) (hp : Function.Periodic f M)
    (hb : 0 ≤ B) (hc : |∑ x ∈ Finset.range M, f x| ≤ (M:ℝ)*B) (n : ℕ) :
    |∑ x ∈ Finset.range n, f x| ≤ (n:ℝ)*B + M := by
  have hs := Finset.sum_range_add f (M*(n/M)) (n % M)
  rw [Nat.div_add_mod, sum_period_mul hp] at hs
  rw [hs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]
    calc
      _ ≤ (↑(n/M):ℝ) * (M*B) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (↑(M*(n/M)):ℝ) * B := by rw [Nat.cast_mul, mul_comm (M:ℝ) (↑(n/M):ℝ), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_div_le _ _)) hb
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Nat.mod_lt n hm).le

private theorem vd_interval_initial {M : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hm : 0 < M) (hf : ∀ x, |f x| = 1) (hp : Function.Periodic f M)
    (hb : 0 ≤ B) (hc : |∑ x ∈ Finset.range M, f x| ≤ (M:ℝ)*B)
    (X H l r : ℕ) (hx : 1 ≤ X) (hr : r ≤ 2*X) :
    scale X l r f ≤ 1 / (H:ℝ) + (M:ℝ) / X + B := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  rw [scale, div_le_iff₀ (by positivity)]
  by_cases hl : l ≤ r
  · rw [Finset.sum_Ico_eq_sub f hl]
    refine (abs_sub _ _).trans ((add_le_add (vd_prefix_initial hm hf hp hb hc r)
      (vd_prefix_initial hm hf hp hb hc l)).trans ?_)
    have hr' : (r:ℝ) ≤ 2*X := by exact_mod_cast hr
    have hl' : (l:ℝ) ≤ 2*X := (Nat.cast_le.mpr hl).trans hr'
    have he : (M:ℝ) / X * (48 * X) = 48*M := by field_simp
    rw [add_mul, add_mul, he]
    linarith only [mul_le_mul_of_nonneg_right hr' hb, mul_le_mul_of_nonneg_right hl' hb,
      mul_nonneg hx'.le hb, Nat.cast_nonneg (α := ℝ) M,
      show 0 ≤ 1 / (H:ℝ) * (48 * X) by positivity]
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hl), Finset.sum_empty, abs_zero]
    positivity

theorem vd_initial (we : LocalBound) (X H D l r : ℕ) (hx : 1 ≤ X) (hr : r ≤ 2*X)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) (S : Roots)
    (hs : ∀ p ∈ P, (S p).card ≤ D) :
    scale X l r (fieldProd P S) ≤ Envelope X H P 0 D S := by
  refine vd_interval_initial ?_ ?_ ?_ ?_ (vd_complete_initial we D P hp S hs) X H l r hx hr
  · unfold modP
    exact Finset.prod_pos fun p h => (hp p h).1.pos
  · intro x
    simp [fieldProd, Finset.abs_prod, loc_abs]
  · intro x
    unfold fieldProd
    exact Finset.prod_congr rfl fun p h =>
      loc_period p x (modP P) (S p) (Finset.dvd_prod_of_mem (fun p => p) h)
  · refine Finset.prod_nonneg fun p _ => ?_
    unfold penalty
    split <;> positivity

end PF
end

-- VDMean
noncomputable section
open scoped Classical
namespace PF

/-- One exceptional residue, charged only for nonempty local root sets. -/
private def vmCharge (S : Roots) (s D p x : ℕ) : ℝ :=
  if (S p).Nonempty then
    (s:ℝ)/p + 14 * D / Real.sqrt p + if p ∣ x then 1 else 0
  else 1

private theorem vm_period (S : Roots) (s D p x : ℕ) :
    vmCharge S s D p (x+p) = vmCharge S s D p x := by
  simp only [vmCharge, Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]

private theorem vm_average (S : Roots) (s D p : ℕ) (hp : p.Prime) :
    (∑ x ∈ Finset.range p, vmCharge S s D p x) / (p:ℝ) = penalty S (s+1) D p := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hn : (S p).Nonempty
  · have hs : (∑ x ∈ Finset.range p, (if p ∣ x then (1:ℝ) else 0)) = 1 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)]
      · simp
      · intro x hx hx0
        have hd : ¬ p ∣ x := fun h =>
          (Nat.not_le_of_lt (Finset.mem_range.mp hx)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h)
        exact ite_eq_right hd
    simp only [vmCharge, penalty, ite_eq_left hn, Finset.sum_add_distrib, hs, Finset.sum_const,
      nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
    rw [← mul_add, add_div, mul_div_cancel_left₀ _ hp0, add_div]
    ring
  · simp only [vmCharge, penalty, ite_eq_right hn, Finset.sum_const, nsmul_eq_mul,
      Finset.card_range, mul_one, div_self hp0]

private theorem vm_bound (S : Roots) (s D p q x : ℕ) (hp : p.Prime) (hq : ¬ p ∣ q)
    (small : (S p).card < p) :
    penalty (diffRoots S (q*x)) s D p ≤ vmCharge S s D p x := by
  by_cases hn : (S p).Nonempty
  · rw [vmCharge, ite_eq_left hn, penalty]
    by_cases hd : p ∣ x
    · rw [ite_eq_left hd]
      split
      · exact le_add_of_nonneg_right zero_le_one
      · exact le_add_of_nonneg_left (by positivity)
    · have h := roots_valid p (q*x) hp S hn small (fun h => (hp.dvd_mul.mp h).elim hq hd)
      rw [ite_eq_left h, ite_eq_right hd, add_zero]
  · simp [vmCharge, penalty, diffRoots, Finset.not_nonempty_iff_eq_empty.mp hn]

theorem vd_mean (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (H s D q : ℕ)
    (hh : 1 ≤ H) (hd : modP P ∣ H) (hq : ∀ p ∈ P, ¬p ∣ q)
    (S : Roots) (small : ∀ p ∈ P, (S p).card < p) :
    (∑ h ∈ Finset.Icc 1 H, ∏ p ∈ P, penalty (diffRoots S (q*h)) s D p) / (H:ℝ) ≤
      ∏ p ∈ P, penalty S (s+1) D p := by
  calc
    _ ≤ (∑ h ∈ Finset.Icc 1 H, ∏ p ∈ P, vmCharge S s D p h) / (H:ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) (by positivity)
      exact Finset.prod_le_prod₀ (fun _ _ => by unfold penalty; split <;> positivity)
        fun p hP => vm_bound S s D p q h (hp p hP) (hq p hP) (small p hP)
    _ = _ := by
      rw [crt_multiple P hp H hh hd (vmCharge S s D) (fun p _ => vm_period S s D p)]
      exact Finset.prod_congr rfl fun p hP => vm_average S s D p (hp p hP)

end PF
end

-- VDIteration
namespace PF

theorem blocks_sub {X H s : ℕ} {P T : Finset ℕ} (hb : Blocks X H P s T) : P ⊆ T := by
  induction s generalizing T with
  | zero => rw [Blocks] at hb; exact hb.ge
  | succ s ih =>
    rw [Blocks] at hb
    obtain ⟨A,B,_,rfl,_,hb⟩ := hb
    exact (ih hb).trans Finset.subset_union_right

private theorem vd_env_mean (X H s D q : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hh : 1 ≤ H) (hd : modP P ∣ H) (hq : ∀ p ∈ P, ¬p ∣ q)
    (S : Roots) (small : ∀ p ∈ P, (S p).card < p) :
    1/(2*H:ℝ) + (∑ h ∈ Finset.Icc 1 H, Envelope X H P s D (diffRoots S (q*h))) / (2*H)
      ≤ Envelope X H P (s+1) D S := by
  have hH : (0:ℝ) < H := Nat.cast_pos.mpr hh
  have hm := vd_mean P hp H s D q hh hd hq S small
  have hpos : 0 ≤ ∏ p ∈ P, penalty S (s+1) D p :=
    Finset.prod_nonneg fun _ _ => by unfold penalty; split <;> positivity
  simp only [Envelope, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]
  rw [show (2*(H:ℝ)) = (H:ℝ)*2 by ring]
  simp only [← div_div] 
  rw [add_div (_+_) (∑ _x ∈ _, _), add_div ((H:ℝ) * _) ((H:ℝ) * _), mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hH.ne']
  have hrest : 0 ≤ (modP P:ℝ) / X := by positivity
  linarith only [hrest,hm,hpos]

private theorem vd_prime_disjoint {A B : Finset ℕ} (ha : Disjoint A B)
    (hp : ∀ p ∈ A ∪ B, Nat.Prime p ∧ 2 < p) {p : ℕ} (hb : p ∈ B) : ¬p ∣ modP A := by
  intro hh
  have pp := (hp p (Finset.mem_union_right _ hb)).1
  obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff (fun z => z)).mp hh
  have he := (Nat.prime_dvd_prime_iff_eq pp (hp q (Finset.mem_union_left _ hq)).1).mp hpq
  exact Finset.disjoint_left.mp ha hq (he ▸ hb)

theorem vd_iterate (we : LocalBound) (X H : ℕ) (P : Finset ℕ) (hx : 1 ≤ X)
    (hh : 1 ≤ H) (hd : modP P ∣ H) (s : ℕ) (T : Finset ℕ) (hb : Blocks X H P s T)
    (hp : ∀ p ∈ T, p.Prime ∧ 2 < p) (l r D : ℕ) (hr : r ≤ 2*X) (S : Roots)
    (hs : ∀ p ∈ T, (S p).card ≤ D) (small : ∀ p ∈ P, D*2^s < p) :
    scale X l r (fieldProd T S) ^ (2^s : ℕ) ≤ Envelope X H P s (D*2^s) S := by
  induction s generalizing T r D S with
  | zero =>
    rw [Blocks] at hb
    subst T
    rw [pow_zero, pow_one, mul_one]
    exact vd_initial we X H D l r hx hr P hp S hs
  | succ s ih =>
    rw [Blocks] at hb
    obtain ⟨A,B,ha,rfl,hc,hb⟩ := hb
    have sub := blocks_sub hb
    have sub' := sub.trans (Finset.subset_union_right (s₁ := A))
    have he : 2*D*2^s = D*2^(s+1) := by rw [pow_succ]; ring
    refine (vd_norm X H l r s hx hh hr S A B ha hc).trans ?_
    refine le_trans ?_ (vd_env_mean X H s (D*2^(s+1)) (modP A) P
      (fun p h => (hp p (sub' h)).1) hh hd (fun _ h => vd_prime_disjoint ha hp (sub h))
      S (fun p h => lt_of_le_of_lt ((hs p (sub' h)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))) (small p h)))
    refine add_le_add le_rfl (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun h _ => ?_) (by positivity))
    rw [← he]
    exact ih B hb (fun p h' => hp p (Finset.mem_union_right A h')) _
      (2*D) ((Nat.sub_le _ _).trans hr) _ (fun p h' =>
        (roots_card S p _).trans (Nat.mul_le_mul_left 2 (hs p (Finset.mem_union_right A h'))))
      (by simpa only [he] using small)
end PF
