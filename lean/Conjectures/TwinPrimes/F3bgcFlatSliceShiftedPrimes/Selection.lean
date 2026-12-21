import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Double

/-
SPDX-License-Identifier: Apache-2.0
Squarefree products and their densities. Sets of irreducibles
serve as indices both in the sieve and in the Fourier estimate.
-/
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree
open FqtBezoutUnitsAndProgressionAvgAux (irreducible_natDegree_pos)

abbrev Factors := Finset R

def Primes (S : Factors) := ∀ p ∈ S, Irreducible p ∧ p.Monic
def fac (F : R) : Factors := (normalizedFactors F).toFinset
def rad (S : Factors) : R := ∏ p ∈ S, p
def len (S : Factors) : ℕ := ∑ p ∈ S, p.natDegree
def mass (S : Factors) := ((3:ℝ)^len S)⁻¹
def sign (S : Factors) := (-1:ℝ)^S.card

variable {F p q : R} {S T U A B : Factors} {n z j m : ℕ}

theorem Primes.sub (h : Primes S) (ht : T ⊆ S) : Primes T := fun _ hp => h _ (ht hp)

theorem Primes.union (h : Primes S) (h' : Primes T) : Primes (S ∪ T) :=
  fun p hp => (mem_union.mp hp).elim (h p) (h' p)

theorem fac_mem (h : F ≠ 0) :
    p ∈ fac F ↔ Irreducible p ∧ p.Monic ∧ p ∣ F := by
  rw [fac,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff h]

theorem fac_primes (h : F ≠ 0) : Primes (fac F) := fun _ hp =>
  ⟨((fac_mem h).mp hp).1,((fac_mem h).mp hp).2.1⟩

theorem Primes.mon (h : Primes S) : (rad S).Monic :=
  monic_prod_of_monic _ _ fun _ hp => (h _ hp).2

theorem Primes.deg (h : Primes S) : (rad S).natDegree = len S :=
  natDegree_prod_of_monic _ _ fun _ hp => (h _ hp).2

theorem Primes.norm (h : Primes S) : normalizedFactors (rad S) = S.val := by
  rw [rad,prod_eq_multiset_prod,Multiset.map_id',normalizedFactors_prod_eq _
    (fun _ hp => (h _ hp).1)]
  exact (Multiset.map_congr (g := fun x => x) rfl (fun _ hp => (h _ hp).2.normalize_eq_self)).trans
    (Multiset.map_id' _)

theorem Primes.inv (h : Primes S) : fac (rad S) = S := by
  rw [fac,h.norm,val_toFinset]

theorem Primes.inj (h : Primes S) (h' : Primes T) (he : rad S = rad T) : S = T :=
  h.inv.symm.trans ((congrArg fac he).trans h'.inv)

theorem Primes.sf (h : Primes S) : Squarefree (rad S) := by
  rw [squarefree_iff_nodup_normalizedFactors h.mon.ne_zero,h.norm]
  exact S.nodup

theorem Primes.mem (h : Primes S) : rad S ∈ sfM (len S) :=
  sfMem.mpr ⟨mMem.mpr ⟨h.mon,h.deg⟩,h.sf⟩

theorem Primes.mu_eq (h : Primes S) : mu (rad S) = sign S := by
  rw [mu_sf,ite_eq_left h.sf,lam_fac h.mon,h.norm]
  rfl

theorem Primes.dvd (h : Primes S) (hF : F ≠ 0) : rad S ∣ F ↔ S ⊆ fac F := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors h.mon.ne_zero hF,h.norm,
    Multiset.le_iff_subset S.nodup,← Multiset.toFinset_subset,val_toFinset]
  rfl

theorem fac_inv (h : F.Monic) (hs : Squarefree F) : rad (fac F) = F := by
  rw [rad,prod_eq_multiset_prod,Multiset.map_id',fac,Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors h.ne_zero).mp hs),
    prod_normalizedFactors_eq h.ne_zero,h.normalize_eq_self]

theorem fac_len (h : F.Monic) (hs : Squarefree F) : len (fac F) = F.natDegree := by
  rw [← (fac_primes h.ne_zero).deg,fac_inv h hs]

theorem fac_mono (hF : F ≠ 0) (hd : p ∣ F) : fac p ⊆ fac F := by
  intro q hq
  obtain ⟨hi,hm,h⟩ := (fac_mem (ne_zero_of_dvd_ne_zero hF hd)).mp hq
  exact (fac_mem hF).mpr ⟨hi,hm,h.trans hd⟩

theorem divs_fac (h : F.Monic) (hs : Squarefree F) :
    divs F = (fac F).powerset.image rad := by
  ext d
  rw [div_mem h.ne_zero,mem_image]
  constructor
  · rintro ⟨hd,hdiv⟩
    exact ⟨fac d,mem_powerset.mpr (fac_mono h.ne_zero hdiv),fac_inv hd (hs.squarefree_of_dvd hdiv)⟩
  · rintro ⟨s,ht,rfl⟩
    have ht' := (fac_primes h.ne_zero).sub (mem_powerset.mp ht)
    exact ⟨ht'.mon,(ht'.dvd h.ne_zero).mpr (mem_powerset.mp ht)⟩

theorem sum_divs_fac (h : F.Monic) (hs : Squarefree F) (f : R → ℝ) :
    ∑ d ∈ divs F, f d = ∑ s ∈ (fac F).powerset, f (rad s) := by
  rw [divs_fac h hs]
  exact sum_image (fun _ ht _ ht' => ((fac_primes h.ne_zero).sub (mem_powerset.mp ht)).inj
    ((fac_primes h.ne_zero).sub (mem_powerset.mp ht')))

theorem len_mono (h : S ⊆ T) : len S ≤ len T :=
  sum_le_sum_of_subset h

theorem len_single (h : p ∈ S) : p.natDegree ≤ len S :=
  single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) h

theorem len_union (h : Disjoint S T) : len (S ∪ T) = len S + len T :=
  sum_union h

theorem len_le (S T : Factors) : len (S ∪ T) ≤ len S + len T :=
  Nat.le.intro (sum_union_inter (s₁ := S) (s₂ := T) (f := natDegree))

theorem len_insert (h : p ∉ S) : len (insert p S) = p.natDegree+len S := sum_insert h

theorem len_empty : len ∅ = 0 := sum_empty

theorem Primes.size (h : Primes S) : S.card ≤ len S := by
  simpa [len] using sum_le_sum (f := fun _ => (1:ℕ)) (g := natDegree)
    (fun p hp => irreducible_natDegree_pos (h p hp).1)

theorem sign_disj (h : Disjoint S T) : sign (S ∪ T) = sign S * sign T := by
  rw [sign,card_union_of_disjoint h,pow_add]; rfl

theorem sign_abs (S : Factors) : |sign S| = 1 := by simp [sign,abs_pow]

theorem mass_pos (S : Factors) : 0 < mass S := by unfold mass; positivity

theorem mass_le (S : Factors) : mass S ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem mass_empty : mass ∅ = 1 := by rw [mass,len_empty,pow_zero,inv_one]

theorem mass_disj (h : Disjoint S T) : mass (S ∪ T) = mass S * mass T := by
  rw [mass,len_union h,pow_add,mul_inv]; rfl

def atom (p : R) := ((3:ℝ)^p.natDegree)⁻¹

theorem atom_pos (p : R) : 0 < atom p := by unfold atom; positivity

theorem mass_prod (S : Factors) : mass S = ∏ p ∈ S, atom p := by
  unfold mass atom len
  rw [prod_inv_distrib,prod_pow_eq_pow_sum]

def basis (z : ℕ) := (range (z+1)).biUnion fun j => primeSet (M j)

theorem basis_mem : p ∈ basis z ↔ Irreducible p ∧ p.Monic ∧ p.natDegree ≤ z := by
  rw [basis,mem_biUnion]
  constructor
  · rintro ⟨j,hj,hp⟩
    obtain ⟨hm,hi⟩ := mem_filter.mp hp
    exact ⟨hi,(mMem.mp hm).1,(mMem.mp hm).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))⟩
  · rintro ⟨hi,hm,hd⟩
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le hd),mem_filter.mpr ⟨mMem.mpr ⟨hm,rfl⟩,hi⟩⟩

theorem basis_primes (z : ℕ) : Primes (basis z) := fun _ hp =>
  ⟨(basis_mem.mp hp).1,(basis_mem.mp hp).2.1⟩

theorem Primes.basis_sub (h : Primes S) (hd : len S ≤ z) : S ⊆ basis z :=
  fun _ hp => basis_mem.mpr ⟨(h _ hp).1,(h _ hp).2,(len_single hp).trans hd⟩

def shortSet (z : ℕ) (A : Factors) := A.powerset.filter fun s => len s ≤ z

theorem short_mem : S ∈ shortSet z A ↔ S ⊆ A ∧ len S ≤ z := by
  rw [shortSet,mem_filter,mem_powerset]

theorem short_empty (z : ℕ) (A : Factors) : ∅ ∈ shortSet z A :=
  short_mem.mpr ⟨empty_subset _,by rw [len_empty]; exact Nat.zero_le _⟩

theorem short_card (h : Primes A) (z : ℕ) : (shortSet z A).card ≤ 3^(z+1) := by
  refine packRange rad ?_ (vCard _).le ?_
  · intro S hS
    obtain ⟨hs,hd⟩ := short_mem.mp hS
    exact vOfLe ((h.sub hs).deg.le.trans hd)
  · exact fun _ hs _ ht => (h.sub (short_mem.mp hs).1).inj (h.sub (short_mem.mp ht).1)

theorem powerset_card (h : Primes S) (hd : len S ≤ z) : S.powerset.card ≤ 3^z := by
  rw [card_powerset]
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (nPow (h.size.trans hd))

theorem sum_inject {X Y : Type} [DecidableEq Y] {s : Finset X} {t : Finset Y}
    {f : X → ℝ} {g : Y → ℝ} (e : X → Y)
    (hm : ∀ x ∈ s, e x ∈ t) (hi : ∀ x ∈ s, ∀ y ∈ s, e x = e y → x = y)
    (hf : ∀ x ∈ s, f x ≤ g (e x)) (hg : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y :=
  sum_le_sum_of_injOn e (fun _ hx _ hy => hi _ hx _ hy) (image_subset_iff.mpr hm) hf (fun y h _ => hg y h)

def smallM (z : ℕ) := Wave152A.MDle (F := ZMod 3) z

theorem small_mem : F ∈ smallM z ↔ F.Monic ∧ F.natDegree ≤ z :=
  Wave152A.mem_MDle

theorem small_sum (z : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ smallM z, f p.natDegree = ∑ j ∈ range (z+1), (3:ℝ)^j*f j := by
  have hm : ∀ p ∈ smallM z, p.natDegree ∈ range (z+1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (small_mem.mp hp).2)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  have he : ((smallM z).filter fun p => p.natDegree = j) = M j := by
    ext p
    rw [mem_filter,small_mem,mMem]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hj))⟩,h.2⟩⟩
  rw [he,sum_congr rfl (fun p hp => congrArg f (mMem.mp hp).2),sum_const,nsmul_eq_mul,mCard,
    Nat.cast_pow,Nat.cast_ofNat]

theorem geom_third (m : ℕ) : ∑ j ∈ range m, (3:ℝ)⁻¹^j ≤ 2 := by
  have h := geom_sum_mul (3:ℝ)⁻¹ m
  linarith [show (0:ℝ) ≤ (3:ℝ)⁻¹^m by positivity]

theorem small_total (z : ℕ) : ∑ p ∈ smallM z, atom p = (z:ℝ)+1 := by
  rw [show (∑ p ∈ smallM z, atom p) = _ from small_sum z (fun j => ((3:ℝ)^j)⁻¹)]
  simp

theorem small_sq (z : ℕ) : ∑ p ∈ smallM z, (atom p)^2 ≤ 2 := by
  unfold atom
  rw [small_sum z (fun j => (((3:ℝ)^j)⁻¹)^2)]
  refine le_trans (sum_le_sum fun j _ => ?_) (geom_third (z+1))
  rw [inv_pow]
  exact le_of_eq (by field_simp; rw [← mul_pow]; norm_num)

def gain (z : ℕ) (A : Factors) : ℝ := ∑ s ∈ shortSet z A, mass s
def loss (S : Factors) : ℝ := ∏ p ∈ S, (1+atom p)

theorem gain_one (z : ℕ) (A : Factors) : 1 ≤ gain z A :=
  mass_empty.ge.trans (single_le_sum (f := mass) (fun _ _ => (mass_pos _).le) (short_empty z A))

theorem gain_pos (z : ℕ) (A : Factors) : 0 < gain z A := one_pos.trans_le (gain_one ..)

theorem loss_empty : loss ∅ = 1 := prod_empty

theorem loss_expand (S : Factors) : loss S = ∑ s ∈ S.powerset, mass s := by
  rw [loss,prod_one_add]
  exact sum_congr rfl fun _ _ => (mass_prod _).symm

theorem loss_pos (S : Factors) : 0 < loss S :=
  prod_pos fun _ _ => add_pos one_pos (atom_pos _)

theorem squared_cover (hp : p ∈ smallM z) :
    ∃ t ∈ smallM z ×ˢ shortSet z (basis z), p = t.1^2*rad t.2 ∧ atom p = atom t.1^2*mass t.2 := by
  obtain ⟨hm,hd⟩ := small_mem.mp hp
  obtain ⟨s,v,hs,hv,he⟩ := square_part hm.ne_zero
  have hvm := (hs.pow 2).of_mul_monic_left (he ▸ hm : (s^2*v).Monic)
  have hdeg : p.natDegree = 2*s.natDegree+v.natDegree := by
    rw [he,natDegree_mul (pow_ne_zero _ hs.ne_zero) hvm.ne_zero,natDegree_pow]
  have hh : len (fac v) ≤ z := (fac_len hvm hv).le.trans (by omega)
  refine ⟨(s,fac v),mem_product.mpr ⟨small_mem.mpr ⟨hs,by dsimp only; omega⟩,
    short_mem.mpr ⟨(fac_primes hvm.ne_zero).basis_sub hh,hh⟩⟩,?_,?_⟩
  · dsimp only
    rw [fac_inv hvm hv,he]
  · dsimp only
    rw [atom,atom,mass,fac_len hvm hv,hdeg,pow_add,mul_inv,
      mul_comm 2,pow_mul,inv_pow]

theorem gain_all (z : ℕ) : (z:ℝ)+1 ≤ 2*gain z (basis z) := by
  choose! f hm he ha using (fun p (hp : p ∈ smallM z) => squared_cover hp)
  rw [← small_total z]
  have h : ∑ p ∈ smallM z, atom p ≤
      ∑ t ∈ smallM z ×ˢ shortSet z (basis z), atom t.1^2*mass t.2 :=
    sum_inject f hm (fun p hp q hq hh => (he _ hp).trans (by rw [hh,← he _ hq]))
      (fun _ hp => (ha _ hp).le) (fun _ _ => mul_nonneg (sq_nonneg _) (mass_pos _).le)
  rw [sum_product] at h
  simp only [← mul_sum,← sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (small_sq z) (gain_pos ..).le)

theorem gain_lower (z : ℕ) (S : Factors) :
    (z:ℝ) ≤ 2 * (gain z (basis z \ S) * loss S) := by
  refine (show (z:ℝ) ≤ z+1 by linarith).trans ((gain_all z).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  unfold gain
  rw [loss_expand,sum_mul_sum,← sum_product']
  refine sum_inject (fun s => (s \ S,s ∩ S)) ?_ ?_ ?_
    (fun _ _ => (mul_pos (mass_pos _) (mass_pos _)).le)
  · intro s hs
    obtain ⟨h₁,h₂⟩ := short_mem.mp hs
    exact mem_product.mpr ⟨short_mem.mpr ⟨sdiff_subset_sdiff h₁ Subset.rfl,
      (len_mono sdiff_subset).trans h₂⟩,mem_powerset.mpr inter_subset_right⟩
  · intro a _ b _ he
    exact (sdiff_union_inter a S).symm.trans
      ((congrArg (fun p : Factors × Factors => p.1 ∪ p.2) he).trans (sdiff_union_inter b S))
  · exact fun s _ => ((congrArg mass (sdiff_union_inter s S)).symm.trans
      (mass_disj (disjoint_sdiff_inter s S))).le

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
A finite upper sieve. Centering the local divisibility indicators
makes its quadratic form diagonal in the independent model.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {S T U A B I J : Factors} {z m j n : ℕ} {X : Finset R} {P p : R} {N E : ℝ}

def sel (S : Factors) := sign S * (3:ℝ)^len S
def kernel (S T : Factors) := sel S * sel T * mass (S ∪ T)
def quad (I J : Factors) := ∑ s ∈ I.powerset, ∑ t ∈ J.powerset, kernel s t

theorem kernel_comm (S T : Factors) : kernel S T = kernel T S := by
  rw [kernel,kernel,mul_comm (sel S),union_comm]

theorem kernel_eq (S T : Factors) :
    kernel S T = sign S * (sign T * (3:ℝ)^len (T ∩ S)) := by
  have he : len (S ∪ T)+len (T ∩ S) = len S+len T := by
    rw [inter_comm]
    exact sum_union_inter
  have hp := congrArg (fun j => (3:ℝ)^j) he
  rw [pow_add,pow_add] at hp
  unfold kernel sel mass
  calc
    _ = sign S * sign T * (3^len S*3^len T) * ((3:ℝ)^len (S ∪ T))⁻¹ := by ring
    _ = _ := by rw [← hp]; field_simp

def localSel (S : Factors) (p : R) : ℝ := -(if p ∈ S then 3^p.natDegree else 1)

theorem localSel_prod (S T : Factors) :
    ∏ p ∈ T, localSel S p = sign T * (3:ℝ)^len (T ∩ S) := by
  have he : (T.filter fun p => p ∈ S) = T ∩ S := by ext; simp
  unfold localSel sign len
  rw [prod_neg,← prod_filter,he,prod_pow_eq_pow_sum]

theorem kernel_sum (S J : Factors) :
    ∑ t ∈ J.powerset, kernel S t = sign S * ∏ p ∈ J, (1+localSel S p) := by
  rw [prod_one_add,mul_sum]
  exact sum_congr rfl fun t _ => by rw [kernel_eq,localSel_prod]

theorem kernel_zero (h : ¬J ⊆ S) : ∑ t ∈ J.powerset, kernel S t = 0 := by
  obtain ⟨p,hp,hn⟩ := not_subset.mp h
  rw [kernel_sum,prod_eq_zero hp (by simp [localSel,hn]),mul_zero]

theorem quad_zero (h : ¬J ⊆ I) : quad I J = 0 :=
  sum_eq_zero fun _ hs => kernel_zero fun ht => h (ht.trans (mem_powerset.mp hs))

theorem quad_orth (I J : Factors) : quad I J ≤ if I = J then (3:ℝ)^len I else 0 := by
  split
  · rename_i he
    subst J
    unfold quad
    rw [sum_eq_single_of_mem I (mem_powerset.mpr Subset.rfl)
      (fun s hs hn => kernel_zero fun h => hn (Subset.antisymm (mem_powerset.mp hs) h)),kernel_sum]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,sign_abs,one_mul,abs_prod,len,← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    rw [localSel,ite_eq_left hp,abs_le]
    constructor <;> linarith [one_le_pow₀ (n := p.natDegree) (by norm_num : (1:ℝ) ≤ 3)]
  · rename_i he
    by_cases h : J ⊆ I
    · have hh : quad I J = quad J I := by
        unfold quad
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => kernel_comm .. 
      rw [hh,quad_zero (fun h' => he (Subset.antisymm h' h))]
    rw [quad_zero h]

def hits (X : Finset R) (B : Factors) := X.filter fun P => B ⊆ fac P
def event (X : Finset R) (B A : Factors) := (hits X B).filter fun P => Disjoint (fac P) A
def dev (X : Finset R) (N : ℝ) (B : Factors) := |((hits X B).card:ℝ) - N*mass B|

def Accurate (X : Finset R) (N E : ℝ) (B A : Factors) (z : ℕ) : Prop :=
  ∀ S ∈ shortSet (2*z) A, dev X N (B ∪ S) ≤ E

def centered (S : Factors) (P : R) : ℝ := if S ⊆ fac P then sel S else 0
def score (I : Factors) (P : R) := ∑ s ∈ I.powerset, centered s P
def test (z : ℕ) (A : Factors) (P : R) := ∑ I ∈ shortSet z A, mass I * score I P

theorem sel_empty : sel ∅ = 1 := by simp [sel,sign,len_empty]
theorem sel_abs (S : Factors) : |sel S| = (3:ℝ)^len S := by
  rw [sel,abs_mul,sign_abs,one_mul,abs_of_pos (by positivity)]

theorem score_one (h : Disjoint (fac P) I) : score I P = 1 := by
  rw [score,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset I))]
  · rw [centered,ite_eq_left (empty_subset _),sel_empty]
  intro s hs hn
  refine ite_eq_right (fun ht => hn ?_)
  exact eq_empty_iff_forall_notMem.mpr fun _ hp => disjoint_left.mp h (ht hp) (mem_powerset.mp hs hp)

theorem test_gain (h : Disjoint (fac P) A) : test z A P = gain z A := by
  refine sum_congr rfl fun I hI => ?_
  rw [score_one (h.mono_right (short_mem.mp hI).1),mul_one]

theorem sieve_majorant (X : Finset R) (B A : Factors) (z : ℕ) :
    ((event X B A).card:ℝ)*gain z A^2 ≤ ∑ P ∈ hits X B, test z A P^2 := by
  have h : ∑ P ∈ event X B A, test z A P^2 = ((event X B A).card:ℝ)*gain z A^2 := by
    have hf (P : R) (hp : P ∈ event X B A) : test z A P ^ 2 = gain z A ^ 2 := by
      rw [test_gain (mem_filter.mp hp).2]
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul]
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem centered_sum (X : Finset R) (B S T : Factors) :
    ∑ P ∈ hits X B, centered S P*centered T P =
      sel S * sel T * ((hits X (B ∪ (S ∪ T))).card:ℝ) := by
  have he : ((hits X B).filter fun P => S ⊆ fac P ∧ T ⊆ fac P) = hits X (B ∪ (S ∪ T)) := by
    ext P
    simp only [hits,mem_filter,union_subset_iff,and_assoc]
  rw [← he,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  exact sum_congr rfl fun P _ => by unfold centered; split_ifs <;> simp_all

theorem centered_bound (h : Accurate X N E B A z) (hd : Disjoint B A)
    (hs : S ∈ shortSet z A) (ht : T ∈ shortSet z A) (_he : 0 ≤ E) :
    ∑ P ∈ hits X B, centered S P*centered T P ≤
      N*mass B*kernel S T + 3^(2*z)*E := by
  obtain ⟨hs₁,hs₂⟩ := short_mem.mp hs
  obtain ⟨ht₁,ht₂⟩ := short_mem.mp ht
  have h₁ := union_subset hs₁ ht₁
  have h₂ := (len_le S T).trans ((Nat.add_le_add hs₂ ht₂).trans (by omega : z+z ≤ 2*z))
  have he' := h _ (short_mem.mpr ⟨h₁,h₂⟩)
  have hp : |sel S * sel T| ≤ (3:ℝ)^(2*z) := by
    rw [abs_mul,sel_abs,sel_abs,← pow_add]
    exact rPow (by omega)
  have hh := mul_le_mul hp he' (abs_nonneg _) (by positivity)
  rw [dev,← abs_mul,mass_disj (hd.mono_right h₁)] at hh
  rw [centered_sum,kernel]
  linarith only [(abs_le.mp hh).2]

theorem score_expand (X : Finset R) (B I J : Factors) :
    ∑ P ∈ hits X B, score I P*score J P =
      ∑ s ∈ I.powerset, ∑ t ∈ J.powerset, ∑ P ∈ hits X B, centered s P*centered t P := by
  unfold score
  simp only [sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem score_bound (h : Accurate X N E B A z) (hd : Disjoint B A) (ha : Primes A)
    (hi : I ∈ shortSet z A) (hj : J ∈ shortSet z A) (he : 0 ≤ E) :
    ∑ P ∈ hits X B, score I P*score J P ≤
      N*mass B*quad I J + (3:ℝ)^(4*z)*E := by
  obtain ⟨hi₁,hi₂⟩ := short_mem.mp hi
  obtain ⟨hj₁,hj₂⟩ := short_mem.mp hj
  rw [score_expand]
  have hf (s : Factors) (hs : s ∈ I.powerset) : s ∈ shortSet z A :=
    short_mem.mpr ⟨(mem_powerset.mp hs).trans hi₁,(len_mono (mem_powerset.mp hs)).trans hi₂⟩
  have hg (t : Factors) (ht : t ∈ J.powerset) : t ∈ shortSet z A :=
    short_mem.mpr ⟨(mem_powerset.mp ht).trans hj₁,(len_mono (mem_powerset.mp ht)).trans hj₂⟩
  refine (sum_le_sum fun s hs => sum_le_sum fun t ht => centered_bound h hd (hf s hs) (hg t ht) he).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hI := real_pow (powerset_card (ha.sub hi₁) hi₂)
  have hJ := real_pow (powerset_card (ha.sub hj₁) hj₂)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hJ (mul_le_mul_of_nonneg_right hI he)
    (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,show 2*z+z+z = 4*z by omega]

def pairMean (X : Finset R) (B I J : Factors) :=
  mass I * mass J * ∑ P ∈ hits X B, score I P*score J P

theorem mean_expand (X : Finset R) (B A : Factors) (z : ℕ) :
    ∑ P ∈ hits X B, test z A P^2 =
      ∑ I ∈ shortSet z A, ∑ J ∈ shortSet z A, pairMean X B I J := by
  simp only [test,pow_two,sum_mul_sum]
  simp only [pairMean,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mean_pair (h : Accurate X N E B A z) (hd : Disjoint B A) (ha : Primes A)
    (hi : I ∈ shortSet z A) (hj : J ∈ shortSet z A) (he : 0 ≤ E) (hn : 0 ≤ N) :
    pairMean X B I J ≤ (if I = J then N*mass B*mass I else 0) + 3^(4*z)*E := by
  have hi₀ := mass_pos I
  have hj₀ := mass_pos J
  have hb₀ := mass_pos B
  have h₁ := (score_bound h hd ha hi hj he).trans
    (add_le_add (mul_le_mul_of_nonneg_left (quad_orth I J) (by positivity)) le_rfl)
  refine (mul_le_mul_of_nonneg_left h₁ (mul_pos hi₀ hj₀).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_right hi₀.le (mass_le J)).trans (mass_le I)))
  split
  · rename_i heq
    subst J
    unfold mass
    exact le_of_eq (by field_simp)
  · simp

theorem sieve_second (h : Accurate X N E B A z) (hd : Disjoint B A) (ha : Primes A)
    (he : 0 ≤ E) (hn : 0 ≤ N) :
    ((event X B A).card:ℝ)*gain z A^2 ≤ N*mass B*gain z A + 3^(6*z+2)*E := by
  refine (sieve_majorant X B A z).trans ?_
  rw [mean_expand]
  refine (sum_le_sum fun I hi => sum_le_sum fun J hj => mean_pair h hd ha hi hj he hn).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · rw [gain,mul_sum]
    exact sum_le_sum fun I hi => by rw [sum_ite_eq,ite_eq_left hi]
  · have hc := real_pow (short_card ha z)
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,show z+1+(z+1)+4*z = 6*z+2 by omega]

theorem nat_exp (z : ℕ) : (z:ℝ) ≤ 3^z := by
  by_cases h : z = 0
  · simp [h]
  exact_mod_cast (Nat.le_mul_of_pos_right z (Nat.pos_of_ne_zero h)).trans (square_exp z)

theorem sieve_bound (h : Accurate X N E B (basis z \ S) z) (hd : Disjoint B (basis z \ S))
    (he : 0 ≤ E) (hn : 0 ≤ N) :
    (z:ℝ)*(event X B (basis z \ S)).card ≤
      2*loss S*N*mass B + 3^(7*z+2)*E := by
  have hb := sieve_second h hd ((basis_primes z).sub sdiff_subset) he hn
  let A := basis z \ S
  have hp : 0 < gain z A := gain_pos ..
  have hm := mass_pos B
  apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
  rw [mul_assoc,add_mul]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg z)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hh := mul_le_mul_of_nonneg_right (gain_lower z S) (show 0 ≤ N*mass B*gain z A by positivity)
    refine hh.trans (le_of_eq ?_)
    unfold A
    ring
  · have hh := mul_le_mul_of_nonneg_right (nat_exp z) (show 0 ≤ (3:ℝ)^(6*z+2)*E by positivity)
    refine hh.trans ?_
    rw [← mul_assoc,← pow_add,show z+(6*z+2) = 7*z+2 by omega]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (gain_one ..))

theorem hits_mult (h : Primes B) (hx : ∀ p ∈ X, p ≠ 0) : hits X B = mult X (rad B) := by
  ext p
  rw [hits,mult,mem_filter,mem_filter]
  exact and_congr_right fun hp => (h.dvd (hx p hp)).symm

theorem monic_mult (h : p.Monic) (hd : p.natDegree ≤ j) :
    (mult (M j) p).card = 3^(j-p.natDegree) := by
  have he : mult (M j) p = (M (j-p.natDegree)).image (p*·) := by
    ext q
    rw [mult,mem_filter,mem_image]
    constructor
    · intro hh
      exact ⟨_,mDiv hh.1 (mMem.mpr ⟨h,rfl⟩) hh.2,(mon_div (mMem.mp hh.1).1 h hh.2).2.1⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(show p.natDegree+(j-p.natDegree) = j from Nat.add_sub_of_le hd) ▸
        mMul (mMem.mpr ⟨h,rfl⟩) ha,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (mul_right_injective₀ h.ne_zero),mCard]

theorem accurate_monic (hj : 2*z ≤ j) : Accurate (M j) (3^j) 0 ∅ (basis z \ ∅) z := by
  intro S hs
  obtain ⟨h₁,h₂⟩ := short_mem.mp hs
  have h := (basis_primes z).sub (h₁.trans sdiff_subset)
  have hd := h₂.trans hj
  rw [dev,empty_union,hits_mult h (fun p hp => (mMem.mp hp).1.ne_zero),
    monic_mult h.mon (h.deg.le.trans hd),h.deg,Nat.cast_pow,Nat.cast_ofNat,mass,
    ← pow_sub₀ _ (by norm_num) hd,sub_self,abs_zero]

def rough (z j : ℕ) :=
  (basis j).powerset.filter fun D => len D = j ∧ Disjoint D (basis z)

theorem rough_mem : S ∈ rough z j ↔ Primes S ∧ len S = j ∧ Disjoint S (basis z) := by
  rw [rough,mem_filter,mem_powerset]
  exact ⟨fun h => ⟨(basis_primes j).sub h.1,h.2⟩,fun h => ⟨h.1.basis_sub h.2.1.le,h.2⟩⟩

theorem rough_bound (hj : 2*z ≤ j) :
    (z:ℝ)*((rough z j).card:ℝ) ≤ 2*3^j := by
  have h := sieve_bound (accurate_monic hj) (disjoint_empty_left _) le_rfl (by positivity)
  rw [loss_empty,mass_empty,mul_zero,add_zero,mul_one,mul_one,sdiff_empty] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg z)) h
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn rad ?_ ?_
  · intro D hD
    obtain ⟨hd,he,hz⟩ := rough_mem.mp hD
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mMem.mpr ⟨hd.mon,hd.deg.trans he⟩,
      empty_subset _⟩,by rw [hd.inv]; exact hz⟩
  · exact fun _ h₁ _ h₂ => (rough_mem.mp h₁).1.inj (rough_mem.mp h₂).1

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
The distribution error for each small-prime sieve. For fixed small
factors we recover the rough divisor from the combined modulus.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {S T U A B I J D Y : Factors} {z m j n t w H : ℕ} {P d : R}

structure Scale (n t w H : ℕ) : Prop where
  okn : ok n
  small : Small n t
  low : 10000000*t ≤ n
  high : n < 10000000*(t+1)
  wp : 1 ≤ w
  wt : w ≤ t
  hp : 1 ≤ H
  wl : w*H^12 ≤ n
  wh : n ≤ 2*(w*H^12)

theorem Scale.big (h : Scale n t w H) : 10 ≤ t := h.small.big

theorem Scale.nz (h : Scale n t w H) : 0 < n := h.small.pos

theorem Scale.poly (h : Scale n t w H) : n+1 ≤ 3^t := h.small.poly

theorem Scale.bound (h : Scale n t w H) : 6000000*t ≤ size n := by
  have := size_low n
  have := h.low
  omega

theorem Scale.amply (h : Scale n t w H) : Small n (1000*t) := by
  have hi : t ≤ 1000*t := by omega
  exact ⟨h.big.trans hi,h.nz,h.poly.trans (nPow hi),fun p hp hd =>
    (h.small.div p hp hd).trans (nPow hi)⟩

def window (n t j : ℕ) := n/3 ≤ j+15*t ∧ j ≤ n/3+5*t
def selSet (z t : ℕ) := shortSet (10*t) (basis (2*z))
def restSet (z : ℕ) (S : Factors) (j : ℕ) :=
  (rough z j).filter fun D => Disjoint S D

theorem rest_mem : D ∈ restSet z S j ↔
    (Primes D ∧ len D = j ∧ Disjoint D (basis z)) ∧ Disjoint S D := by
  rw [restSet,mem_filter,rough_mem]

theorem sel_primes (hs : S ∈ selSet z t) : Primes S :=
  (basis_primes _).sub (short_mem.mp hs).1

theorem rest_card (hj : 2*z ≤ j) (S : Factors) :
    (z:ℝ)*((restSet z S j).card:ℝ) ≤ 2*3^j :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le ..))
    (Nat.cast_nonneg z)).trans (rough_bound hj)

def residueError (n : ℕ) (d : R) :=
  |((residue (flat n) d 0).card:ℝ)-(3:ℝ)^(size n-d.natDegree)|

theorem dev_rad (h : Scale n t w H) (hs : Primes S) (hd : len S ≤ n/2) :
    dev (flat n) (3^size n) S = residueError n (rad S) := by
  have hi : len S ≤ size n := by
    have := size_low n
    have := h.low
    have := h.big
    omega
  rw [dev,hits_mult hs (fun _ hp => (mMem.mp (fMem.mp hp).1).1.ne_zero),
    mult_res,residueError,hs.deg,mass,← pow_sub₀ _ (by norm_num) hi]

theorem sum_error (h : Scale n t w H) (hj : j ≤ n/2) :
    ∑ d ∈ sfM j, residueError n d ≤ (3:ℝ)^(size n-10000*t) := by
  have hd : j+300*(1000*t) ≤ 2*(n/3) := by have := h.low; have := h.big; omega
  have he (d : R) (h : d ∈ sfM j) : residueError n d =
      |((residue (flat n) d 0).card:ℝ)-(3:ℝ)^(size n-j)| := by
    rw [residueError,(mMem.mp (sfMem.mp h).1).2]
  rw [sum_congr rfl he,show 10000*t = 10*(1000*t) by omega]
  exact unsigned h.okn h.amply hd (fun _ => 0)

theorem sum_devs (h : Scale n t w H) {T : Finset Factors}
    (F : Factors → Factors) (hf : ∀ D ∈ T, Primes (F D) ∧ len (F D) ≤ n/2)
    (hi : ∀ D ∈ T, ∀ E ∈ T, F D = F E → D = E) :
    ∑ D ∈ T, dev (flat n) (3^size n) (F D) ≤ (3:ℝ)^(size n-9999*t) := by
  have hm (D : Factors) (hd : D ∈ T) : len (F D) ∈ range (n/2+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hf _ hd).2)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_pow (j := size n-10000*t) ((card_range _).le.trans
    ((show n/2+1 ≤ n+1 by omega).trans h.poly)) ?_ (by have := h.bound; omega)
  intro j hj
  refine le_trans ?_ (sum_error h (Nat.le_of_lt_succ (mem_range.mp hj)))
  refine sum_inject (fun d => rad (F d)) ?_ ?_ ?_ (fun _ _ => abs_nonneg _)
  · intro d hd
    exact (mem_filter.mp hd).2 ▸ (hf _ (mem_filter.mp hd).1).1.mem
  · intro d hd e he hde
    have hd' := (mem_filter.mp hd).1
    have he' := (mem_filter.mp he).1
    exact hi _ hd' _ he' ((hf _ hd').1.inj (hf _ he').1 hde)
  · intro d hd
    exact (dev_rad h (hf _ (mem_filter.mp hd).1).1 (hf _ (mem_filter.mp hd).1).2).le

theorem recover_rest (hd : D ∈ restSet z S j) (hy : Y ⊆ basis z) :
    (S ∪ D ∪ Y) \ (S ∪ basis z) = D := by
  obtain ⟨⟨_,_,h₁⟩,h₂⟩ := rest_mem.mp hd
  ext p
  rw [mem_sdiff,mem_union,mem_union,mem_union]
  constructor
  · rintro ⟨(hp|hp)|hp,hn⟩
    · exact (hn (.inl hp)).elim
    · exact hp
    · exact (hn (.inr (hy hp))).elim
  intro hp
  exact ⟨.inl (.inr hp),fun h => h.elim (disjoint_left.mp h₂.symm hp)
    (disjoint_left.mp h₁ hp)⟩

theorem fixed_error (h : Scale n t w H) (hz : z ≤ t) (hs : S ∈ selSet z t) (hj : window n t j)
    (hy : Y ∈ shortSet (2*z) (basis z \ S)) :
    ∑ D ∈ restSet z S j, dev (flat n) (3^size n) (S ∪ D ∪ Y) ≤
      (3:ℝ)^(size n-9999*t) := by
  have hy' := (short_mem.mp hy).1.trans sdiff_subset
  refine sum_devs h (fun D => S ∪ D ∪ Y) ?_ ?_
  · intro D hd
    obtain ⟨⟨hp,hl,_⟩,_⟩ := rest_mem.mp hd
    refine ⟨((sel_primes hs).union hp).union ((basis_primes z).sub hy'),
      (len_le _ _).trans ((Nat.add_le_add (len_le _ _) (short_mem.mp hy).2).trans ?_)⟩
    have := h.low
    have := (short_mem.mp hs).2
    have := hj.2
    omega
  · intro D hd E he hh
    rw [← recover_rest hd hy',hh,recover_rest he hy']

def err (n z : ℕ) (S D : Factors) :=
  ∑ Y ∈ shortSet (2*z) (basis z \ S), dev (flat n) (3^size n) (S ∪ D ∪ Y)

theorem err_nn (n z : ℕ) (S D : Factors) : 0 ≤ err n z S D :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem total_error (h : Scale n t w H) (hz : z ≤ t) (hs : S ∈ selSet z t) (hj : window n t j) :
    ∑ D ∈ restSet z S j, err n z S D ≤ (3:ℝ)^(size n-9996*t) := by
  unfold err
  rw [sum_comm]
  exact sum_pow (short_card ((basis_primes z).sub sdiff_subset) (2*z))
    (fun _ hy => fixed_error h hz hs hj hy) (by have := h.bound; have := h.big; omega)

def possible (n z : ℕ) (S D : Factors) := event (flat n) (S ∪ D) (basis z \ S)

theorem possible_bound (hd : D ∈ restSet z S j) (n : ℕ) :
    (z:ℝ)*(possible n z S D).card ≤
      2*loss S*3^size n*(mass S*((3:ℝ)^j)⁻¹) + 3^(7*z+2)*err n z S D := by
  have he : Accurate (flat n) (3^size n) (err n z S D) (S ∪ D) (basis z \ S) z :=
    fun _ hy => single_le_sum (f := fun Y => dev (flat n) (3^size n) (S ∪ D ∪ Y))
      (fun _ _ => abs_nonneg _) hy
  obtain ⟨⟨_,hl,h₁⟩,h₂⟩ := rest_mem.mp hd
  have hh : Disjoint (S ∪ D) (basis z \ S) :=
    disjoint_union_left.mpr ⟨disjoint_sdiff,h₁.mono_right sdiff_subset⟩
  have ht := sieve_bound he hh (err_nn ..) (by positivity)
  rw [mass_disj h₂,show mass D = ((3:ℝ)^j)⁻¹ by rw [mass,hl]] at ht
  exact ht

theorem possible_total (h : Scale n t w H) (hz : z ≤ t) (hs : S ∈ selSet z t) (hj : window n t j) :
    (z:ℝ)^2 * ∑ D ∈ restSet z S j, ((possible n z S D).card:ℝ) ≤
      4*3^size n*(mass S*loss S) + (3:ℝ)^(size n-9900*t) := by
  have hj' : 2*z ≤ j := by have := h.low; have := hj.1; omega
  rw [pow_two,mul_assoc,mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun D hd => possible_bound hd n)
    (Nat.cast_nonneg z)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    have := mass_pos S
    have := loss_pos S
    refine (mul_le_mul_of_nonneg_right (rest_card hj' S) (by positivity)).trans ?_
    exact le_of_eq (by field_simp; ring)
  · have he := total_error h hz hs hj
    refine (mul_le_mul (nat_exp z) (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => err_nn ..)) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact rPow (by have := h.bound; have := h.big; omega)

def diff (W : ℕ → ℝ) (S : Factors) (j : ℕ) :=
  ∑ a ∈ S.powerset, sign a * W (j+len a)

def tilt (z : ℕ) (S : Factors) := Real.exp ((len S:ℝ)/z)
def density (z : ℕ) (S : Factors) := tilt z S*(mass S*loss S)
def normSum (n : ℕ) (W : ℕ → ℝ) (S : Factors) := ∑ j ∈ range (n+1), |diff W S j|
def budget (n t z : ℕ) (W : ℕ → ℝ) :=
  ∑ S ∈ selSet z t, density z S * normSum n W S

structure Localized (n w : ℕ) (W : ℕ → ℝ) : Prop where
  bounded : ∀ i, |W i| ≤ (n:ℝ)+1
  support : ∀ i, W i ≠ 0 → n/3 ≤ i+5*w ∧ i ≤ n/3+5*w

variable {W : ℕ → ℝ}

theorem tilt_pos (z : ℕ) (S : Factors) : 0 < tilt z S := Real.exp_pos _
theorem density_pos (z : ℕ) (S : Factors) : 0 < density z S :=
  mul_pos (tilt_pos ..) (mul_pos (mass_pos _) (loss_pos _))

theorem tilt_le (hz : 1 ≤ z) (hs : S ∈ selSet z t) : tilt z S ≤ (3:ℝ)^(10*t) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h : (1:ℝ) ≤ z := by exact_mod_cast hz
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos 1).le he (10*t))
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.exp_le_exp.mpr ((div_le_self (by positivity) h).trans
    (by exact_mod_cast (short_mem.mp hs).2))

theorem diff_zero (h : Scale n t w H) (hw : Localized n w W) (hs : S ∈ selSet z t)
    (hj : ¬window n t j) : diff W S j = 0 := by
  refine sum_eq_zero fun a ha => mul_eq_zero_of_right _ ?_
  by_contra hn
  obtain ⟨h₁,h₂⟩ := hw.support _ hn
  have := h.wt
  have := (len_mono (mem_powerset.mp ha)).trans (short_mem.mp hs).2
  exact hj ⟨by omega,by omega⟩

theorem diff_le (h : Scale n t w H) (hw : Localized n w W) (hs : S ∈ selSet z t) (j : ℕ) :
    |diff W S j| ≤ (3:ℝ)^(11*t) := by
  refine (abs_sum_le_sum_abs ..).trans
    (sum_pow (j := t) (powerset_card (sel_primes hs) (short_mem.mp hs).2) ?_ (by omega))
  intro a _
  rw [abs_mul,sign_abs,one_mul]
  exact (hw.bounded _).trans (by exact_mod_cast h.poly)

def pieceCost (n z : ℕ) (W : ℕ → ℝ) (S : Factors) (j : ℕ) :=
  (z:ℝ)^2 * tilt z S * |diff W S j| *
    (∑ D ∈ restSet z S j, ((possible n z S D).card:ℝ))

theorem pieceCost_bound (h : Scale n t w H) (hw : Localized n w W) (hs : S ∈ selSet z t)
    (hz : 1 ≤ z) (hz' : z ≤ t) (j : ℕ) :
    pieceCost n z W S j ≤ 4*3^size n*(density z S * |diff W S j|) + (3:ℝ)^(size n-9800*t) := by
  by_cases hj : window n t j
  · have ht := tilt_pos z S
    unfold pieceCost
    rw [show ∀ a b c d : ℝ, a*b*c*d = b*c*(a*d) by intros; ring]
    refine (mul_le_mul_of_nonneg_left (possible_total h hz' hs hj)
      (mul_nonneg ht.le (abs_nonneg _))).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq (by unfold density; ring)) ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (tilt_le hz hs) (diff_le h hw hs j)
      (abs_nonneg _) (by positivity)) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact rPow (by have := h.bound; omega)
  rw [pieceCost,diff_zero h hw hs hj,abs_zero,mul_zero,mul_zero,mul_zero,zero_mul]
  positivity

def costAt (n t z : ℕ) (W : ℕ → ℝ) :=
  ∑ S ∈ selSet z t, ∑ j ∈ range (n+1), pieceCost n z W S j

theorem costAt_bound (h : Scale n t w H) (hw : Localized n w W) (hz : 1 ≤ z) (hz' : z ≤ t) :
    costAt n t z W ≤ 4*3^size n*budget n t z W + (3:ℝ)^(size n-9700*t) := by
  refine (sum_le_sum fun S hs => sum_le_sum fun j _ => pieceCost_bound h hw hs hz hz' j).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · unfold budget normSum
    simp only [mul_sum,le_refl]
  · have := h.bound
    have := h.big
    refine sum_pow (j := size n-9799*t) (short_card (basis_primes _) (10*t)) ?_ (by omega)
    intro S _
    exact sum_pow ((card_range _).le.trans h.poly) (fun _ _ => le_rfl) (by omega)

def divides (P : R) (S D : Factors) (z : ℕ) :=
  S ∪ D ⊆ fac P ∧ Disjoint (fac P) (basis z \ S)

def countAt (n t z : ℕ) (W : ℕ → ℝ) (P : R) :=
  ∑ S ∈ selSet z t, ∑ j ∈ range (n+1), ∑ D ∈ restSet z S j,
    if divides P S D z then (z:ℝ)^2 * tilt z S * |diff W S j| else 0

theorem countAt_sum (n t z : ℕ) (W : ℕ → ℝ) :
    ∑ P ∈ flat n, countAt n t z W P = costAt n t z W := by
  unfold countAt costAt
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,pieceCost,mul_sum]
  refine sum_congr rfl fun D _ => ?_
  have he : ((flat n).filter fun P => divides P S D z) = possible n z S D := by
    ext P
    rw [mem_filter]
    simp only [possible,event,hits,divides,mem_filter,and_assoc]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

theorem countAt_nn (n t z : ℕ) (W : ℕ → ℝ) (P : R) : 0 ≤ countAt n t z W P := by
  refine sum_nonneg fun S _ => sum_nonneg fun j _ => sum_nonneg fun D _ => ?_
  have := tilt_pos z S
  split <;> positivity

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
Selecting an initial group of small factors. A whole interval of
cutoffs is admissible for this same group. Their weights absorb the
losses from the two sieve bounds.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree
open FqtBezoutUnitsAndProgressionAvgAux (irreducible_natDegree_pos)

variable {n t w H z j y : ℕ} {S T D A : Factors} {p P : R} {W : ℕ → ℝ}

def initial (A S : Factors) (t : ℕ) : Prop :=
  S ⊆ A ∧ S ⊆ basis t ∧ len S ≤ 10*t ∧
    ∀ p ∈ S, ∀ q ∈ A \ S, p.natDegree ≤ q.natDegree

theorem initial_empty (A : Factors) (t : ℕ) : initial A ∅ t :=
  ⟨empty_subset _,empty_subset _,by rw [len_empty]; omega,by simp⟩

theorem initial_extend (h : initial A S t) (hp : p ∈ A \ S) (hp' : p ∈ basis t)
    (hm : ∀ q ∈ A \ S, p.natDegree ≤ q.natDegree) (hd : len S ≤ 9*t) :
    initial A (insert p S) t := by
  obtain ⟨hs,hb,_,he⟩ := h
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
  refine ⟨insert_subset ha hs,insert_subset hp' hb,?_,?_⟩
  · rw [len_insert hn]
    have := (basis_mem.mp hp').2.2
    omega
  intro u hu q hq
  have hh : q ∈ A \ S := mem_sdiff.mpr
    ⟨(mem_sdiff.mp hq).1,fun h => (mem_sdiff.mp hq).2 (mem_insert_of_mem h)⟩
  rcases mem_insert.mp hu with rfl|h
  · exact hm _ hh
  · exact he _ h _ hh

theorem initial_max (A : Factors) (t : ℕ) :
    ∃ S, initial A S t ∧ ∀ T, initial A T t → len T ≤ len S := by
  let V := A.powerset.filter fun S => initial A S t
  have hv (S : Factors) (h : initial A S t) : S ∈ V := mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩
  obtain ⟨S,hS,hmax⟩ := V.exists_max_image len ⟨_,hv _ (initial_empty A t)⟩
  exact ⟨S,(mem_filter.mp hS).2,fun T h => hmax T (hv T h)⟩

theorem len_linear (h : S ⊆ basis 1) : len S ≤ 9 := by
  have hc : S.card ≤ 3^2 :=
    (card_le_card (show S ⊆ V 2 from fun p hp => vOfLe (basis_mem.mp (h hp)).2.2)).trans (vCard _).le
  refine (sum_le_sum (s := S) (f := natDegree) (g := fun _ => (1:ℕ))
    (fun _ hp => (basis_mem.mp (h hp)).2.2)).trans ?_
  simpa using hc

theorem selection (h : Primes A) (ht : 10 ≤ t) :
    ∃ S ⊆ A, ∃ y : ℕ, 2 ≤ y ∧ y ≤ t+1 ∧ len S ≤ 10*t ∧
      (y = t+1 ∨ 9*t < len S) ∧ S ⊆ basis y ∧ ∀ p ∈ A \ S, y ≤ p.natDegree := by
  obtain ⟨S,hS,hmax⟩ := initial_max A t
  refine ⟨S,hS.1,?_⟩
  by_cases he : ∃ p ∈ A \ S, p.natDegree ≤ t
  · obtain ⟨p,hp,hpt⟩ := he
    obtain ⟨q,hq,hmin⟩ := (A \ S).exists_min_image natDegree ⟨p,hp⟩
    have hqt := (hmin _ hp).trans hpt
    have hi := h _ (mem_sdiff.mp hq).1
    have hq' := irreducible_natDegree_pos hi.1
    have hb : q ∈ basis t := basis_mem.mpr ⟨hi.1,hi.2,hqt⟩
    have hs : 9*t < len S := by
      by_contra! hle
      have hh := hmax _ (initial_extend hS hq hb hmin hle)
      rw [len_insert (mem_sdiff.mp hq).2] at hh
      omega
    have hy : S ⊆ basis q.natDegree := by
      intro a ha
      have ha' := h _ (hS.1 ha)
      exact basis_mem.mpr ⟨ha'.1,ha'.2,hS.2.2.2 _ ha _ hq⟩
    refine ⟨q.natDegree,?_,by omega,hS.2.2.1,.inr hs,hy,hmin⟩
    by_contra! hn
    have := len_linear (S := S) (by rw [show q.natDegree = 1 by omega] at hy; exact hy)
    omega
  · refine ⟨t+1,by omega,le_rfl,hS.2.2.1,.inl rfl,?_,?_⟩
    · intro p hp
      obtain ⟨hi,hm,hd⟩ := basis_mem.mp (hS.2.1 hp)
      exact basis_mem.mpr ⟨hi,hm,by omega⟩
    · exact fun p hp => Nat.lt_of_not_ge fun h => he ⟨p,hp,h⟩

def cutoffs (y : ℕ) := Ico ((y+1)/2) y

theorem cutoff_mem (_hy : 2 ≤ y) (ht : y ≤ t+1) (hz : z ∈ cutoffs y) :
    1 ≤ z ∧ z ≤ t ∧ y ≤ 2*z ∧ z < y := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
  omega

theorem cutoff_card (hy : 2 ≤ y) : y ≤ 3*(cutoffs y).card := by
  rw [cutoffs,Nat.card_Ico]
  omega

theorem cutoff_sel (hy : 2 ≤ y) (ht : y ≤ t+1) (hz : z ∈ cutoffs y)
    (hs : S ⊆ basis y) (hd : len S ≤ 10*t) : S ∈ selSet z t := by
  refine short_mem.mpr ⟨?_,hd⟩
  intro p hp
  obtain ⟨hi,hm,he⟩ := basis_mem.mp (hs hp)
  exact basis_mem.mpr ⟨hi,hm,he.trans (cutoff_mem hy ht hz).2.2.1⟩

theorem cutoff_disj (hy : 2 ≤ y) (ht : y ≤ t+1) (hz : z ∈ cutoffs y)
    (hd : ∀ p ∈ A \ S, y ≤ p.natDegree) : Disjoint (A \ S) (basis z) := by
  exact disjoint_left.mpr fun _ hp h =>
    (cutoff_mem hy ht hz).2.2.2.not_ge ((hd _ hp).trans (basis_mem.mp h).2.2)

theorem factor_sum (hs : S ⊆ A) (f : Factors → ℝ) :
    ∑ a ∈ A.powerset, f a = ∑ D ∈ (A \ S).powerset, ∑ s ∈ S.powerset, f (D ∪ s) := by
  rw [← sum_product']
  refine sum_bij' (fun a _ => (a \ S,a ∩ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp ha) Subset.rfl),
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp h₁).trans sdiff_subset)
      ((mem_powerset.mp h₂).trans hs))
  · exact fun a _ => sdiff_union_inter ..
  · rintro ⟨D,a⟩ hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have hD : Disjoint D S := disjoint_sdiff.symm.mono_left (mem_powerset.mp h₁)
    have ha : a ⊆ S := mem_powerset.mp h₂
    apply Prod.ext
    · ext p
      change p ∈ (D ∪ a) \ S ↔ p ∈ D
      rw [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun h' => h.2 (ha h')),
        fun h => ⟨.inl h,disjoint_left.mp hD h⟩⟩
    · ext p
      change p ∈ (D ∪ a) ∩ S ↔ p ∈ a
      rw [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun h' => disjoint_left.mp hD h' h.2),
        fun h => ⟨.inr h,ha h⟩⟩
  · exact fun a _ => congrArg f (sdiff_union_inter a S).symm

def seam (W : ℕ → ℝ) (P : R) := |∑ d ∈ divs P, mu d*W d.natDegree|

theorem seam_split (hp : P.Monic) (hp' : Squarefree P) (hs : S ⊆ fac P) (W : ℕ → ℝ) :
    seam W P ≤ ∑ D ∈ (fac P \ S).powerset, |diff W S (len D)| := by
  rw [seam,sum_divs_fac hp hp',factor_sum hs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => ?_)
  have he : ∑ s ∈ S.powerset, mu (rad (D ∪ s))*W (rad (D ∪ s)).natDegree =
      sign D * diff W S (len D) := by
    rw [diff,mul_sum]
    refine sum_congr rfl fun s h => ?_
    have hD := mem_powerset.mp hd
    have h₁ := mem_powerset.mp h
    have h₂ := (fac_primes hp.ne_zero).sub
      (union_subset (hD.trans sdiff_subset) (h₁.trans hs))
    have hh : Disjoint D s := disjoint_sdiff.symm.mono hD h₁
    rw [h₂.deg,h₂.mu_eq,len_union hh,sign_disj hh,mul_assoc]
  rw [he,abs_mul,sign_abs,one_mul]

theorem seam_count (hp : P ∈ M n) (hp' : Squarefree P) (hs : S ⊆ fac P)
    (hS : S ∈ selSet z t) (hd : Disjoint (fac P \ S) (basis z)) (W : ℕ → ℝ) :
    (z:ℝ)^2*tilt z S*seam W P ≤ countAt n t z W P := by
  let F (s : Factors) (j : ℕ) (D : Factors) :=
    if divides P s D z then (z:ℝ)^2*tilt z s*|diff W s j| else 0
  have hn (s : Factors) (j : ℕ) (D : Factors) : 0 ≤ F s j D := by
    have := tilt_pos z s
    unfold F
    split <;> positivity
  have hm (D : Factors) (hD : D ∈ (fac P \ S).powerset) : len D ∈ range (n+1) := by
    have hD' := (mem_powerset.mp hD).trans sdiff_subset
    have hl := (fac_len (mMem.mp hp).1 hp').trans (mMem.mp hp).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((len_mono hD').trans hl.le))
  have hpos := tilt_pos z S
  refine (mul_le_mul_of_nonneg_left (seam_split (mMem.mp hp).1 hp' hs W) (by positivity)).trans ?_
  refine le_trans ?_ (single_le_sum (f := fun s => ∑ j ∈ range (n+1),
    ∑ D ∈ restSet z s j, F s j D)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn ..) hS)
  rw [mul_sum,← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j _ => ?_
  refine sum_inject id ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => hn ..)
  · intro D hD
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hD
    have h₁' := mem_powerset.mp h₁
    exact rest_mem.mpr ⟨⟨(fac_primes (mMem.mp hp).1.ne_zero).sub (h₁'.trans sdiff_subset),
      h₂,hd.mono_left h₁'⟩,disjoint_sdiff.mono_right h₁'⟩
  · intro D hD
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hD
    have he : divides P S D z := by
      refine ⟨union_subset hs ((mem_powerset.mp h₁).trans sdiff_subset),disjoint_left.mpr ?_⟩
      intro p h₁ h₂
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨h₁,(mem_sdiff.mp h₂).2⟩) (mem_sdiff.mp h₂).1
    change _ ≤ F S j D
    unfold F
    rw [ite_eq_left he,h₂]

def bridge : ℝ := 72*(10000000:ℝ)^3
theorem bridge_pos : 0 < bridge := by unfold bridge; positivity

theorem tilt_cube (hz : 1 ≤ z) (S : Factors) :
    (len S:ℝ)^3 ≤ 6 * (z:ℝ)^3 * tilt z S := by
  have h := Real.pow_div_factorial_le_exp ((len S:ℝ)/z) (by positivity) 3
  have hn : (0:ℝ) < z := by exact_mod_cast hz
  rw [div_pow,show ((3:ℕ).factorial:ℝ) = 6 by norm_num [Nat.factorial],
    div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)] at h
  exact h.trans (le_of_eq (by unfold tilt; ring))

theorem tilt_cover (h : Scale n t w H) (hy : 2 ≤ y) (ht : y ≤ t+1)
    (hl : y = t+1 ∨ 9*t < len S) (hz : z ∈ cutoffs y) :
    (n:ℝ)^3 ≤ 24*(10000000:ℝ)^3*y*((z:ℝ)^2*tilt z S) := by
  obtain ⟨hz',_,h₁,h₂⟩ := cutoff_mem hy ht hz
  have h₃ : (y:ℝ) ≤ 2*z := by exact_mod_cast h₁
  have h₄ : (z:ℝ) ≤ y := by exact_mod_cast h₂.le
  have h₅ := tilt_pos z S
  have h₆ : 1 ≤ tilt z S := Real.one_le_exp (by positivity)
  have hn : (n:ℝ)^3 ≤ (10000000:ℝ)^3 * (6 * (y:ℝ)^3 * tilt z S) := by
    have h₀ := h.high
    rcases hl with hl|hl
    · have hb : (n:ℝ) ≤ 10000000*y := by exact_mod_cast (show n ≤ 10000000*y by omega)
      refine (pow_le_pow_left₀ (by positivity) hb 3).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (by linarith [show (0:ℝ) ≤ (y:ℝ)^3 by positivity])
        (le_mul_of_one_le_right (by positivity) h₆)
    · have hb : (n:ℝ) ≤ 10000000*len S := by exact_mod_cast (show n ≤ 10000000*len S by omega)
      refine (pow_le_pow_left₀ (by positivity) hb 3).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((tilt_cube hz' S).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h₄ 3) (by norm_num)) h₅.le)) (by positivity)
  refine hn.trans ?_
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ 2)
    (show 0 ≤ (10000000:ℝ)^3*6*y*tilt z S by positivity)
  linarith only [hs]

theorem tilt_sum (h : Scale n t w H) (hy : 2 ≤ y) (ht : y ≤ t+1)
    (hl : y = t+1 ∨ 9*t < len S) :
    (n:ℝ)^3 ≤ bridge * ∑ z ∈ cutoffs y, (z:ℝ)^2*tilt z S := by
  have hs := sum_le_sum fun z (hz : z ∈ cutoffs y) => tilt_cover h hy ht hl hz
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hs
  have hn : 0 < ((cutoffs y).card:ℝ) := by
    exact_mod_cast (show 0 < (cutoffs y).card by have := cutoff_card hy; omega)
  apply (mul_le_mul_iff_right₀ hn).mp
  refine hs.trans ?_
  have hh : (y:ℝ) ≤ 3*(cutoffs y).card := by exact_mod_cast cutoff_card hy
  have hp : 0 ≤ ∑ z ∈ cutoffs y, (z:ℝ)^2*tilt z S :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (tilt_pos ..).le
  rw [← mul_assoc ((cutoffs y).card:ℝ)]
  exact mul_le_mul_of_nonneg_right (by unfold bridge; linarith) hp

theorem seam_majorant (h : Scale n t w H) (hp : P ∈ M n) (hp' : Squarefree P) (W : ℕ → ℝ) :
    (n:ℝ)^3*seam W P ≤ bridge * ∑ z ∈ Icc 1 t, countAt n t z W P := by
  obtain ⟨S,hs,y,hy,ht,hd,hl,hb,he⟩ := selection (fac_primes (mMem.mp hp).1.ne_zero) h.big
  refine (mul_le_mul_of_nonneg_right (tilt_sum h hy ht hl) (abs_nonneg _)).trans ?_
  rw [mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ bridge_pos.le
  refine sum_inject id ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => countAt_nn ..)
  · exact fun z hz => mem_Icc.mpr ⟨(cutoff_mem hy ht hz).1,(cutoff_mem hy ht hz).2.1⟩
  · exact fun z hz => seam_count hp hp' hs (cutoff_sel hy ht hz hb hd)
      (cutoff_disj hy ht hz he) W

def seamTotal (n : ℕ) (W : ℕ → ℝ) :=
  ∑ P ∈ flat n with Squarefree P, seam W P

theorem Scale.hle (h : Scale n t w H) : H ≤ n := by
  have h₁ := Nat.le_self_pow (by decide : 12 ≠ 0) H
  exact h₁.trans ((Nat.le_mul_of_pos_left _ h.wp).trans h.wl)

theorem seam_to_cost (h : Scale n t w H) (W : ℕ → ℝ) :
    (n:ℝ)^3*seamTotal n W ≤ bridge * ∑ z ∈ Icc 1 t, costAt n t z W := by
  rw [seamTotal,mul_sum]
  refine (sum_le_sum fun P hp => seam_majorant h (fMem.mp (mem_filter.mp hp).1).1
    (mem_filter.mp hp).2 W).trans ?_
  rw [← mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) bridge_pos.le
  rw [← countAt_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => countAt_nn ..

theorem cost_scaled (h : Scale n t w H) (hw : Localized n w W)
    {C : ℝ} (hz : 1 ≤ z) (hz' : z ≤ t)
    (hb : (H:ℝ)*budget n t z W ≤ C*(n:ℝ)^2) :
    (H:ℝ)*costAt n t z W ≤ (4*C+1)*(n:ℝ)^2*3^size n := by
  refine (mul_le_mul_of_nonneg_left (costAt_bound h hw hz hz') (Nat.cast_nonneg H)).trans ?_
  have he : (H:ℝ) * (3:ℝ)^(size n-9700*t) ≤ (n:ℝ)^2 * 3^size n := by
    have hn : (1:ℝ) ≤ n := by exact_mod_cast h.nz
    have hi : (H:ℝ) ≤ n := by exact_mod_cast h.hle
    exact mul_le_mul (hi.trans (by nlinarith)) (rPow (Nat.sub_le ..)) (by positivity) (by positivity)
  rw [mul_add]
  linarith only [he,mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 3^size n by positivity)]

theorem seam_estimate (h : Scale n t w H) (hw : Localized n w W)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ z ∈ Icc 1 t, (H:ℝ)*budget n t z W ≤ C*(n:ℝ)^2) :
    (H:ℝ)*seamTotal n W ≤ bridge*(4*C+1)*3^size n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.nz
  have ht : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by have := h.low; omega)
  apply (mul_le_mul_iff_right₀ (pow_pos hn 3)).mp
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (seam_to_cost h W) (Nat.cast_nonneg H)).trans ?_
  rw [mul_left_comm,mul_sum]
  have hs := sum_le_card_nsmul _ _ _ (fun z hz =>
    cost_scaled h hw (mem_Icc.mp hz).1 (mem_Icc.mp hz).2 (hb _ hz))
  rw [nsmul_eq_mul,Nat.card_Icc,show t+1-1=t by omega] at hs
  refine (mul_le_mul_of_nonneg_left (hs.trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) bridge_pos.le).trans ?_
  exact le_of_eq (by ring)

end SliceShift
