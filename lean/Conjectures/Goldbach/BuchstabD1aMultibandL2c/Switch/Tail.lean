import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Volume
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMoment

section
/-!
Integer certificate for the stopped prefixes of odd size at least nine.
All shift endpoints are in units of one millionth. The coefficient array
has 202 entries. Seven independent coordinates are convolved with 160 bits
per coefficient, including room for the entire seventh power of the mass.
-/
namespace EXBrick.SW613.Star.Long

def smallMass (a b : Nat) : Nat :=
  if a ≤ b then ((b-a)*1000000+100)/a+1 else 0

def coeff (a j : Nat) : Nat :=
  smallMass (max a (j*1000)) (min 201000 ((j+1)*1000))

def base : Nat := 2^160

def packed (v : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => packed v r j + v j * r^j

def cap (a : Nat) : Nat := (613000 - 4*a)/1000 + 1

def extract (a : Nat) : Nat :=
  ((packed (coeff a) base 202)^7 % base^(cap a)) % (base-1)

def delta (b : Nat) : Nat := 1500001*b-23560000000

def billNum (a b : Nat) : Nat :=
  1000000000000 * smallMass a b * 111 * extract a * (2006*delta b+9*1000000*b) * delta b * 2

def billDen (b : Nat) : Nat :=
  100 * 5040 * 1000000^7 * 2000 * (1000000*b)^2 * (1273120-9*b)

def bill (a b : Nat) : Nat := billNum a b / billDen b + 1

def good (a b : Nat) : Bool :=
  decide (15700 ≤ a) && decide (15707 ≤ b) && decide (a ≤ b) && decide (b ≤ 57000) &&
    decide (packed (coeff a) 1 202 ≤ 2600000)

def check : Nat → Nat → Nat → Bool
  | 0, a, v => decide (55730 ≤ a) && decide (v ≤ 4636000000)
  | k+1, a, v =>
    let b := a + a / 50
    good a b && check k b (v + bill a b)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem checked : check 65 15700 0 = true := by decide +kernel

end EXBrick.SW613.Star.Long
end

section
/-!
For a nonnegative vector v the convolution functional below is positive,
commutes with multiplication by constants and respects congruences.
Truncate at the desired exponent by reducing modulo a power of base.
Since the entire mass is strictly below base−1 there is no carry,
and reducing the truncated result modulo base−1 recovers the cumulative mass.
-/
open Finset
namespace EXBrick.SW613.Star.Long

def convMass (v : ℕ → ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | k+1, f => ∑ i ∈ range 202, v i * convMass v k (fun j => f (i+j))

theorem packed_eq (v : ℕ → ℕ) (r n : ℕ) :
    packed v r n = ∑ i ∈ range n, v i * r^i := by
  induction n with
  | zero => simp [packed]
  | succ n ih => rw [packed,ih,sum_range_succ]

theorem convMass_mono (v : ℕ → ℕ) (k : ℕ) {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) :
    convMass v k f ≤ convMass v k g := by
  induction k generalizing f g with
  | zero => exact h _
  | succ k ih =>
    rw [convMass,convMass]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ih (fun j => h (i+j)))

theorem convMass_scale (v : ℕ → ℕ) (k c : ℕ) (f : ℕ → ℕ) :
    convMass v k (fun j => c * f j) = c * convMass v k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [convMass,convMass,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ih (fun j => f (i+j)),mul_left_comm]

theorem convMass_power (v : ℕ → ℕ) (k r : ℕ) :
    convMass v k (fun j => r^j) = (packed v r 202)^k := by
  induction k with
  | zero => simp [convMass]
  | succ k ih =>
    rw [convMass,pow_succ',packed_eq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [pow_add]
    rw [convMass_scale v k (r^i) (fun j => r^j),ih,packed_eq,mul_assoc]

theorem convMass_const (v : ℕ → ℕ) (k c : ℕ) :
    convMass v k (fun _ => c) = c * (packed v 1 202)^k := by
  simpa only [one_pow,mul_one] using
    (convMass_scale v k c (fun j => 1^j)).trans
      (congrArg (fun z => c*z) (convMass_power v k 1))

theorem convMass_congr (v : ℕ → ℕ) (k m : ℕ) {f g : ℕ → ℕ}
    (h : ∀ i, f i ≡ g i [MOD m]) :
    convMass v k f ≡ convMass v k g [MOD m] := by
  induction k generalizing f g with
  | zero => exact h _
  | succ k ih =>
    rw [convMass,convMass]
    generalize (202:ℕ) = n
    induction n with
    | zero => simp; exact Nat.ModEq.refl _
    | succ n hn =>
      rw [sum_range_succ,sum_range_succ]
      exact hn.add ((ih (fun j => h (n+j))).mul_left _)

def cut (u j : ℕ) : ℕ := if j < u then 1 else 0

theorem unpack (v : ℕ → ℕ) (k u : ℕ) (hu : 0 < u)
    (hm : (packed v 1 202)^k < base-1) :
    ((packed v base 202)^k % base^u) % (base-1) = convMass v k (cut u) := by
  let g (j : ℕ) := if j < u then base^j else 0
  have hb : 1 < base := by decide
  have eg : ∀ j, base^j ≡ g j [MOD base^u] := by
    intro j
    dsimp only [g]
    split
    · exact Nat.ModEq.refl _
    · exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have hg : convMass v k g < base^u := by
    calc
      _ ≤ convMass v k (fun _ => base^(u-1)) := by
        apply convMass_mono
        intro j
        dsimp only [g]
        split
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.zero_le _
      _ = base^(u-1) * (packed v 1 202)^k := convMass_const _ _ _
      _ < base^(u-1) * base :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      _ = base^u := by rw [← pow_succ, Nat.sub_add_cancel hu]
  have eb : base ≡ 1 [MOD base-1] :=
    (Nat.modEq_iff_dvd' hb.le).mpr dvd_rfl |>.symm
  have ec : ∀ j, g j ≡ cut u j [MOD base-1] := by
    intro j
    dsimp only [g,cut]
    split
    · simpa only [one_pow] using eb.pow j
    · exact Nat.ModEq.refl _
  have hc : convMass v k (cut u) < base-1 := by
    calc
      _ ≤ convMass v k (fun _ => 1) := by
        apply convMass_mono
        intro j
        unfold cut
        split <;> simp
      _ < _ := by rw [convMass_const,one_mul]; exact hm
  have h1 := convMass_congr v k (base^u) eg
  have h2 := convMass_congr v k (base-1) ec
  unfold Nat.ModEq at h1 h2
  rw [convMass_power,Nat.mod_eq_of_lt hg] at h1
  rw [h1,h2,Nat.mod_eq_of_lt hc]

theorem extract_eq {a : ℕ} (hm : packed (coeff a) 1 202 ≤ 2600000) :
    extract a = convMass (coeff a) 7 (cut (cap a)) := by
  apply unpack _ _ _ (Nat.succ_pos _)
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hm _) (by decide)

end EXBrick.SW613.Star.Long
end

section
/- SPDX-License-Identifier: Apache-2.0
The two erasure steps below adapt BrickAuxStarTailCard (Goldbach-Proofs,
revision aad9fe7). The score cutoff remains in force during both erasures.
The exact-size estimate uses the positive convolution functional above.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.Long

variable {A : Finset ℕ} {w : ℕ → ℝ} {d v : ℕ → ℕ}

theorem group_le (hd : ∀ i ∈ A, d i ∈ range 202)
    (hv : ∀ j ∈ range 202, (∑ i ∈ A with d i = j, w i) ≤ (v j : ℝ))
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i ∈ A, w i * f (d i)) ≤ ∑ j ∈ range 202, (v j : ℝ) * f j := by
  rw [← sum_fiberwise_of_maps_to hd]
  refine sum_le_sum fun j hj => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hv j hj) (hf _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

theorem moment_score (hw : ∀ i ∈ A, 0 ≤ w i)
    (hd : ∀ i ∈ A, d i ∈ range 202)
    (hv : ∀ j ∈ range 202, (∑ i ∈ A with d i = j, w i) ≤ (v j : ℝ))
    (k : ℕ) (f : ℕ → ℕ) :
    (k.factorial : ℝ) * (∑ s ∈ powersetCard k A,
      (∏ i ∈ s, w i) * (f (∑ i ∈ s, d i) : ℝ)) ≤ (convMass v k f : ℝ) := by
  induction k generalizing f with
  | zero => simp [convMass]
  | succ k ih =>
    let F (s : Finset ℕ) (i : ℕ) := w i * ((∏ j ∈ s, w j) *
      (f (d i + ∑ j ∈ s, d j) : ℝ))
    have hmark : ((k+1:ℕ) : ℝ) * (∑ s ∈ powersetCard (k+1) A,
        (∏ i ∈ s, w i) * (f (∑ i ∈ s, d i) : ℝ)) ≤
        ∑ s ∈ powersetCard k A, ∑ i ∈ A, F s i := by
      calc
        _ = ∑ s ∈ powersetCard (k+1) A, ∑ i ∈ s, F (s.erase i) i := by
          rw [mul_sum]
          refine sum_congr rfl fun s hs => ?_
          have hk := (mem_powersetCard.mp hs).2
          rw [← hk,← nsmul_eq_mul,← sum_const]
          exact sum_congr rfl fun i hi => by
            dsimp only [F]
            rw [add_sum_erase s d hi,← mul_assoc,mul_prod_erase s w hi]
        _ ≤ _ := by
          refine sum_marked (fun _ => A) ?_ F ?_
          · intro s hs i hi
            obtain ⟨ha,hk⟩ := mem_powersetCard.mp hs
            exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ha,
              by rw [card_erase_of_mem hi,hk,Nat.add_sub_cancel]⟩,ha hi⟩
          · intro s hs i hi
            exact mul_nonneg (hw i hi) (mul_nonneg
              (prod_nonneg fun j hj => hw j ((mem_powersetCard.mp hs).1 hj))
              (Nat.cast_nonneg _))
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm _ (k.factorial : ℝ),mul_assoc]
    refine (mul_le_mul_of_nonneg_left hmark (Nat.cast_nonneg k.factorial)).trans ?_
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ i ∈ A, w i * (convMass v k (fun j => f (d i+j)) : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        dsimp only [F]
        rw [← mul_sum,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih (fun j => f (d i+j))) (hw i hi)
      _ ≤ _ := by
        rw [convMass,Nat.cast_sum]
        simp_rw [Nat.cast_mul]
        exact group_le hd hv (fun i => (convMass v k (fun j => f (i+j)) : ℝ))
          (fun _ => Nat.cast_nonneg _)

def keep (A : Finset ℕ) (d : ℕ → ℕ) (u : ℕ) :=
  A.powerset.filter fun s => 7 ≤ s.card ∧ Odd s.card ∧ (∑ i ∈ s, d i) < u

theorem keep_seven (hw : ∀ i ∈ A, 0 ≤ w i) (hm : (∑ i ∈ A, w i) ≤ 2.6) (u : ℕ) :
    (∑ s ∈ keep A d u, ∏ i ∈ s, w i) ≤
      1.11 * ∑ s ∈ powersetCard 7 A, (∏ i ∈ s, w i) * (cut u (∑ i ∈ s, d i) : ℝ) := by
  let E := keep A d u
  let U := E.filter (fun s => ¬ s.card = 7)
  let V := A.powerset.filter fun s => 8 ≤ s.card ∧ Even s.card ∧ (∑ i ∈ s, d i) < u
  have e_sub : ∀ s ∈ E, s ⊆ A := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have v_sub : ∀ s ∈ V, s ⊆ A := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have sub_sum : ∀ s : Finset ℕ, ∀ i ∈ s, (∑ j ∈ s.erase i, d j) ≤ ∑ j ∈ s, d j :=
    fun s i _ => sum_le_sum_of_subset (erase_subset i s)
  have a := mark_card (S := U) (T := V) (k := 9) hw v_sub (by
    intro s hs
    obtain ⟨he,hn⟩ := mem_filter.mp hs
    obtain ⟨_,h7,hev,hsum⟩ := mem_filter.mp he
    rw [Nat.odd_iff] at hev
    refine ⟨by omega, e_sub s he, fun i hi => mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (e_sub s he)),
       ?_,?_,lt_of_le_of_lt (sub_sum s i hi) hsum⟩⟩
    · rw [card_erase_of_mem hi]; omega
    · rw [card_erase_of_mem hi,Nat.even_iff]; omega)
  have b := mark_card (S := V) (T := E) (k := 8) hw e_sub (by
    intro s hs
    obtain ⟨_,h8,hev,hsum⟩ := mem_filter.mp hs
    rw [Nat.even_iff] at hev
    refine ⟨h8, v_sub s hs, fun i hi => mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (v_sub s hs)),
       ?_,?_,lt_of_le_of_lt (sub_sum s i hi) hsum⟩⟩
    · rw [card_erase_of_mem hi]; omega
    · rw [card_erase_of_mem hi,Nat.odd_iff]; omega)
  have ep : 0 ≤ ∑ s ∈ E, ∏ i ∈ s, w i :=
    sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (e_sub s hs hi)
  replace a := a.trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (v_sub s hs hi)))
  replace b := b.trans (mul_le_mul_of_nonneg_left hm ep)
  have ke : E.filter (fun s => s.card = 7) =
      (powersetCard 7 A).filter (fun s => (∑ i ∈ s, d i) < u) := by
    ext s
    simp only [E,keep,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · exact fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2.2⟩
    · rintro ⟨⟨hs,e⟩,hu⟩
      exact ⟨⟨hs,e.ge,by rw [e]; norm_num [Nat.odd_iff],hu⟩,e⟩
  have hr := sum_filter_add_sum_filter_not E (fun s => s.card = 7) (fun s => ∏ i ∈ s, w i)
  rw [ke,sum_filter] at hr
  have eq : (∑ s ∈ powersetCard 7 A, (∏ i ∈ s, w i) * (cut u (∑ i ∈ s, d i) : ℝ)) =
      ∑ s ∈ powersetCard 7 A, if (∑ i ∈ s, d i) < u then ∏ i ∈ s, w i else 0 := by
    refine sum_congr rfl fun s _ => ?_
    unfold cut
    split <;> simp
  rw [eq]
  norm_num at a b
  change (∑ s ∈ E, ∏ i ∈ s, w i) ≤ _
  linarith only [a,b,ep,hr]

theorem keep_bound {a : ℕ} (hw : ∀ i ∈ A, 0 ≤ w i)
    (hd : ∀ i ∈ A, d i ∈ range 202)
    (hv : ∀ j ∈ range 202,
      (∑ i ∈ A with d i = j, 1000000 * w i) ≤ (coeff a j : ℝ))
    (ha : packed (coeff a) 1 202 ≤ 2600000) :
    (∑ s ∈ keep A d (cap a), ∏ i ∈ s, w i) ≤
      1.11 * (extract a : ℝ) / (5040 * 1000000^7) := by
  have hm := group_le hd hv (fun _ => 1) (fun _ => zero_le_one)
  rw [packed_eq] at ha
  have hm' : (∑ i ∈ A, w i) ≤ 2.6 := by
    have hh : (∑ j ∈ range 202, (coeff a j : ℝ)) ≤ 2600000 := by
      simp only [one_pow,mul_one] at ha
      exact_mod_cast ha
    simp only [mul_one,← mul_sum] at hm
    linarith only [hm,hh]
  have hi := moment_score (fun i h => mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000)
    (hw i h)) hd hv 7 (cut (cap a))
  have eq : (∑ s ∈ powersetCard 7 A,
      (∏ i ∈ s, 1000000 * w i) * (cut (cap a) (∑ i ∈ s, d i) : ℝ)) =
      1000000^7 * ∑ s ∈ powersetCard 7 A,
        (∏ i ∈ s, w i) * (cut (cap a) (∑ i ∈ s, d i) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hs).2,mul_assoc]
  rw [eq] at hi
  rw [show (((7:ℕ).factorial):ℝ) = 5040 by norm_num [Nat.factorial]] at hi
  refine (keep_seven hw hm' (cap a)).trans ?_
  rw [extract_eq (by rw [packed_eq]; exact ha),le_div_iff₀ (by norm_num)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1.11))

end EXBrick.SW613.Star.Long
end
end

section
/-!
Use the first moment on closed intervals. The additive 10⁻¹⁰ in the
measure contributes 100 after the two factors 10⁶. Endpoints in adjacent
bins are harmless because every actual coordinate is charged just once.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.Long

def coord (a : ℕ) : ℝ := (a : ℝ) / 1000000

def bucket (x : ℕ → ℝ) (i : ℕ) : ℕ := ⌊1000 * x i⌋₊

theorem div_round (m n : ℕ) (hn : 0 < n) : m ≤ (m/n+1)*n := by
  have h := Nat.mod_lt m hn
  have hh := Nat.div_add_mod m n
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (m/n)]
  omega

variable {P A S : Finset ℕ} {x w : ℕ → ℝ} {a b : ℕ} {Z t : ℝ}

theorem mass_bound (hm : Measure P x w Z) (hS : S ⊆ P)
    (ha : 10000 ≤ a) (hb : b ≤ 1000000)
    (h : ∀ i ∈ S, coord a ≤ x i ∧ x i ≤ coord b) :
    (∑ i ∈ S, 1000000 * w i) ≤ (smallMass a b : ℝ) := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,sum_empty]
    exact Nat.cast_nonneg _
  have ha' : 0.01 ≤ coord a := by
    unfold coord
    linarith only [show (10000:ℝ) ≤ a by exact_mod_cast ha]
  have hb' : coord b ≤ 1 := by
    unfold coord
    linarith only [show (b:ℝ) ≤ 1000000 by exact_mod_cast hb]
  have hab := (h p hp).1.trans (h p hp).2
  have hab' : a ≤ b := by
    unfold coord at hab
    exact_mod_cast (show (a:ℝ) ≤ b by linarith only [hab])
  have hmoment : (∑ i ∈ S, w i * x i) ≤ coord b - coord a + 1/10^10 := by
    refine le_trans ?_ (hm.moment _ _ ha' hab hb')
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨hS hi,h i hi⟩
    · intro i hi _
      obtain ⟨hi',hl,_⟩ := mem_filter.mp hi
      exact mul_nonneg (hm.nn i hi') (by linarith only [hl,ha'])
  have hround : ((b:ℝ)-a)*1000000 + 100 ≤ (smallMass a b : ℝ) * a := by
    have hr := div_round ((b-a)*1000000+100) a (by omega)
    rw [smallMass,ite_eq_left hab']
    have hc := Nat.cast_le (α := ℝ) |>.mpr hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hab',Nat.cast_mul] at hc
    norm_num only [Nat.cast_ofNat] at hc
    exact hc
  have hapos : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  apply le_of_mul_le_mul_right _ hapos
  calc
    _ ≤ (∑ i ∈ S, w i * x i) * 1000000000000 := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hax := mul_le_mul_of_nonneg_left (h i hi).1 (hm.nn i (hS hi))
      unfold coord at hax
      linarith only [hax]
    _ ≤ _ := by unfold coord at hmoment; linarith only [hmoment,hround]

theorem bucket_mem {i : ℕ} (hx : x i ≤ 0.201) : bucket x i ∈ range 202 := by
  rw [mem_range,bucket,Nat.floor_lt' (by norm_num : (202:ℕ) ≠ 0)]
  norm_num
  linarith only [hx]

theorem bucket_mass (hm : Measure P x w Z) (hA : A ⊆ P) (ha : 15700 ≤ a)
    (hx : ∀ i ∈ A, coord a ≤ x i ∧ x i ≤ 0.201) (j : ℕ) :
    (∑ i ∈ A with bucket x i = j, 1000000 * w i) ≤ (coeff a j : ℝ) := by
  unfold coeff
  refine mass_bound hm ((filter_subset _ A).trans hA)
    (by omega) (by omega) ?_
  intro i hi
  obtain ⟨hi',rfl⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := hx i hi'
  unfold coord at hl
  have ha' : 15700 ≤ (a:ℝ) := by exact_mod_cast ha
  have h1 : (bucket x i : ℝ) ≤ 1000*x i :=
    Nat.floor_le (by linarith only [hl,ha'])
  have h2 : 1000*x i < (bucket x i : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold coord
  rw [div_le_iff₀ (by norm_num),le_div_iff₀ (by norm_num),
      Nat.cast_max,Nat.cast_min,max_le_iff,le_min_iff,Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  exact ⟨⟨by linarith only [hl],by linarith only [h1]⟩,
    ⟨by linarith only [hu],by linarith only [h2]⟩⟩

theorem bucket_score (ha : coord a ≤ t) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hs : (∑ i ∈ S, x i) ≤ 0.613 - 4*t) :
    (∑ i ∈ S, bucket x i) < cap a := by
  have h1 : (∑ i ∈ S, (bucket x i : ℝ)) ≤ 1000 * ∑ i ∈ S, x i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => Nat.floor_le (mul_nonneg (by norm_num) (hx i hi))
  rw [← Nat.cast_sum] at h1
  unfold coord at ha
  have h2 : 1000 * (∑ i ∈ S, bucket x i) + 4*a ≤ 613000 := by
    exact_mod_cast (show 1000 * ((∑ i ∈ S, bucket x i : ℕ) : ℝ) + 4*a ≤ 613000
      by linarith only [ha,h1,hs])
  unfold cap
  omega

theorem bucket_bound (hm : Measure P x w Z) (hA : A ⊆ P)
    (hx : ∀ i ∈ A, coord a ≤ x i ∧ x i ≤ 0.201) (hg : good a b = true) :
    (∑ s ∈ keep A (bucket x) (cap a), ∏ i ∈ s, w i) ≤
      1.11 * (extract a : ℝ) / (5040 * 1000000^7) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hg
  exact keep_bound (fun i hi => hm.nn i (hA hi)) (fun i hi => bucket_mem (hx i hi).2)
    (fun j _ => bucket_mass hm hA hg.1.1.1.1 hx j) hg.2

end EXBrick.SW613.Star.Long
end
end

section
/-!
Majorize a cell and check its integer rounding. The first moment over the
marked coordinate supplies the triangular charge of Wang2.Tail. The factor
1.11 accounts for the higher odd ranks, using two erasures.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.Long

def major (a b : ℕ) : ℝ :=
  (1.11 * (extract a : ℝ) / (5040 * 1000000^7)) *
    charge (width (0.04712-2*coord b) (coord b)) / (0.63656 - 4.5*coord b)

variable {a b : ℕ}

theorem good_bounds (hg : good a b = true) :
    15700 ≤ a ∧ 15707 ≤ b ∧ a ≤ b ∧ b ≤ 57000 := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hg
  exact ⟨hg.1.1.1.1,hg.1.1.1.2,hg.1.1.2,hg.1.2⟩

theorem good_coord (hg : good a b = true) :
    0.0157 ≤ coord a ∧ 0.04712 ≤ 3*coord b ∧ coord b ≤ 0.057 := by
  obtain ⟨ha,hb,_,hc⟩ := good_bounds hg
  have ha' : 15700 ≤ (a:ℝ) := by exact_mod_cast ha
  have hb' : 15707 ≤ (b:ℝ) := by exact_mod_cast hb
  have hc' : (b:ℝ) ≤ 57000 := by exact_mod_cast hc
  unfold coord
  exact ⟨by linarith only [ha'],by linarith only [hb'],by linarith only [hc']⟩

theorem major_nonneg (hg : good a b = true) : 0 ≤ major a b := by
  obtain ⟨_,hb,hc⟩ := good_coord hg
  have hd : 0 < 0.63656 - 4.5*coord b := by linarith
  have hp := charge_nonneg (width_nonneg (by linarith : 0 ≤ coord b)
    (by linarith : 0.04712 - 2*coord b ≤ coord b))
  unfold major
  positivity

theorem delta_eq (hb : 15707 ≤ b) :
    (delta b : ℝ) = 1500001 * (b:ℝ) - 23560000000 := by
  have h : 23560000000 ≤ 1500001*b := by omega
  exact (Nat.cast_sub h).trans (by rw [Nat.cast_mul]; norm_num)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem bill_bound (hg : good a b = true) :
    (smallMass a b : ℝ)/1000000 * major a b ≤ (bill a b : ℝ)/1000000000000 := by
  obtain ⟨_,hb,_,hc⟩ := good_bounds hg
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hc' : 0 < 1273120 - 9*(b:ℝ) := by
    linarith only [show (b:ℝ) ≤ 57000 by exact_mod_cast hc]
  have hd : 0 < billDen b := by
    have h1 : 0 < b := by omega
    have h2 : 0 < 1273120 - 9*b := by omega
    unfold billDen
    positivity
  have hdiv : (billNum a b : ℝ) / billDen b ≤ (bill a b : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
    exact_mod_cast div_round (billNum a b) (billDen b) hd
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hdiv
    (by norm_num : (0:ℝ) ≤ 1000000000000))
  clear hdiv
  have hw : width (0.04712-2*coord b) (coord b) =
      (delta b : ℝ) / (1000000*(b:ℝ)) := by
    rw [delta_eq hb]
    unfold width coord
    field_simp
    ring
  have he : 0.63656 - 4.5*coord b = (1273120 - 9*(b:ℝ))/2000000 := by
    unfold coord
    ring
  unfold major
  rw [hw,he]
  unfold billNum billDen charge
  generalize extract a = c
  generalize smallMass a b = m
  generalize delta b = d
  rw [Nat.cast_mul (100*5040*1000000^7*2000*(1000000*b)^2) (1273120-9*b),
      Nat.cast_sub (show 9*b ≤ 1273120 by omega)]
  push_cast
  field_simp
  ring

end EXBrick.SW613.Star.Long
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The two marked sums adapt BrickAuxStarTailSum (Goldbach-Proofs contributors,
revision aad9fe7). We use the new start of the short interval. Erasing the
marked coordinate also bounds the total of the retained mesh indices.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.Long

variable {P A : Finset ℕ} {x w : ℕ → ℝ} {a b : ℕ} {Z t ν : ℝ}

def slack (t : ℝ) (x : ℕ → ℝ) (s : Finset ℕ) := 0.613 - 3*t - ∑ p ∈ s, x p

def stems (t : ℝ) (x : ℕ → ℝ) (A : Finset ℕ) :=
  A.powerset.filter fun s => 8 ≤ s.card ∧ Odd (s.card - 1) ∧
    0 ≤ slack t x s ∧ 2 * slack t x s ≤ t - (0.04712-2*t)

def stemValue (t : ℝ) (x w : ℕ → ℝ) (s : Finset ℕ) :=
  (∏ q ∈ s, w q) * Wang2.Tail.fee t (slack t x s)

def stemSum (t : ℝ) (x w : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ s ∈ stems t x A, stemValue t x w s

private theorem slack_erase {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    slack t x (s.erase p) - x p = slack t x s := by
  unfold slack
  rw [← add_sum_erase s x hp]
  ring

theorem stem_nonneg (hw : ∀ i ∈ A, 0 ≤ w i) (ht : 0 ≤ t) :
    0 ≤ stemSum t x w A := by
  refine sum_nonneg fun s hs => ?_
  obtain ⟨hs',_,_,h,_⟩ := mem_filter.mp hs
  exact mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp hs' hi))
    (Wang2.Tail.fee_nonneg ht h)

private theorem stem_mark (hm : Measure P x w Z) (hA : A ⊆ P) (hh : ∀ i ∈ A, t ≤ x i)
    (ht : 0.04712 ≤ 3*t) (ha : coord a ≤ t) :
    (0.63656 - 4.5*t) * stemSum t x w A ≤
      (∑ s ∈ keep A (bucket x) (cap a), ∏ i ∈ s, w i) * charge (width (0.04712-2*t) t) := by
  let B (s : Finset ℕ) := A.filter fun i =>
    0 ≤ slack t x s - x i ∧ 2*(slack t x s - x i) ≤ t - (0.04712-2*t)
  let f (s : Finset ℕ) (i : ℕ) :=
    (∏ j ∈ s, w j) * (w i * x i * Wang2.Tail.fee t (slack t x s - x i))
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have ht' : 0 ≤ t := by linarith
  have hu : ∀ s ∈ keep A (bucket x) (cap a), s ⊆ A :=
    fun _ hs => mem_powerset.mp (mem_filter.mp hs).1
  calc
    _ ≤ ∑ s ∈ stems t x A, ∑ i ∈ s, f (s.erase i) i := by
      unfold stemSum
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs', _, _, h1, h2⟩ := mem_filter.mp hs
      have hsum : 0.63656 - 4.5*t ≤ ∑ i ∈ s, x i := by unfold slack at h2; linarith
      have hv : 0 ≤ stemValue t x w s :=
        mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp hs' hi))
          (Wang2.Tail.fee_nonneg ht' h1)
      refine (mul_le_mul_of_nonneg_right hsum hv).trans_eq ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold stemValue f
      rw [slack_erase hi, ← mul_prod_erase s w hi]
      ring
    _ ≤ ∑ s ∈ keep A (bucket x) (cap a), ∑ i ∈ B s, f s i := by
      refine sum_marked B ?_ f ?_
      · intro s hs i hi
        obtain ⟨hs', h8, hE, h1, h2⟩ := mem_filter.mp hs
        have ha' := mem_powerset.mp hs'
        refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ha'), ?_⟩,
          mem_filter.mpr ⟨ha' hi, ?_⟩⟩
        · rw [card_erase_of_mem hi]
          refine ⟨by omega,hE,bucket_score ha ?_ ?_⟩
          · exact fun j hj => ht'.trans (hh j (ha' (mem_of_mem_erase hj)))
          · unfold slack at h1
            rw [← add_sum_erase s x hi] at h1
            linarith only [h1,hh i (ha' hi)]
        · rw [slack_erase hi]
          exact ⟨h1,h2⟩
      · intro s hs i hi
        obtain ⟨hi', h1, _⟩ := mem_filter.mp hi
        exact mul_nonneg (prod_nonneg fun j hj => hw j (hu s hs hj))
          (mul_nonneg (mul_nonneg (hw i hi') (ht'.trans (hh i hi')))
            (Wang2.Tail.fee_nonneg ht' h1))
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun s hs => ?_
      unfold f
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi => hw i (hu s hs hi))
      refine marked_fee hm ((filter_subset _ A).trans hA) (by linarith : 0.01 ≤ t)
        (by linarith : 0.04712-2*t ≤ t) ?_ ?_
      · have : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => ht'.trans (hh i (hu s hs hi))
        unfold slack
        linarith
      · exact fun i hi => ⟨hh i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

def firsts (P : Finset ℕ) (x : ℕ → ℝ) (a : ℕ) :=
  P.filter fun p => coord a ≤ x p ∧ 0.04712 ≤ 3*x p ∧ x p < 0.05573

def upper (P : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) :=
  P.filter fun q => t ≤ x q ∧ x q ≤ 0.201

def price (P : Finset ℕ) (x w : ℕ → ℝ) (p : ℕ) :=
  w p * stemSum (x p) x w (upper P x (x p))

theorem price_nonneg (hm : Measure P x w Z) {p : ℕ} (hp : p ∈ firsts P x a) :
    0 ≤ price P x w p := by
  obtain ⟨hp',_,ht,_⟩ := mem_filter.mp hp
  exact mul_nonneg (hm.nn p hp') (stem_nonneg
    (fun i hi => hm.nn i (mem_filter.mp hi).1) (by linarith))

theorem price_le (hm : Measure P x w Z) {p : ℕ} (hp : p ∈ firsts P x a)
    (ht' : x p ≤ coord b) (hg : good a b = true) :
    price P x w p ≤ w p * major a b := by
  obtain ⟨hp',ha,ht,_⟩ := mem_filter.mp hp
  have hb := (good_coord hg).2.2
  have ht0 : 0 < x p := by linarith
  have hb0 : 0 < coord b := ht0.trans_le ht'
  let A := upper P x (x p)
  have hh : ∀ i ∈ A, x p ≤ x i := fun _ hi => (mem_filter.mp hi).2.1
  have hA : A ⊆ P := filter_subset _ _
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have he := bucket_bound hm hA (fun i hi => ⟨ha.trans (hh i hi),(mem_filter.mp hi).2.2⟩) hg
  have hwid : width (0.04712-2*x p) (x p) ≤ width (0.04712-2*coord b) (coord b) := by
    unfold width
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hy := width_nonneg ht0.le (by linarith : 0.04712-2*x p ≤ x p)
  have hc := charge_mono hy hwid
  apply mul_le_mul_of_nonneg_left _ (hm.nn p hp')
  unfold major
  rw [le_div_iff₀ (by linarith),mul_comm]
  refine (mul_le_mul_of_nonneg_right (by linarith : 0.63656 - 4.5*coord b ≤ 0.63656 - 4.5*x p)
    (stem_nonneg hw ht0.le)).trans ?_
  refine (stem_mark hm hA hh ht ha).trans ?_
  exact mul_le_mul he hc (charge_nonneg hy) (by positivity)

end EXBrick.SW613.Star.Long
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The least-element injection follows BrickAuxStarTailSum (Goldbach-Proofs,
revision aad9fe7). The remaining proof connects the integer ledger to the
unmodified discrete sum. No limit in the mesh size is needed.
-/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star
namespace Long

variable {P A : Finset ℕ} {x w : ℕ → ℝ} {a b : ℕ} {Z t ν : ℝ}

private theorem compare_fee {Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ) :
    High.fee t Δ ≤ Wang2.Tail.fee t Δ := by
  unfold High.fee Wang2.Tail.fee
  refine (min_le_right _ _).trans ?_
  split
  · have hh := div_le_div_of_nonneg_left hΔ ht (le_add_of_nonneg_right hΔ)
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  · exact le_rfl

private theorem select_one (hm : Measure P x w Z) {F : Finset ℕ → ℝ} {s : Finset ℕ}
    (hs : Bad ν P x w F s) (h9 : 9 ≤ s.card) :
    ∃ p ∈ firsts P x 15700, p ∈ s ∧ s.erase p ∈ stems (x p) x (upper P x (x p)) ∧
      F s ≤ w p * stemValue (x p) x w (s.erase p) := by
  let p := s.min' hs.ne
  have hp : p ∈ s := min'_mem s hs.ne
  have hmin : ∀ i ∈ s, x p ≤ x i :=
    fun i hi => hs.ordered p hp i hi (min'_le _ _ hi)
  have h1 : 0 ≤ gap x s p := hs.gap_nonneg
  have h2 : gap x s p < 1.5*x p - 0.02356 := hs.narrow
  have hx : 0.04712 ≤ 3*x p := by linarith only [h1,h2]
  have ht : 0 < x p := by linarith only [hx]
  have hsum : 9*x p ≤ ∑ i ∈ s, x i := by
    calc
      _ ≤ (s.card:ℝ)*x p := mul_le_mul_of_nonneg_right (by exact_mod_cast h9) ht.le
      _ = ∑ _i ∈ s, x p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hmin
  have eq : slack (x p) x (s.erase p) = gap x s p := by
    unfold slack gap
    rw [← add_sum_erase s x hp]
    ring
  have hx' : x p < 0.05573 := by unfold gap at h1; linarith only [hsum,h1]
  refine ⟨p,mem_filter.mpr ⟨hs.sub hp,by unfold coord; norm_num; linarith only [hx],hx,hx'⟩,
    hp,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩
  · intro i hi
    have his := mem_of_mem_erase hi
    exact mem_filter.mpr ⟨hs.sub his,hmin i his,
      (hs.cap (by omega) i his).trans (min_le_left _ _)⟩
  · rw [card_erase_of_mem hp,eq]
    refine ⟨by omega,?_,h1,by linarith only [h2]⟩
    have he := hs.odd
    rw [Nat.odd_iff] at he ⊢
    omega
  · unfold stemValue
    rw [eq,← mul_assoc,mul_prod_erase s w hp]
    exact hs.cost.trans (mul_le_mul_of_nonneg_left (compare_fee ht h1)
      (prod_nonneg fun i hi => hm.nn i (hs.sub hi)))

theorem select_sum (hm : Measure P x w Z)
    {F : Finset ℕ → ℝ} {Fs : Finset (Finset ℕ)}
    (h : ∀ s ∈ Fs, Bad ν P x w F s) (hc : ∀ s ∈ Fs, 9 ≤ s.card) :
    (∑ s ∈ Fs, F s) ≤ ∑ p ∈ firsts P x 15700, price P x w p := by
  let j (s : Finset ℕ) := if hs : s ∈ Fs then
    (select_one hm (h s hs) (hc s hs)).choose else 0
  have hj : ∀ s ∈ Fs, j s ∈ firsts P x 15700 ∧ j s ∈ s ∧
      s.erase (j s) ∈ stems (x (j s)) x (upper P x (x (j s))) ∧
      F s ≤ w (j s) * stemValue (x (j s)) x w (s.erase (j s)) := by
    intro s hs
    dsimp only [j]
    rw [dite_eq_left hs]
    exact (select_one hm (h s hs) (hc s hs)).choose_spec
  unfold price stemSum
  simp_rw [mul_sum]
  rw [sum_sigma' (firsts P x 15700) (fun p => stems (x p) x (upper P x (x p)))]
  refine sum_inj_le (S := Fs) (f := F)
    (g := fun e : Σ _p : ℕ, Finset ℕ => w e.1 * stemValue (x e.1) x w e.2)
    (fun s => ⟨j s, s.erase (j s)⟩)
    (fun s hs => mem_sigma.mpr ⟨(hj s hs).1,(hj s hs).2.2.1⟩) ?_ ?_ ?_
  · intro s hs u hu he
    simp only [Sigma.mk.injEq,heq_eq_eq] at he
    obtain ⟨he,heu⟩ := he
    calc
      s = insert (j s) (s.erase (j s)) := (insert_erase (hj s hs).2.1).symm
      _ = _ := by rw [heu,he,insert_erase (hj u hu).2.1]
  · rintro ⟨p,s⟩ hps
    obtain ⟨hp,hs⟩ := mem_sigma.mp hps
    obtain ⟨hp',_,ht,_⟩ := mem_filter.mp hp
    obtain ⟨hs',_,_,hgap,_⟩ := mem_filter.mp hs
    exact mul_nonneg (hm.nn p hp') (mul_nonneg (prod_nonneg fun i hi =>
      hm.nn i (mem_filter.mp (mem_powerset.mp hs' hi)).1)
      (Wang2.Tail.fee_nonneg (by linarith only [ht] : 0 ≤ x p) hgap))
  · exact fun s hs => (hj s hs).2.2.2

theorem one_cell (hm : Measure P x w Z) (hg : good a b = true) :
    (∑ p ∈ firsts P x a, price P x w p) ≤
      (bill a b : ℝ)/1000000000000 + ∑ p ∈ firsts P x b, price P x w p := by
  let S := (firsts P x a).filter (fun p => x p < coord b)
  have hs : ∀ p ∈ S, coord a ≤ x p ∧ x p ≤ coord b := by
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp').2.1,hu.le⟩
  obtain ⟨ha,_,_,hb⟩ := good_bounds hg
  have hx : S ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have hmass := mass_bound hm hx (by omega : 10000 ≤ a) (by omega : b ≤ 1000000) hs
  have hsum : (∑ p ∈ S, w p) ≤ (smallMass a b : ℝ)/1000000 := by
    rw [← mul_sum] at hmass
    linarith only [hmass]
  rw [← sum_filter_add_sum_filter_not (firsts P x a) (fun p => x p < coord b)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (bill_bound hg)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (major_nonneg hg))
    rw [sum_mul]
    exact sum_le_sum fun p hp => price_le hm (mem_filter.mp hp).1 (hs p hp).2 hg
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hp _ => price_nonneg hm hp)
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    obtain ⟨hP,_,h1,h2⟩ := mem_filter.mp hp'
    exact mem_filter.mpr ⟨hP,le_of_not_gt hu,h1,h2⟩

theorem sum_from_check (hm : Measure P x w Z) {k v : ℕ} (h : check k a v = true) :
    (v:ℝ)/1000000000000 + (∑ p ∈ firsts P x a, price P x w p) ≤ 0.004636 := by
  induction k generalizing a v with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have hempty : firsts P x a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨_,hl,_,hu⟩ := mem_filter.mp hp
      unfold coord at hl
      linarith only [hl,hu,show (55730:ℝ) ≤ a by exact_mod_cast h.1]
    rw [hempty,sum_empty]
    linarith only [show (v:ℝ) ≤ 4636000000 by exact_mod_cast h.2]
  | succ k ih =>
    rw [check,Bool.and_eq_true] at h
    have h1 := one_cell hm h.1
    have h2 := ih h.2
    rw [Nat.cast_add] at h2
    linarith only [h1,h2]

end Long

theorem tail_bound_strong {ν : ℝ} {P : Finset ℕ} {Fs : Finset (Finset ℕ)}
    {x w : ℕ → ℝ} {f : Finset ℕ → ℝ} (hm : Wang2.Tail.Measure P x w 0.204318)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, 9 ≤ s.card) :
    (∑ s ∈ Fs, f s) ≤ 0.004636 := by
  refine (Long.select_sum hm hs hc).trans ?_
  simpa only [Nat.cast_zero,zero_div,zero_add] using Long.sum_from_check hm Long.checked

theorem tail_bound {ν : ℝ} {P : Finset ℕ} {Fs : Finset (Finset ℕ)}
    {x w : ℕ → ℝ} {f : Finset ℕ → ℝ} (hm : Wang2.Tail.Measure P x w 0.204318)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, 9 ≤ s.card) :
    (∑ s ∈ Fs, f s) ≤ 0.0048 :=
  (tail_bound_strong hm hs hc).trans (by norm_num)

end EXBrick.SW613.Star
end
end
