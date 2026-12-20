import Conjectures.BenGreen.GowersFixed.ChenYe
import Conjectures.BenGreen.GowersFixed.FitPublic
import Conjectures.BenGreen.GowersFixed.Sampling
import Conjectures.BenGreen.GowersFixed.SquareFree

-- SPDX-License-Identifier: Apache-2.0

/-! Transporting a public correction to a full table. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Chart Side
open scoped BigOperators Classical

variable {p n d m r C : ℕ} [Fact p.Prime]
  {v : Grid p n d → Data (Fin d) (Vec p n)}
  {T : Table p n (d+1)} {a : Grid p n d} {e : Edge p n}
  {z : Random (Fin d) (Vec p n) m}

def change (v : Grid p n d → Data (Fin d) (Vec p n))
    (a : Grid p n d) (T : Table p n (d+1)) : Table p n (d+1) :=
  fun x => uncut fun h u => read (v u) a (blocks (Fin d)) univ (sl (T x) h)

lemma change_apply (x h : Vec p n) (u : Grid p n d) :
    change v a T x (Fin.cons h u) =
      read (v u) a (blocks (Fin d)) univ (sl (T x) h) := by
  simp [change]

lemma change_multi (hT : ∀ x, Multi (T x)) (hv : Motion (ZMod p) v)
    (a : Grid p n d) (x : Vec p n) : Multi (change v a T x) := by
  refine multi_uncut (fun h => (top_slots ((hT x).slice h).slots hv a).multi)
    (fun h k => ?_)
  funext u
  have he : sl (T x) (h+k) = sl (T x) h + sl (T x) k :=
    funext fun z => (hT x).head z h k
  simp only [he,read_add,Pi.add_apply]

lemma slice_change (u : Grid p n d) :
    sliceAt (change v a T) u = read (v u) a (blocks (Fin d)) univ (sliceAt T) := by
  funext x y
  rw [sliceAt,change_apply,read_apply,read_apply]
  rfl

def other (F : Form p n (d+1)) : Grid p n d → Vec p n → ZMod p :=
  fun u h => F (Fin.cons h u)

lemma change_kill (h : ∀ u,
    read (v u) a (blocks (Fin d)) univ (other (probeAt T e)) = 0) :
    probeAt (change v a T) e = 0 := by
  funext y
  let h' := y 0
  let u := Fin.tail y
  rw [show y = Fin.cons h' u by exact (Fin.cons_self_tail y).symm]
  have he := congrFun (h u) h'
  rw [read_apply] at he
  let R := fun x => sl (T x) h'
  change read (v u) a (blocks (Fin d)) univ (defect R e.1 e.2.1 e.2.2) = 0 at he
  simp only [probeAt,defect,Pi.sub_apply,Pi.add_apply,change_apply,Pi.zero_apply]
  simpa only [defect,read_sub,read_add,R] using he

lemma change_close (hT : ∀ x, Multi (T x)) (hv : Motion (ZMod p) v)
    (hh : ∀ x I, v x I - bare x I ∈ pool (ZMod p) z.2) (x : Vec p n) :
    scaleF (ZMod p) (2^d*m*d) ≤ biasF (T x - change v z.1 T x) := by
  have he := same_prob hv hh (pool_dim _)
  rw [Fintype.card_fin] at he
  rw [biasF_count (show Multi (T x - change v z.1 T x) from
    (hT x).sub (change_multi hT hv _ x))]
  refine he.trans (avg_le fun u => ?_)
  by_cases hu : Same v u
  · have h (b : Vec p n) : (T x - change v z.1 T x) (Fin.cons b u) = 0 := by
      rw [Pi.sub_apply,change_apply,sub_eq_zero]
      exact (same_read (K := ZMod p) ((hT x).slice b).slots z.1 u hu).symm
    rw [ite_eq_left h,bit_true hu]
  rw [bit_false hu]
  split <;> norm_num

end BGFixed.Fit

end

/-! Choosing one sample for a dense set of defects. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Chart Side
open scoped BigOperators Classical

variable {p n d m r C : ℕ} [Fact p.Prime]
  {v : Grid p n d → Data (Fin d) (Vec p n)}
  {T : Table p n (d+1)} {a : Grid p n d} {e : Edge p n}
  {z : Random (Fin d) (Vec p n) m}

lemma other_zero {F : Form p n (d+1)} (hf : Multi F) :
    biasF F = prob (fun u => other F u = 0) := by
  rw [biasF_count hf]
  refine avg_ext fun u => ?_
  simp only [bit_eq,funext_iff,other,Pi.zero_apply]

lemma other_cost {F : Form p n (d+1)} (hf : Multi F)
    (h : scaleF (ZMod p) r ≤ biasF F) :
    Cost (ZMod p) univ (other F) ((partCost d d + 1)*r) := by
  have ht : Slots (ZMod p) univ (other F) :=
    Slots.pi (fun h => (hf.slice h).slots)
  have he := chen_ye ht (h.trans_eq (other_zero hf))
  rw [card_univ,Fintype.card_fin] at he
  exact he.mono (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma choose_sample {H : Finset (Vec p n)} (hT : ∀ x, Multi (T x))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hq : t ≤ quad H T)
    (hr : 0 < r) (hg : scaleF (ZMod p) r ≤ t^2)
    (hc : 0 < C) (hs : Refines (Fin d) (ZMod p) (Vec p n) d C)
    (hm : budget C d * ((partCost d d + 1)*r) ≤ m) :
    ∃ (z : Random (Fin d) (Vec p n) m) (E : Finset (Edge p n)),
      scaleF (ZMod p) (r+m) ≤ density E ∧
      ∀ e ∈ E, e.1 ∈ H ∧ Admits (ZMod p) z (other (probeAt T e)) := by
  let w := fun e : Edge p n =>
    if inside H e.1 e.2.1 e.2.2 then biasF (probeAt T e) else 0
  have hw (e) : w e ≤ 1 := by
    unfold w
    split
    · exact biasF_le_one _
    · norm_num
  have he : t ≤ 𝔼 e, w e := by
    rw [avg_prod]
    exact hq.trans (avg_le fun x => (avg_prod (fun z : Vec p n × Vec p n => w (x,z))).symm.le)
  obtain ⟨E,hE,hgood⟩ := select_dense hw ht ht' he
  let P (z : Random (Fin d) (Vec p n) m) (e : Edge p n) :=
    e.1 ∈ H ∧ Admits (ZMod p) z (other (probeAt T e))
  have h : scaleF (ZMod p) (r+m) ≤ 𝔼 z, prob (P z) := by
    rw [scale_add]
    refine (mul_le_mul_of_nonneg_right (hg.trans hE) (scale_pos _ _).le).trans ?_
    simp only [← prob_density,prob,expect_mul]
    rw [expect_comm (f := fun z e => bit (P z e))]
    refine avg_le fun e => ?_
    by_cases hmem : e ∈ E
    · rw [bit_true hmem,one_mul]
      have hp := hgood e hmem
      unfold w at hp
      split at hp
      next h1 =>
        have hh := other_cost (multi_defect hT _ _ _) (hg.trans hp)
        refine (sample_cost hh (by positivity) hc (by rwa [Fintype.card_fin])
          (m := m) (by rwa [Fintype.card_fin])).trans ?_
        exact prob_mono (fun _ h => ⟨h1.1,h⟩)
      next => exact (not_le.mpr (pow_pos ht 2) hp).elim
    rw [bit_false hmem,zero_mul]
    exact expect_nonneg fun _ _ => bit_nn _
  obtain ⟨z,_,hz⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨z,univ.filter (P z),by rwa [density_filter],fun e he => (mem_filter.mp he).2⟩

end BGFixed.Fit

end

/-! Rounding the density scale and absorbing all chart costs into one power. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Chart Side
open scoped BigOperators Classical

variable {p n d m r C : ℕ} [Fact p.Prime]
  {v : Grid p n d → Data (Fin d) (Vec p n)}
  {T : Table p n (d+1)} {a : Grid p n d} {e : Edge p n}
  {z : Random (Fin d) (Vec p n) m}

lemma scale_round (p : ℕ) [Fact p.Prime] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ r : ℕ, 0 < r ∧ scaleF (ZMod p) r ≤ t^2 ∧ t^(2+p) ≤ scaleF (ZMod p) r := by
  obtain ⟨x,hx⟩ := exists_pow_lt_of_lt_one (pow_pos ht 2)
    (inv_lt_one_of_one_lt₀ (sizeF_gt_one (ZMod p)))
  have he : ∃ i, scaleF (ZMod p) i ≤ t^2 := ⟨x, by rw [scaleF,← inv_pow]; exact hx.le⟩
  have h0 : Nat.find he ≠ 0 := by
    intro h
    have hz := Nat.find_spec he
    rw [h,scaleF,pow_zero,inv_one] at hz
    nlinarith
  obtain ⟨r,h⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨Nat.find he,Nat.pos_of_ne_zero h0,Nat.find_spec he,?_⟩
  have hr := not_le.mp (Nat.find_min he (show r < Nat.find he by omega))
  rw [h,Nat.succ_eq_add_one,scale_add,pow_add]
  refine mul_le_mul hr.le ?_ (by positivity) (scale_pos _ _).le
  refine (pow_le_pow_left₀ ht.le ht' _).trans ?_
  rw [scaleF,sizeF,ZMod.card,pow_one,one_div,inv_pow]
  exact (inv_le_inv₀ (by positivity : (0:ℝ) < 2^p)
    (by exact_mod_cast (Fact.out : p.Prime).pos)).mpr
      (by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le)

def maxCost (C d : ℕ) := budget C d * (partCost d d + 1)
def publicCost (C d : ℕ) := 1 + maxCost C d + 2^d*maxCost C d + 2^d*maxCost C d*d

lemma public_scale {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hc : 0 < C) (hs : Refines (Fin d) (ZMod p) (Vec p n) d C)
    {H : Finset (Vec p n)} (hT : ∀ x, Multi (T x)) (hq : t ≤ quad H T) :
    Nonempty (Family H T (t^((2+p)*publicCost C d))) := by
  obtain ⟨r,hr,h1,h2⟩ := scale_round p ht ht'
  let m := maxCost C d * r
  obtain ⟨z,E,hE,he⟩ := choose_sample hT ht ht' hq hr h1 hc hs
    (m := m) (by rw [← mul_assoc]; exact le_rfl)
  let q := t^((2+p)*publicCost C d)
  have hq' : q ≤ scaleF (ZMod p) (r + m + 2^d*m + 2^d*m*d) := by
    have e : r + m + 2^d*m + 2^d*m*d = r * publicCost C d := by
      unfold m publicCost
      ring
    rw [e,scale_mul]
    unfold q
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2 _
  have hex (e : Edge p n) : ∃ v : Grid p n d → Data (Fin d) (Vec p n), e ∈ E →
      Motion (ZMod p) v ∧ (∀ x I, v x I - bare x I ∈ pool (ZMod p) z.2) ∧
      ∀ x, read (v x) z.1 (blocks (Fin d)) univ (other (probeAt T e)) = 0 := by
    by_cases hh : e ∈ E
    · obtain ⟨v,hv⟩ := (he _ hh).2
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose v hv using hex
  refine ⟨⟨E,fun e => change (v e) z.1 T,options (ZMod p) z (sliceAt T),
    hq'.trans ((scale_le.mpr (by omega)).trans hE),fun x => ?_,fun e h => (he _ h).1,
    fun e h => change_multi hT (hv _ h).1 _,fun e h x => ?_,
    fun e h => change_kill (hv _ h).2.2,fun e h x => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (hq'.trans (scale_le.mpr (by rw [Fintype.card_fin]; omega)))
      (Nat.cast_nonneg _)).trans (options_size z (sliceAt T) x)
  · exact hq'.trans ((scale_le.mpr (by omega)).trans (change_close hT (hv _ h).1 (hv _ h).2.1 x))
  rw [slice_change]
  exact options_mem (hv _ h).2.1 _ _

def Refinements : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ d : ℕ, 1 ≤ d → d+2 < p →
    ∃ C : ℕ, 0 < C ∧ ∀ n, Refines (Fin d) (ZMod p) (Vec p n) d C

lemma all_probes (h : Refinements) : AllProbes := by
  intro p _ hp d hd hd'
  obtain ⟨C,hc,hs⟩ := h p hp d hd hd'
  exact ⟨(2+p)*publicCost C d,by unfold publicCost; positivity,
    fun {_} _ _ hT {_} ht ht' hq => public_scale ht ht' hc (hs _) hT hq⟩

end BGFixed.Fit

end
