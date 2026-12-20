import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLiftBaseMonic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs

/- FlagDelta -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}

abbrev RowSet (K : ℕ) := Finset (Fin K)

/-- The indices consist of a face S and a subset T of its double poles. -/
def Valid (n : ℕ) (β γ : Fin K → ℂ_[2]) (S T : RowSet K) :=
  admissible n β S ∧ T ⊆ S ∧ ∀ j ∈ T, γ j ≠ 0

namespace Incidence

variable {β γ : Fin K → ℂ_[2]} {S T : RowSet K}

lemma erase (h : Valid n β γ S T) (j : Fin K) :
    Valid n β γ (S.erase j) (T.erase j) := by
  exact ⟨⟨(card_le_card (erase_subset _ S)).trans h.1.1,
      h.1.2.mono (coe_subset.mpr (erase_subset _ _))⟩,
    fun _ hi => mem_erase.mpr ⟨(mem_erase.mp hi).1,h.2.1 (mem_erase.mp hi).2⟩,
    fun _ hi => h.2.2 _ (mem_erase.mp hi).2⟩

lemma grow (h : Valid n β γ S T) (hc : S.card < n) {j : Fin K}
    (hj : β j ∉ S.image β) (hγ : γ j ≠ 0) :
    Valid n β γ (insert j S) (insert j T) := by
  have hjs : j ∉ S := fun he => hj (mem_image_of_mem _ he)
  refine ⟨⟨by rw [card_insert_of_notMem hjs]; exact hc,?_⟩,
    insert_subset_insert j h.2.1,?_⟩
  · rw [coe_insert, Set.injOn_insert (show j ∉ (S : Set _) from hjs)]
    exact ⟨h.1.2,by simpa only [coe_image] using (show β j ∉ (S.image β : Set _) from hj)⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hγ
    exact h.2.2 i hi

variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M]

abbrev ArrayF (K : ℕ) (M : Type) := RowSet K → RowSet K → M

def edgeCoeff (w : Fin K → ℂ_[2]) (S : RowSet K) (i : Fin K) := sgn 2 S i * w i

def delta (w : Fin K → ℂ_[2]) (f : ArrayF K M) (S T : RowSet K) : M :=
  ∑ j ∈ T, edgeCoeff w S j • f (S.erase j) (T.erase j)

variable {w : Fin K → ℂ_[2]}

lemma square (w : Fin K → ℂ_[2]) (f : ArrayF K M) (h : T ⊆ S) :
    delta w (delta w f) S T = 0 := by
  simp only [delta,Finset.smul_sum,smul_smul]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have he : edgeCoeff w S i * edgeCoeff w (S.erase i) j =
        -(edgeCoeff w S j * edgeCoeff w (S.erase j) i) := by
      rw [edgeCoeff,edgeCoeff,edgeCoeff,edgeCoeff,mul_mul_mul_comm,
          exchange 2 (h hi) (h hj) hne.symm, neg_mul, mul_comm (w i) (w j),
          mul_mul_mul_comm (sgn 2 S j) (w j)]
    dsimp only
    rw [he,show (S.erase i).erase j = (S.erase j).erase i from erase_right_comm,
      show (T.erase i).erase j = (T.erase j).erase i from erase_right_comm,neg_smul,neg_add_cancel]
  · rintro ⟨i,j⟩ hp _ he
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨(mem_erase.mp hj).2,mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩⟩

lemma sub (w : Fin K → ℂ_[2]) (f g : ArrayF K M) (S T : RowSet K) :
    delta w (f-g) S T = delta w f S T - delta w g S T := by
  simp only [delta,Pi.sub_apply,smul_sub,sum_sub_distrib]

lemma plus (w : Fin K → ℂ_[2]) (f g : ArrayF K M) (S T : RowSet K) :
    delta w (f+g) S T = delta w f S T + delta w g S T := by
  simp only [delta,Pi.add_apply,smul_add,sum_add_distrib]

def pull (w : Fin K → ℂ_[2]) (j : Fin K) (f : ArrayF K M) (S T : RowSet K) : M :=
  (sgn 2 S j * (w j)⁻¹) • f (insert j S) (insert j T)


def hom (β w : Fin K → ℂ_[2]) (j : Fin K) (f : ArrayF K M) (S T : RowSet K) : M :=
  if β j ∈ S.image β then 0 else pull w j f S T

private lemma action {j : Fin K} (hj : w j ≠ 0) (h : T ⊆ S)
    (hm : β j ∉ S.image β) (f : ArrayF K M) :
    delta w (hom β w j f) S T + pull w j (delta w f) S T = f S T := by
  have hjs : j ∉ S := fun he => hm (mem_image_of_mem _ he)
  have hjt : j ∉ T := fun he => hjs (h he)
  have inv : (sgn 2 S j * (w j)⁻¹) * edgeCoeff w (insert j S) j = 1 := by
    rw [edgeCoeff,sgn_insert,mul_mul_mul_comm,sgn_self,inv_mul_cancel₀ hj,one_mul]
  rw [pull,delta,delta,sum_insert hjt,erase_insert hjs,erase_insert hjt,smul_add,
    smul_smul,inv,one_smul,Finset.smul_sum,add_left_comm]
  suffices ht : (∑ i ∈ T, edgeCoeff w S i • hom β w j f (S.erase i) (T.erase i)) +
      ∑ i ∈ T, (sgn 2 S j * (w j)⁻¹) •
        edgeCoeff w (insert j S) i • f ((insert j S).erase i) ((insert j T).erase i) = 0 by
    rw [ht,add_zero]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i hi => ?_
  have hne := (ne_of_mem_of_not_mem hi hjt).symm
  have hre : β j ∉ (S.erase i).image β := fun he =>
    hm (image_mono β (erase_subset _ _) he)
  have hneg : edgeCoeff w S i * (sgn 2 (S.erase i) j * (w j)⁻¹) =
      -((sgn 2 S j * (w j)⁻¹) * edgeCoeff w (insert j S) i) := by
    rw [edgeCoeff,edgeCoeff,mul_mul_mul_comm,TgfqtLongProof.Polar.twist 2 (h hi) hjs,neg_mul,
      mul_mul_mul_comm (sgn 2 S j) ((w j)⁻¹),mul_comm (w i) ((w j)⁻¹)]
  rw [hom,ite_eq_right hre,pull,smul_smul,smul_smul,erase_insert_of_ne hne,
    erase_insert_of_ne hne,hneg,neg_smul,neg_add_cancel]

/-- Killing the classes on absent directions one at a time leaves only the
top faces. The coefficients can themselves be functions on the base. -/
theorem remove (n : ℕ) (β γ w : Fin K → ℂ_[2]) (hw : ∀ j, γ j ≠ 0 → w j ≠ 0)
    (f : ArrayF K M) (hf : ∀ S T, Valid n β γ S T → delta w f S T = 0)
    (U : Finset ℂ_[2]) (hu : U ⊆ (univ.filter (fun j => γ j ≠ 0)).image β) :
    ∃ g : ArrayF K M, ∀ S T, Valid n β γ S T → S.card < n →
      ¬ U ⊆ S.image β → f S T = delta w g S T := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ _ _ h => False.elim (h (empty_subset _))⟩
  | @insert b U hbu ih =>
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hu (mem_insert_self _ _))
    have hj' := (mem_filter.mp hj).2
    obtain ⟨g,hg⟩ := ih (fun _ h => hu (mem_insert_of_mem h))
    let q := f - delta w g
    have hq (S T : RowSet K) (h : Valid n β γ S T) : delta w q S T = 0 := by
      rw [show q = f - delta w g from rfl,sub,hf S T h,square w g h.2.1,sub_zero]
    refine ⟨g + hom β w j q,fun S T h hs ha => ?_⟩
    rw [plus,add_comm,← sub_eq_iff_eq_add]
    change q S T = _
    by_cases hjS : β j ∈ S.image β
    · have hmiss : ¬ U ⊆ S.image β := fun he => ha (insert_subset hjS he)
      have hq0 : q S T = 0 := sub_eq_zero.mpr (hg S T h hs hmiss)
      rw [hq0]
      symm
      refine sum_eq_zero fun i hi => ?_
      by_cases ht : β j ∈ (S.erase i).image β
      · rw [hom,ite_eq_left ht,smul_zero]
      have he : (S.erase i).card < n := lt_of_le_of_lt (card_le_card (erase_subset _ _)) hs
      have hiS := h.2.1 hi
      have hcard : (insert j (S.erase i)).card < n := by
        have hjS' : j ∉ S.erase i := fun he => ht (mem_image_of_mem _ he)
        rw [card_insert_of_notMem hjS',card_erase_add_one hiS]
        exact hs
      have hh : ¬ U ⊆ (insert j (S.erase i)).image β := by
        rw [image_insert]
        intro hp
        refine hmiss fun a ha => ?_
        rcases mem_insert.mp (hp ha) with rfl|h'
        · exact False.elim (hbu ha)
        exact image_mono β (erase_subset _ _) h'
      have hz : q (insert j (S.erase i)) (insert j (T.erase i)) = 0 :=
        sub_eq_zero.mpr (hg _ _ (grow (erase h i) he ht hj') hcard hh)
      rw [hom,ite_eq_right ht,pull,hz,smul_zero,smul_zero]
    have hid := action (hw j hj') h.2.1 hjS q
    rw [pull,hq _ _ (grow h hs hjS hj'),smul_zero,add_zero] at hid
    exact hid.symm

theorem below (n : ℕ) (β γ w : Fin K → ℂ_[2]) (hw : ∀ j, γ j ≠ 0 → w j ≠ 0)
    (ha : n ≤ ((univ.filter (fun j => γ j ≠ 0)).image β).card)
    (f : ArrayF K M) (hf : ∀ S T, Valid n β γ S T → delta w f S T = 0) :
    ∃ g : ArrayF K M, ∀ S T, Valid n β γ S T → S.card < n → f S T = delta w g S T := by
  obtain ⟨g,hg⟩ := remove n β γ w hw f hf _ (Subset.refl _)
  exact ⟨g,fun S T h hs => hg S T h hs
    (fun he => (not_le.mpr hs) (ha.trans ((card_le_card he).trans card_image_le)))⟩

end Incidence

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagCount -/
section
/-! Each face supports at most one flag for each subset of its rows. -/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset
open scoped Classical

theorem valid_card {n K : ℕ} (β γ : Fin K → ℂ_[2]) :
    Fintype.card {p : RowSet K × RowSet K // Valid n β γ p.1 p.2} ≤
      ∑ r ∈ range (n+1), (2:ℕ)^r * K.choose r := by
  let flags (r : ℕ) := (powersetCard r (univ : RowSet K)).biUnion fun S =>
    S.powerset.image (Prod.mk S)
  rw [Fintype.card_subtype]
  have h : (univ.filter (fun p : RowSet K × RowSet K => Valid n β γ p.1 p.2)) ⊆
      (range (n+1)).biUnion flags := by
    rintro ⟨S,T⟩ h
    have ht := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le ht.1.1),
      mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
        mem_image.mpr ⟨T,mem_powerset.mpr ht.2.1,rfl⟩⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun r _ => ?_))
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ powersetCard r (univ : RowSet K), 2^r := by
      refine sum_le_sum fun S hS => card_image_le.trans ?_
      rw [card_powerset,(mem_powersetCard.mp hS).2]
    _ = _ := by
      rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FlagSupport -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

namespace Gysin
variable {B J : Type} [Fintype J] [Fintype A]

omit [Fintype A] in
theorem reg_sum {L : Type} (S : Finset L) {F : L → Space A I →ₗ[ℂ_[2]] Space B J}
    (h : ∀ i, Regular (F i)) : Regular (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Regular.zero
  | @insert i S hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem zero_at_support {F : Space A I →ₗ[ℂ_[2]] Space B J} (hF : Regular F)
    (x : Space A I) (h : ∀ a u, (x a).val u ≠ 0 → F (embed _ _ (atom a u)) = 0) :
    F x = 0 := by
  obtain ⟨r,x,rfl⟩ := stage_exists x
  obtain ⟨s,U,hU⟩ := hF r
  suffices he : U x = 0 by rw [← hU,he,map_zero]
  have h0 (a : A) (u : Index I) (hx : x a u ≠ 0) : U (Pi.single a (basic 2 r u)) = 0 := by
    apply insert_injective s
    rw [map_zero,← enter_atom,hU,insert_enter]
    exact h a u hx
  rw [← Finset.univ_sum_single x,map_sum]
  refine sum_eq_zero fun a _ => ?_
  let L := U.comp (ContinuousLinearMap.single ℂ_[2] (fun _ : A => TSeries 2 I r) a)
  have hs := (WeightedC0.hasSum_single (x a)).mapL L
  have he (u : Index I) : L (WeightedC0.single (w:=rad 2 r) u (x a u)) = 0 := by
    by_cases hu : x a u = 0
    · rw [hu,WeightedC0.single_zero,map_zero]
    have hx : WeightedC0.single (p:=2) (w:=rad 2 r) u (x a u) = (x a u) • basic 2 r u := by
      rw [basic,← WeightedC0.single_smul,mul_one]
    rw [hx,map_smul]
    change x a u • U (Pi.single a (basic 2 r u)) = 0
    rw [h0 a u hu,smul_zero]
  have ht : L (x a) = 0 := by
    rw [← hs.tsum_eq]
    simp only [he,tsum_zero]
  exact ht

theorem regular_on_support {F G : Space A I →ₗ[ℂ_[2]] Space B J} (hF : Regular F)
    (hG : Regular G) (x : Space A I)
    (h : ∀ a u, (x a).val u ≠ 0 → F (embed _ _ (atom a u)) = G (embed _ _ (atom a u))) :
    F x = G x := by
  have hh : Regular (F-G) := by
    convert hF.add (hG.smul (-1)) using 1
    ext z b
    simp [sub_eq_add_neg]
  exact sub_eq_zero.mp (zero_at_support hh x fun a u hu => sub_eq_zero.mpr (h a u hu))

end Gysin

end ChowlaAndTwinPrimeOverFqT.Pole

end
end

/- FlagIndex -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

abbrev Flag := {p : RowSet K × RowSet K // Valid n A.β A.γ p.1 p.2}
def site (w : A.Flag) : A.FaceT := ⟨w.val.1,w.property.1⟩
def slots (w : A.Flag) := w.val.2.image (A.chart (A.site w)).pl

def pos (w : A.Flag) (m : Index Unit) : Index (Var n)
  | none => m ()
  | some i => if i ∈ A.slots w then 1 else 0

def mark (w : A.Flag) (a : MonicBase.Tag N) : A.Tag :=
  (A.site w,a,A.axes (A.site w))

theorem plMono (s : A.FaceT) : StrictMonoOn (A.chart s).pl (s.val : Set _) := by
  intro j hj k hk hjk
  have h := (A.chart s).mono hj hk hjk
  rw [(A.chart s).place_eq _ hj,(A.chart s).place_eq _ hk] at h
  exact (WithBot.coe_lt_coe (a:=(A.chart s).pl j) (b:=(A.chart s).pl k)).mp h

theorem axes_card (s : A.FaceT) : (A.axes s).card = s.val.card :=
  card_image_of_injOn (A.plMono s).injOn

theorem mem_slots (w : A.Flag) {j : Fin K} (hj : j ∈ w.val.1) :
    (A.chart (A.site w)).pl j ∈ A.slots w ↔ j ∈ w.val.2 := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  exact (A.plMono (A.site w)).injOn (w.property.2.1 hi) hj he ▸ hi

def recover (s : A.FaceT) (u : Index (Var n)) : RowSet K :=
  s.val.filter (fun j => u (some ((A.chart s).pl j)) = 1)

theorem recover_pos (w : A.Flag) (m : Index Unit) :
    A.recover (A.site w) (A.pos w m) = w.val.2 := by
  ext j
  rw [recover,mem_filter]
  constructor
  · intro h
    simpa [pos,A.mem_slots w h.1] using h.2
  · intro h
    exact ⟨w.property.2.1 h,by simp [pos,A.mem_slots w (w.property.2.1 h),h]⟩

theorem recover_flag (w v : A.Flag) (a : MonicBase.Tag N) (m : Index Unit)
    (hs : A.mark v a = A.mark w a) (hp : A.pos v m = A.pos w m) : v = w := by
  have h : A.site v = A.site w := congrArg Prod.fst hs
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val h
  · rw [← A.recover_pos v m,← A.recover_pos w m,h,hp]

theorem finite_flag {x : A.FormsD} (hx : A.finite x)
    (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n)) (u : Index (Var n))
    (h : (x (s,a,T)).val u ≠ 0) :
    ∃ w : A.Flag, A.mark w a = (s,a,T) ∧ A.pos w (fun _ => u none) = u := by
  obtain ⟨hm,rfl,hz⟩ := hx s a T u h
  have hv : Valid n A.β A.γ s.val (A.recover s u) := by
    refine ⟨s.property,filter_subset _ _,fun j hj hg => ?_⟩
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hlim := (hm j hj).2
    simp [he,limit,hg] at hlim
  let w : A.Flag := ⟨(s.val,A.recover s u),hv⟩
  refine ⟨w,rfl,?_⟩
  funext i
  cases i with
  | none => rfl
  | some i =>
    rw [pos]
    by_cases hi : i ∈ A.axes s
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have he := A.mem_slots w (j:=j) hj
      change (A.chart s).pl j ∈ A.slots w ↔ j ∈ A.recover s u at he
      have hlim := (hm j hj).2
      have hb : A.limit j ≤ 1 := by unfold limit; split <;> decide
      simp only [he,recover,mem_filter,hj,true_and]
      split <;> omega
    · have he : i ∉ A.slots w :=
        fun h => hi (image_mono (A.chart (A.site w)).pl w.property.2.1 h)
      exact (ite_eq_right he).trans (hz i hi).symm


theorem pos_size (w : A.Flag) (m : Index Unit) : total (A.pos w m) ≤ total m + n := by
  have h : ∑ i : Fin n, A.pos w m (some i) ≤ ∑ _i : Fin n, 1 := by
    apply sum_le_sum
    intro i _
    rw [pos]
    split <;> simp
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  rw [total,Fintype.sum_option]
  simpa [total,pos] using Nat.add_le_add_left h (m ())

theorem mark_size (u : Index (Var n)) :
    total (fun _ : Unit => u none) ≤ total u := by
  simp [total,Fintype.sum_option]

theorem slope_diff (j : Fin K) (i : Fin n) :
    pderiv (some i) (A.L j) = C (A.slope j i) := by
  simp [L,eqn,slope,map_sum,Derivation.leibniz,pderiv_X,Pi.single_apply]

theorem pole_row (s : A.FaceT) {j : Fin K} (h : j ∈ s.val) :
    (A.chart s).a ((A.chart s).pl j) = A.slope j := by
  funext i
  apply MvPolynomial.C_injective (σ:=Var n)
  rw [← (A.chart s).dL,← (A.chart s).place_eq j h,(A.chart s).corr _ h]
  exact A.slope_diff j i

theorem pole_word (s : A.FaceT) : word (A.chart s).a (A.axes s) = word A.slope s.val := by
  suffices ∀ S : RowSet K, S ⊆ s.val →
      word (A.chart s).a (S.image (A.chart s).pl) = word A.slope S from this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on_min with
  | empty => simp [word,blade]
  | insert j S h ih =>
    intro hs
    have hj := hs (mem_insert_self ..)
    have he : ∀ i ∈ S.image (A.chart s).pl, (A.chart s).pl j < i := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact A.plMono s hj (hs (mem_insert_of_mem hk)) (h k hk)
    unfold word
    rw [image_insert,blade_min _ he,blade_min _ h,A.pole_row _ hj]
    exact congrArg (up (A.slope j)) (ih (Subset.trans (subset_insert ..) hs))

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagPack -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

abbrev Fib (N : ℕ) := Space (MonicBase.Tag N) Unit
abbrev FibP (N : ℕ) := Poly (MonicBase.Tag N) Unit

def insP (w : A.Flag) : FibP N →ₗ[ℂ_[2]] A.FormsP :=
  columns (fun a m => atom (A.mark w a) (A.pos w m))

theorem ins_tame (w : A.Flag) : TameMap (A.insP w) := by
  apply columns_tame (r:=1) (s:=n+1) (p:=0)
  intro a m b
  rw [insP,columns_atom]
  apply (atom_tame _ _ _).mono
  · simp
  · have := A.pos_size w m
    omega

def ins (w : A.Flag) : Fib N →ₗ[ℂ_[2]] A.FormsD := (A.ins_tame w).extend

theorem ins_regular (w : A.Flag) : Regular (A.ins w) := (A.ins_tame w).regular

theorem ins_atom (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    A.ins w (embed _ _ (atom a m)) = embed _ _ (atom (A.mark w a) (A.pos w m)) := by
  rw [ins,TameMap.extend_embed,insP,columns_atom]

def pickP (w : A.Flag) : A.FormsP →ₗ[ℂ_[2]] FibP N :=
  columns fun b u => if b = A.mark w b.2.1 ∧ u = A.pos w (fun _ => u none)
    then atom b.2.1 (fun _ => u none) else 0

theorem pick_tame (w : A.Flag) : TameMap (A.pickP w) := by
  apply columns_tame (r:=1) (s:=1) (p:=0)
  intro a m b
  rw [pickP,columns_atom]
  split
  · apply (atom_tame _ _ _).mono
    · simp
    · have := mark_size m
      omega
  · exact Tame.zero (by positivity)

def pick (w : A.Flag) : A.FormsD →ₗ[ℂ_[2]] Fib N := (A.pick_tame w).extend

theorem pick_regular (w : A.Flag) : Regular (A.pick w) := (A.pick_tame w).regular

theorem pick_pos (w v : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    A.pick w (embed _ _ (atom (A.mark v a) (A.pos v m))) =
      if v = w then embed _ _ (atom a m) else 0 := by
  rw [pick,TameMap.extend_embed,pickP,columns_atom]
  have hm : (fun _ : Unit => A.pos v m none) = m := by funext i; cases i; rfl
  have ha : (A.mark v a).2.1 = a := rfl
  rw [hm,ha]
  split
  · next h => rw [ite_eq_left (A.recover_flag w v a m h.1 h.2)]
  · next h =>
      rw [map_zero,ite_eq_right]
      exact fun he => h (by rw [he]; exact ⟨rfl,rfl⟩)

theorem pick_ins (w v : A.Flag) (x : Fib N) :
    A.pick w (A.ins v x) = if v = w then x else 0 := by
  by_cases hv : v = w
  · rw [ite_eq_left hv]
    refine DFunLike.congr_fun (Regular.ext ((A.pick_regular w).comp (A.ins_regular v))
      Regular.id ?_) x
    intro a m
    rw [LinearMap.comp_apply,ins_atom,pick_pos,ite_eq_left hv,LinearMap.id_apply]
  · rw [ite_eq_right hv]
    refine DFunLike.congr_fun (Regular.ext ((A.pick_regular w).comp (A.ins_regular v))
      Regular.zero ?_) x
    intro a m
    rw [LinearMap.comp_apply,ins_atom,pick_pos,ite_eq_right hv,LinearMap.zero_apply]

def collect (f : Incidence.ArrayF K (Fib N)) : A.FormsD :=
  ∑ w : A.Flag, A.ins w (f w.val.1 w.val.2)

def readBack (x : A.FormsD) : Incidence.ArrayF K (Fib N) :=
  fun S T => if h : Valid n A.β A.γ S T then A.pick ⟨(S,T),h⟩ x else 0

theorem collect_pick (f : Incidence.ArrayF K (Fib N)) (w : A.Flag) :
    A.pick w (A.collect f) = f w.val.1 w.val.2 := by
  rw [collect,map_sum]
  simp only [pick_ins,sum_ite_eq',mem_univ,ite_true]

theorem readBack_apply (w : A.Flag) (x : A.FormsD) :
    A.readBack x w.val.1 w.val.2 = A.pick w x := by
  rw [readBack,dite_eq_left w.property]

theorem finite_expand (x : A.FormsD) (hx : A.finite x) :
    A.collect (A.readBack x) = x := by
  let F : A.Flag → Module.End ℂ_[2] A.FormsD := fun w => (A.ins w).comp (A.pick w)
  have h : Regular (∑ w : A.Flag, F w) :=
    reg_sum _ fun w => (A.ins_regular w).comp (A.pick_regular w)
  have he : (∑ w : A.Flag, F w) x = LinearMap.id (R:=ℂ_[2]) x := by
    apply regular_on_support h Regular.id
    rintro ⟨s,a,T⟩ u hu
    obtain ⟨v,hv,hm⟩ := A.finite_flag hx s a T u hu
    generalize h1 : (fun _ : Unit => u none) = m at hm
    rw [← hm,← hv,LinearMap.sum_apply,LinearMap.id_apply,sum_eq_single_of_mem v (mem_univ _)]
    · rw [show F v = _ from rfl,LinearMap.comp_apply,pick_pos,ite_eq_left rfl,ins_atom]
    intro w _ hw
    simp only [F,LinearMap.comp_apply,pick_pos,ite_eq_right (Ne.symm hw),map_zero]
  simpa only [collect,F,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply,
    readBack_apply] using he

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagValue -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def oneDir (n : ℕ) (m : Index Unit) : Index (Var n)
  | none => m ()
  | some _ => 0

theorem free_pos (w : A.Flag) (m : Index Unit) :
    A.free (A.site w) (A.pos w m) = oneDir n m := by
  funext i
  cases i with
  | none => simp [free,pos,oneDir]
  | some i =>
    by_cases hi : i ∈ A.axes (A.site w)
    · simp [free,hi,oneDir]
    have h : i ∉ A.slots w := fun h => hi (image_mono (A.chart (A.site w)).pl w.property.2.1 h)
    simp [free,hi,oneDir,pos,h]

def orderFlag (w : A.Flag) (j : Fin K) : ℕ :=
  if j ∈ w.val.1 then (if j ∈ w.val.2 then 1 else 0) + 1 else 0

theorem pole_pos (w : A.Flag) (m : Index Unit) :
    A.pole (A.site w) (A.pos w m) = A.orderFlag w := by
  funext j
  by_cases hj : j ∈ w.val.1
  · simp [pole,orderFlag,show j ∈ (A.site w).val from hj,pos,A.mem_slots w hj,hj]
  · simp [pole,orderFlag,show j ∉ (A.site w).val from hj,hj]

def valFlag (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) : Rat n :=
  A.base.entry none a (oneDir n m) / put (multi A.L (A.orderFlag w))

theorem scalar_pos (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    A.scalar (A.site w) a (A.pos w m) = A.valFlag w a m := by
  rw [scalar,free_pos,pole_pos,valFlag]

theorem show_pos (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    A.unpack (atom (A.mark w a) (A.pos w m)) =
      simple (word A.slope w.val.1) (A.valFlag w a m) := by
  rw [mark,unpack_atom,pole_word,scalar_pos]
  rfl

theorem base_mono (a : MonicBase.Tag N) (m : Index Unit) :
    multi (X (R:=ℂ_[2])) (MonicBase.idx none a (oneDir n m)) =
      X none ^ MonicBase.idx none a (oneDir n m) none := by
  cases a <;> simp [multi,Fintype.prod_option,MonicBase.idx,oneDir]

theorem base_constant (a : MonicBase.Tag N) (m : Index Unit) (i : Fin n) :
    Ratio.diff (some i) (A.base.entry none a (oneDir n m)) = 0 := by
  have ht : pderiv (some i) (A.base.atVar none) = 0 := by
    rw [MonicBase.atVar,Polynomial.aeval_eq_sum_range,map_sum]
    refine sum_eq_zero fun l _ => ?_
    simp [Derivation.leibniz_pow,pderiv_X]
  rw [MonicBase.entry,base_mono,Derivation.leibniz_div,Ratio.pow_rule _ _ (A.base.put_ne none),
    Ratio.apply_put,Ratio.apply_put,ht]
  simp [Derivation.leibniz_pow,pderiv_X]

def diag (w : A.Flag) (j : Fin K) (x : Rat n) : Rat n :=
  -((A.orderFlag w j : Rat n) * (x / put (A.L j)))

theorem val_diff (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) (i : Fin n) :
    Ratio.diff (some i) (A.valFlag w a m) =
      ∑ j, A.slope j i • A.diag w j (A.valFlag w a m) := by
  have hb : Ratio.diff (some i) (A.base.entry none a (oneDir n m)) =
      0 * A.base.entry none a (oneDir n m) := by rw [base_constant,zero_mul]
  rw [valFlag,quot_rule _ (A.multi_ne _) hb (Ratio.multi_rule _ _ A.L_ne _),
    zero_sub,neg_mul,Finset.sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [A.slope_diff,Ratio.putC,diag,Algebra.smul_def]
  ring

def flagWeight (j : Fin K) : ℂ_[2] := -(dworkGamma 2 * A.γ j)

theorem potential_diff (i : Fin n) (x : Rat n) :
    (dworkGamma 2 • Ratio.diff (some i) A.potential) * x =
      ∑ j, A.slope j i • A.flagWeight j • (x / (put (A.L j))^2) := by
  rw [potential,map_sum,Finset.smul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Derivation.map_smul,← one_div,Derivation.leibniz_div,Ratio.apply_put,
    A.slope_diff,Ratio.putC,flagWeight]
  rw [show Ratio.diff (p:=2) (some i) 1 = 0 by simp]
  simp only [smul_eq_mul,Algebra.smul_def,map_neg,map_mul]
  ring

theorem flag_delta (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    A.delta (simple (word A.slope w.val.1) (A.valFlag w a m)) =
      ∑ j, simple (up (A.slope j) (word A.slope w.val.1))
        (A.flagWeight j • (A.valFlag w a m / (put (A.L j))^2)) := by
  rw [delta,exterior_simple]
  simp only [conn,twist_at,val_diff,potential_diff,map_add,map_sum,sum_add_distrib]
  rw [sum_comm,sum_comm (f:=fun (i : Fin n) (j : Fin K) =>
    simple (wedge 2 i (word A.slope w.val.1))
      (A.slope j i • A.flagWeight j • (A.valFlag w a m / (put (A.L j))^2)))]
  simp only [← simple_up]
  suffices h : ∑ j, simple (up (A.slope j) (word A.slope w.val.1))
      (A.diag w j (A.valFlag w a m)) = 0 by rw [h,zero_add]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ w.val.1
  · rw [up_kill _ hj,simple_zero]
  · simp [diag,orderFlag,hj]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagEdge -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

theorem flagWeight_ne (j : Fin K) (h : A.γ j ≠ 0) : A.flagWeight j ≠ 0 := by
  rw [flagWeight]
  exact neg_ne_zero.mpr (mul_ne_zero (by rw [← norm_pos_iff,norm_dworkGamma]; positivity) h)

def raises (w : A.Flag) (j : Fin K) :=
  j ∉ w.val.1 ∧ Valid n A.β A.γ (insert j w.val.1) (insert j w.val.2)

def succFlag (w : A.Flag) (j : Fin K) (h : A.raises w j) : A.Flag :=
  ⟨(insert j w.val.1,insert j w.val.2),h.2⟩

def predFlag (w : A.Flag) (j : Fin K) : A.Flag :=
  ⟨(w.val.1.erase j,w.val.2.erase j),Incidence.erase w.property j⟩

theorem pred_succ (w : A.Flag) (j : Fin K) (h : A.raises w j) :
    A.predFlag (A.succFlag w j h) j = w := by
  have ht : j ∉ w.val.2 := fun hj => h.1 (w.property.2.1 hj)
  exact Subtype.ext (Prod.ext (erase_insert h.1) (erase_insert ht))

theorem raises_pred (w : A.Flag) (j : Fin K) (h : j ∈ w.val.2) :
    A.raises (A.predFlag w j) j := by
  refine ⟨notMem_erase _ _,?_⟩
  change Valid _ _ _ (insert j (w.val.1.erase j)) (insert j (w.val.2.erase j))
  rw [insert_erase (w.property.2.1 h),insert_erase h]
  exact w.property

theorem succ_pred (w : A.Flag) (j : Fin K) (h : j ∈ w.val.2) :
    A.succFlag (A.predFlag w j) j (A.raises_pred w j h) = w :=
  Subtype.ext (Prod.ext (insert_erase (w.property.2.1 h)) (insert_erase h))

def edgeEquiv (j : Fin K) :
    {w : A.Flag // A.raises w j} ≃ {w : A.Flag // j ∈ w.val.2} where
  toFun z := ⟨A.succFlag z.val j z.property,mem_insert_self ..⟩
  invFun z := ⟨A.predFlag z.val j,A.raises_pred _ _ z.property⟩
  left_inv z := Subtype.ext (A.pred_succ _ _ z.property)
  right_inv z := Subtype.ext (A.succ_pred _ _ z.property)

theorem succ_order (w : A.Flag) (j : Fin K) (h : A.raises w j) :
    A.orderFlag (A.succFlag w j h) = A.orderFlag w + bit j + bit j := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [orderFlag,succFlag,bit_at,h.1]
  · simp [orderFlag,succFlag,bit_at,hk]

theorem succ_val (w : A.Flag) (j : Fin K) (h : A.raises w j)
    (a : MonicBase.Tag N) (m : Index Unit) :
    A.valFlag (A.succFlag w j h) a m = A.valFlag w a m / (put (A.L j))^2 := by
  rw [valFlag,valFlag,succ_order,multi_add,multi_add,multi_bit,map_mul,map_mul,
    mul_assoc,← pow_two,div_div]

theorem no_raise (w : A.Flag) (j : Fin K) (h : ¬A.raises w j) (x : Rat n) :
    simple (up (A.slope j) (word A.slope w.val.1)) (A.flagWeight j • x) = 0 := by
  by_cases hg : A.γ j = 0
  · simp [flagWeight,hg]
  by_cases hi : A.β j ∈ w.val.1.image A.β
  · obtain ⟨k,hk,he⟩ := mem_image.mp hi
    have hsk : A.slope j = A.slope k := by funext i; simp [slope,he]
    rw [hsk,up_kill _ hk,simple_zero]
  have hl : n ≤ w.val.1.card := not_lt.mp fun hl => h
    ⟨fun hj => hi (mem_image_of_mem _ hj),Incidence.grow w.property hl hi hg⟩
  have hz : up (A.slope j) (word A.slope w.val.1) = 0 := by
    funext S
    have hs : S.card ≤ n := by simpa using card_le_univ S
    exact up_level (word_level A.slope w.val.1) (A.slope j) S (by omega)
  rw [hz,simple_zero]

def outP (w : A.Flag) (j : Fin K) (a : MonicBase.Tag N) (m : Index Unit) : A.FormsP :=
  if h : A.raises w j then
    Incidence.edgeCoeff A.flagWeight w.val.1 j •
      atom (A.mark (A.succFlag w j h) a) (A.pos (A.succFlag w j h) m)
  else 0

theorem unpack_out (w : A.Flag) (j : Fin K) (a : MonicBase.Tag N) (m : Index Unit) :
    A.unpack (A.outP w j a m) = simple (up (A.slope j) (word A.slope w.val.1))
      (A.flagWeight j • (A.valFlag w a m / (put (A.L j))^2)) := by
  rw [outP]
  split
  · next h =>
      rw [map_smul,show_pos,up_word _ h.1,simple_smul,map_smul,smul_smul,
        succ_val,Incidence.edgeCoeff]
      rfl
  · next h => rw [map_zero,A.no_raise w j h]

theorem out_D (H : A.Comparison) (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    H.D (atom (A.mark w a) (A.pos w m)) = ∑ j, A.outP w j a m := by
  apply H.inj
  rw [H.unpack_D,show_pos,flag_delta,map_sum]
  exact sum_congr rfl fun _ _ => (A.unpack_out _ _ _ _).symm

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagDiff -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def stepFlag (w : A.Flag) (j : Fin K) : Fib N →ₗ[ℂ_[2]] A.FormsD :=
  if h : A.raises w j then Incidence.edgeCoeff A.flagWeight w.val.1 j • A.ins (A.succFlag w j h)
  else 0

theorem step_regular (w : A.Flag) (j : Fin K) : Regular (A.stepFlag w j) := by
  rw [stepFlag]
  split
  · exact (A.ins_regular _).smul _
  · exact Regular.zero

theorem step_atom (w : A.Flag) (j : Fin K) (a : MonicBase.Tag N) (m : Index Unit) :
    A.stepFlag w j (embed _ _ (atom a m)) = embed _ _ (A.outP w j a m) := by
  rw [stepFlag,outP]
  split
  · rw [LinearMap.smul_apply,ins_atom,map_smul]
  · rw [map_zero,LinearMap.zero_apply]

theorem diff_ins (H : A.Comparison) (w : A.Flag) (x : Fib N) :
    H.tame.extend (A.ins w x) = ∑ j, A.stepFlag w j x := by
  have he : H.tame.extend.comp (A.ins w) = ∑ j, A.stepFlag w j := by
    apply Regular.ext (H.tame.regular.comp (A.ins_regular w)) (reg_sum _ (A.step_regular w))
    intro a m
    rw [LinearMap.comp_apply,ins_atom,TameMap.extend_embed,out_D,map_sum,LinearMap.sum_apply]
    exact sum_congr rfl fun _ _ => (A.step_atom _ _ _ _).symm
  rw [← LinearMap.comp_apply,he,LinearMap.sum_apply]

theorem sum_on_set {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) (h : ∀ i, ¬p i → f i = 0) :
    ∑ i, f i = ∑ i : {j // p j}, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  rw [sum_eq_zero (s:=univ (α:={i // ¬p i})) (fun i _ => h i.val i.property),add_zero]

theorem diff_row (f : Incidence.ArrayF K (Fib N)) (j : Fin K) :
    ∑ w : A.Flag, A.stepFlag w j (f w.val.1 w.val.2) =
      ∑ v : A.Flag, if j ∈ v.val.2 then
        A.ins v (Incidence.edgeCoeff A.flagWeight v.val.1 j • f (v.val.1.erase j) (v.val.2.erase j))
          else 0 := by
  rw [sum_on_set (fun w : A.Flag => A.raises w j) _
      (fun w hw => by rw [stepFlag,dite_eq_right hw,LinearMap.zero_apply]),
      sum_on_set (fun v : A.Flag => j ∈ v.val.2) _ (fun v hv => ite_eq_right hv)]
  apply Fintype.sum_equiv (A.edgeEquiv j)
  rintro ⟨w,hw⟩
  rw [stepFlag,dite_eq_left hw,LinearMap.smul_apply,ite_eq_left ((A.edgeEquiv j) ⟨w,hw⟩).property,map_smul]
  dsimp only [edgeEquiv,Equiv.coe_fn_mk]
  have ht : j ∉ w.val.2 := fun hj => hw.1 (w.property.2.1 hj)
  simp only [succFlag,Incidence.edgeCoeff,sgn_insert,erase_insert hw.1,erase_insert ht]

theorem diff_collect (H : A.Comparison) (f : Incidence.ArrayF K (Fib N)) :
    H.tame.extend (A.collect f) = A.collect (Incidence.delta A.flagWeight f) := by
  rw [collect,map_sum,collect]
  simp only [diff_ins]
  rw [sum_comm]
  simp only [diff_row]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [Incidence.delta,map_sum,← sum_filter]
  simp

theorem sq_extend (H : A.Comparison) (x : A.FormsD) :
    H.tame.extend (H.tame.extend x) = 0 := by
  refine DFunLike.congr_fun (Regular.ext (H.tame.regular.comp H.tame.regular)
    Regular.zero ?_) x
  intro a m
  rw [LinearMap.comp_apply,TameMap.extend_embed,TameMap.extend_embed,H.sq,map_zero,
    LinearMap.zero_apply]

theorem reduceToFlags (H : A.Comparison)
    (hfree : ∀ x, A.low x → H.tame.extend x = 0 → ∃ y, A.finite (x - H.tame.extend y))
    (x : A.FormsD) (hx : H.tame.extend x = 0) :
    ∃ (f : Incidence.ArrayF K (Fib N)) (y : A.FormsD),
      x = A.collect f + H.tame.extend y ∧
      ∀ S T, Valid n A.β A.γ S T → Incidence.delta A.flagWeight f S T = 0 := by
  obtain ⟨a,ha⟩ := H.high_reduce x hx
  obtain ⟨b,hb⟩ := hfree _ ha (by rw [map_sub,hx,sq_extend,sub_zero])
  let y := a+b
  have hfin : A.finite (x - H.tame.extend y) := by rwa [show y = a+b from rfl,map_add,← sub_sub]
  let f := A.readBack (x-H.tame.extend y)
  have he : A.collect f = x - H.tame.extend y := A.finite_expand _ hfin
  refine ⟨f,y,by rw [he,sub_add_cancel],?_⟩
  intro S T hv
  let w : A.Flag := ⟨(S,T),hv⟩
  change Incidence.delta A.flagWeight f w.val.1 w.val.2 = 0
  rw [← A.collect_pick (Incidence.delta A.flagWeight f) w,← A.diff_collect H,he,map_sub,hx,A.sq_extend,sub_zero,map_zero]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagMonic -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def enterBase (n : ℕ) : Pol 2 Unit →ₐ[ℂ_[2]] RingPoly n := rename (fun _ => none)

def enterField (n : ℕ) : FieldOf 2 Unit →+* Rat n :=
  IsFractionRing.map (j:=(enterBase n).toRingHom)
    (rename_injective _ (fun _ _ _ => Subsingleton.elim _ _))

theorem enter_put (p : Pol 2 Unit) :
    enterField n (put p) = put (enterBase n p) := by
  change IsFractionRing.map _ (algebraMap (Pol 2 Unit) (FieldOf 2 Unit) p) =
    algebraMap (RingPoly n) (Rat n) (enterBase n p)
  unfold IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl

theorem enter_smul (a : ℂ_[2]) (x : FieldOf 2 Unit) :
    enterField n (a • x) = a • enterField n x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,← Ratio.putC,enter_put,enterBase,rename_C,
    Ratio.putC]

def sendP (w : A.Flag) : FibP N →ₗ[ℂ_[2]] MonicBase.V N (Var n) :=
  columns (fun a m => atom a (A.pos w m))

def anchor (w : A.Flag) : RingPoly n := multi X (A.pos w 0)

theorem enter_mono (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    multi (X (R:=ℂ_[2])) (MonicBase.idx none a (A.pos w m)) =
      A.anchor w * enterBase n (multi X (MonicBase.idx () a m)) := by
  cases a <;> simp [anchor,multi,MonicBase.idx,pos,Fintype.prod_option,enterBase,mul_comm]

theorem enter_entry (w : A.Flag) (a : MonicBase.Tag N) (m : Index Unit) :
    A.base.entry none a (A.pos w m) =
      put (A.anchor w) * enterField n (A.base.entry () a m) := by
  have he : enterBase n (A.base.atVar ()) = A.base.atVar none := by
    simp [MonicBase.atVar,Polynomial.aeval_eq_sum_range,enterBase]
  have hd : MonicBase.den none a (A.pos w m) = MonicBase.den () a m := by cases a <;> rfl
  rw [MonicBase.entry,MonicBase.entry,enter_mono,map_mul,map_div₀,map_pow,
    enter_put,enter_put,he,hd,mul_div_assoc]

theorem send_join (w : A.Flag) (f : FibP N) :
    A.base.join none (A.sendP w f) = put (A.anchor w) * enterField n (A.base.join () f) := by
  change ((A.base.join none).comp (A.sendP w)) f = _
  rw [on_columns,on_columns (A.base.join ())]
  simp only [LinearMap.comp_apply,sendP,columns_atom,MonicBase.join_atom,enter_entry,map_sum,
    enter_smul,Finset.mul_sum,mul_smul_comm]

theorem send_mul (w : A.Flag) (f : FibP N) :
    A.sendP w (A.base.mul () (X ()) f) = A.base.mul none (X none) (A.sendP w f) := by
  apply A.base.join_inj none
  rw [send_join,MonicBase.join_mul,MonicBase.join_mul,send_join,map_mul,enter_put,
    enterBase,rename_X,mul_left_comm]

def injS (s : A.FaceT) : MonicBase.V N (Var n) →ₗ[ℂ_[2]] A.ScalarP where
  toFun f p := if p.1 = s then f p.2 else 0
  map_add' f g := by funext p; by_cases h : p.1 = s <;> simp [h]
  map_smul' a f := by funext p; by_cases h : p.1 = s <;> simp [h]

theorem injS_atom (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.injS s (atom a u) = atom (s,a) u := by
  funext p
  change (if p.1 = s then atom a u p.2 else 0) = _
  rcases p with ⟨t,b⟩
  by_cases h : t = s <;> simp [atom,Pi.single_apply,h]

theorem mulTP_injS (s : A.FaceT) (f : MonicBase.V N (Var n)) :
    A.mulTP (A.injS s f) = A.injS s (A.base.mul none (X none) f) := by
  funext p
  change A.base.mul none (X none) (fun a => if p.1 = s then f a else 0) p.2 =
    if p.1 = s then A.base.mul none (X none) f p.2 else 0
  by_cases h : p.1 = s
  · simp [h]
  simp only [ite_eq_right h]
  change A.base.mul none (X none) 0 p.2 = 0
  rw [map_zero,Pi.zero_apply]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagStatement -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

variable (H : A.Comparison)

def diffScalar (i : Fin n) : Module.End ℂ_[2] A.ScalarD := (H.coeff_tame i).extend

def GeneratedScalar (R : ℕ) : Prop :=
  ∃ L : Fin R → Space (MonicBase.Tag N) Unit →ₗ[ℂ_[2]] A.ScalarD,
    (∀ i, Regular (L i)) ∧
    (∀ i x, L i ((A.base.baseD ()).mul (X ()) x) = A.mulT (L i x)) ∧
    ∀ x : A.ScalarD, ∃ (c : Fin R → Space (MonicBase.Tag N) Unit) (y : Form (Fin n) A.ScalarD),
      x = (∑ i, L i (c i)) + exterior (A.diffScalar H) y univ

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagLow -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

theorem exterior_at (D : Fin n → Module.End ℂ_[2] A.ScalarD)
    (x : Form (Fin n) A.ScalarD) (S : Finset (Fin n)) :
    exterior D x S = ∑ i ∈ S, sgn 2 S i • D i (x (S.erase i)) := by
  simp only [exterior,LinearMap.sum_apply,Finset.sum_apply]
  change (∑ i, if i ∈ S then sgn 2 S i • D i (x (S.erase i)) else 0) = _
  rw [← sum_filter]
  simp

theorem exterior_trim (D : Fin n → Module.End ℂ_[2] A.ScalarD)
    (x : Form (Fin n) A.ScalarD) (S : Finset (Fin n)) :
    exterior D (fun T => if T.card + 1 = n then 0 else x T) S =
      if S = univ then 0 else exterior D x S := by
  rw [A.exterior_at,A.exterior_at]
  by_cases hs : S = univ
  · rw [ite_eq_left hs]
    refine sum_eq_zero fun i hi => ?_
    have he : (S.erase i).card + 1 = n := by
      rw [card_erase_add_one hi,hs,card_univ,Fintype.card_fin]
    rw [ite_eq_left he,map_zero,smul_zero]
  rw [ite_eq_right hs]
  refine sum_congr rfl fun i hi => ?_
  have he : (S.erase i).card + 1 ≠ n := by
    rw [card_erase_add_one hi]
    have hlt : S.card < n := by simpa using card_lt_card (ssubset_univ_iff.mpr hs)
    exact hlt.ne
  rw [ite_eq_right he]

def output (H : A.Comparison) (w : A.Flag) (T : Finset (Fin n)) :
    Fib N →ₗ[ℂ_[2]] A.ScalarD :=
  ((LinearMap.proj T).comp H.form.toLinearMap).comp (A.ins w)

theorem output_regular (H : A.Comparison) (w : A.Flag) (T : Finset (Fin n)) :
    Regular (A.output H w T) := (H.form_regular T).comp (A.ins_regular w)

theorem output_atom (H : A.Comparison) (w : A.Flag) (T : Finset (Fin n))
    (a : MonicBase.Tag N) (m : Index Unit) :
    A.output H w T (embed _ _ (atom a m)) =
      word A.slope w.val.1 T • embed _ _ (atom (A.site w,a) (A.pos w m)) := by
  change H.form (A.ins w _) T = _
  rw [ins_atom,mark,H.form_atom,simple_at,pole_word]
  rfl

theorem output_zero (H : A.Comparison) (w : A.Flag) (T : Finset (Fin n))
    (h : T.card ≠ w.val.1.card) : A.output H w T = 0 := by
  apply Regular.ext (A.output_regular H w T) Regular.zero
  intro a m
  rw [output_atom,word_level A.slope w.val.1 T h,zero_smul,LinearMap.zero_apply]

theorem out_collect (H : A.Comparison) (f : Incidence.ArrayF K (Fib N))
    (T : Finset (Fin n)) :
    H.form (A.collect f) T = ∑ w : A.Flag, A.output H w T (f w.val.1 w.val.2) := by
  change H.form.toLinearMap (A.collect f) T = _
  rw [collect,map_sum H.form.toLinearMap,Finset.sum_apply]
  rfl

theorem collect_low (H : A.Comparison)
    (ha : n ≤ ((univ.filter (fun j => A.γ j ≠ 0)).image A.β).card)
    (hfree : ∀ x, A.low x → H.tame.extend x = 0 → ∃ y, A.finite (x - H.tame.extend y)) :
    GD.Low (A.diffScalar H) := by
  intro f hf hc
  let x := H.form.symm f
  have hfx : H.form x = f := H.form.apply_symm_apply _
  have hx : H.tame.extend x = 0 := by
    apply H.form.injective
    rw [H.chain,LinearEquiv.map_zero,hfx]
    exact hc
  obtain ⟨c,y,hy,hc⟩ := A.reduceToFlags H hfree x hx
  obtain ⟨g,hg⟩ := Incidence.below n _ _ _ A.flagWeight_ne ha c hc
  let z := H.form (A.collect g + y)
  have hz (S : Finset (Fin n)) (hs : S ≠ univ) :
      exterior (A.diffScalar H) z S = f S := by
    change exterior (fun i => (H.coeff_tame i).extend) (H.form _) S = _
    rw [← H.chain,map_add,diff_collect,← hfx,hy,LinearEquiv.map_add,LinearEquiv.map_add,Pi.add_apply,Pi.add_apply,
      out_collect,out_collect]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    by_cases h : S.card = w.val.1.card
    · have hlt : w.val.1.card < n := by
        rw [← h]
        simpa using card_lt_card (ssubset_univ_iff.mpr hs)
      rw [hg _ _ w.property hlt]
    rw [A.output_zero H w S h,LinearMap.zero_apply,LinearMap.zero_apply]
  refine ⟨fun S => if S.card + 1 = n then 0 else z S,?_⟩
  funext S
  rw [A.exterior_trim]
  split
  · next h => rw [h,hf]
  · next h => exact hz S h

theorem top_closed (H : A.Comparison) (x : A.ScalarD) :
    exterior (A.diffScalar H) (Pi.single univ x) = 0 := by
  funext S
  rw [A.exterior_at]
  refine sum_eq_zero fun i _ => ?_
  have hne : S.erase i ≠ univ := fun h =>
    notMem_erase i S (by rw [h]; exact mem_univ _)
  rw [Pi.single_eq_of_ne hne,map_zero,smul_zero]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- FlagResult -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

theorem output_embed (H : A.Comparison) (w : A.Flag) (T : Finset (Fin n)) (f : FibP N) :
    A.output H w T (embed _ _ f) =
      word A.slope w.val.1 T • embed _ _ (A.injS (A.site w) (A.sendP w f)) := by
  have he : (A.output H w T).comp (embed _ _) =
      word A.slope w.val.1 T •
        ((embed _ _).comp ((A.injS (A.site w)).comp (A.sendP w))) := by
    apply by_columns
    intro a m
    rw [LinearMap.comp_apply,output_atom,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,sendP,columns_atom,injS_atom]
  exact DFunLike.congr_fun he f

theorem output_mul (H : A.Comparison) (w : A.Flag) (T : Finset (Fin n)) (x : Fib N) :
    A.output H w T ((A.base.baseD ()).mul (X ()) x) = A.mulT (A.output H w T x) := by
  rw [MonicBase.baseD_mul]
  refine DFunLike.congr_fun (Regular.ext ((A.output_regular H w T).comp
    (A.base.mul_tame () (X ())).regular) (A.mulT_regular.comp (A.output_regular H w T)) ?_) x
  intro a m
  rw [LinearMap.comp_apply,LinearMap.comp_apply,TameMap.extend_embed,output_embed,
    output_embed,map_smul,mulT,TameMap.extend_embed,mulTP_injS,send_mul]

theorem collect_generate (H : A.Comparison)
    (hfree : ∀ x, A.low x → H.tame.extend x = 0 → ∃ y, A.finite (x - H.tame.extend y))
    (x : A.ScalarD) :
    ∃ (f : A.Flag → Fib N) (y : Form (Fin n) A.ScalarD),
      x = (∑ w : A.Flag, A.output H w univ (f w)) + exterior (A.diffScalar H) y univ := by
  let z := H.form.symm (Pi.single univ x)
  have hfx : H.form z = Pi.single univ x := H.form.apply_symm_apply _
  have hz : H.tame.extend z = 0 := by
    apply H.form.injective
    rw [H.chain,LinearEquiv.map_zero,hfx]
    exact A.top_closed H x
  obtain ⟨f,y,he,_⟩ := A.reduceToFlags H hfree z hz
  refine ⟨fun w => f w.val.1 w.val.2,H.form y,?_⟩
  have h := congrFun hfx.symm univ
  rw [Pi.single_eq_same,he,LinearEquiv.map_add,Pi.add_apply,H.chain,out_collect] at h
  exact h

theorem gen_by_flags (H : A.Comparison)
    (hfree : ∀ x, A.low x → H.tame.extend x = 0 → ∃ y, A.finite (x - H.tame.extend y))
    {R : ℕ} (hc : Fintype.card A.Flag ≤ R) : A.GeneratedScalar H R := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A.Flag ≤ Fintype.card (Fin R) by simpa using hc)
  let L (i : Fin R) (w : A.Flag) := if e w = i then A.output H w univ else 0
  refine ⟨fun i => ∑ w, L i w,?_,?_,?_⟩
  · intro i
    apply reg_sum
    intro w
    dsimp only [L]
    split
    · exact A.output_regular _ _ _
    · exact Regular.zero
  · intro i x
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    refine sum_congr rfl fun w _ => ?_
    dsimp only [L]
    split
    · exact A.output_mul _ _ _ _
    · rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  · intro x
    obtain ⟨f,y,h⟩ := A.collect_generate H hfree x
    refine ⟨Function.extend e f 0,y,?_⟩
    rw [h]
    congr 1
    simp only [LinearMap.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single_of_mem (e w) (mem_univ _),e.injective.extend_apply]
    · simp [L]
    intro i _ hi
    simp [L,Ne.symm hi]

theorem flags (H : A.Comparison)
    (ha : n ≤ ((univ.filter (fun j => A.γ j ≠ 0)).image A.β).card)
    (hfree : ∀ x, A.low x → H.tame.extend x = 0 → ∃ y, A.finite (x - H.tame.extend y)) :
    GD.Low (A.diffScalar H) ∧
      A.GeneratedScalar H (∑ r ∈ range (n+1), (2:ℕ)^r * K.choose r) :=
  ⟨A.collect_low H ha hfree,A.gen_by_flags H hfree (valid_card A.β A.γ)⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end
