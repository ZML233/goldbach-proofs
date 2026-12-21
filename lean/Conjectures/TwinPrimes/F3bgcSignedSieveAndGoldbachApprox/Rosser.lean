import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Ray

/-
SPDX-License-Identifier: Apache-2.0
Ordered upper and lower linear sieve weights and their two-factor decompositions.
-/
namespace Paired
open Polynomial Finset Chowla02 Chowla05 UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {P Q D E M f h a : R3} {S T U V J : Batch} {n m p b j i k d x y z L : ℕ}
variable {e : Bool} {lam : Field3}

def rho (P : R3) := 3^(P.natDegree+1) + Unbal.code P.natDegree P

theorem rho_bound (hp : P.natDegree < n) : rho P < 3^(n+1) := by
  have hb := Unbal.code_lt P.natDegree P
  have h := Nat.pow_le_pow_right (by decide : 0<3) (Nat.succ_le_succ hp)
  rw [pow_succ 3 (P.natDegree+1)] at h
  unfold rho;omega

theorem rho_deg (h : P.natDegree < Q.natDegree) : rho P < rho Q :=
  (rho_bound h).trans_le (Nat.le_add_right _ _)

theorem deg_rho (h : rho P ≤ rho Q) : P.natDegree ≤ Q.natDegree :=
  le_of_not_gt (fun he => h.not_gt (rho_deg he))

theorem rho_inj : Function.Injective rho := by
  intro P Q he
  have he' := le_antisymm (deg_rho he.le) (deg_rho he.ge)
  have hp (A : R3) (h : A.natDegree = P.natDegree) : A ∈ basisBox (P.natDegree+1) :=
    (basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h.le)))
  rw [rho,rho,← he',Nat.add_left_cancel_iff,Unbal.code,Unbal.code,dite_eq_left (hp P rfl),
    dite_eq_left (hp Q he'.symm)] at he
  exact congrArg Subtype.val ((Unbal.index _).injective (Fin.ext he))

def above (S : Batch) (P : R3) := S.filter (fun Q => rho P < rho Q)
def below (S : Batch) (P : R3) := S.filter (fun Q => rho Q < rho P)
def before (S T : Batch) := ∀ P ∈ S, ∀ Q ∈ T, rho Q < rho P

theorem before.disj (h : before S T) : Disjoint S T :=
  disjoint_left.mpr fun P hp hq => (lt_irrefl _ (h P hp P hq))

theorem top_exists (h : S.Nonempty) : ∃ P ∈ S, before {P} (S.erase P) := by
  obtain ⟨P,hp,hP⟩ := exists_max_image S rho h
  refine ⟨P,hp,?_⟩
  intro A ha Q hq
  rw [mem_singleton] at ha
  subst A
  exact lt_of_le_of_ne (hP _ (mem_erase.mp hq).2) (mt (fun he => rho_inj he) (mem_erase.mp hq).1)

theorem low_exists (h : S.Nonempty) : ∃ P ∈ S, before (S.erase P) {P} := by
  obtain ⟨P,hp,hP⟩ := exists_min_image S rho h
  refine ⟨P,hp,?_⟩
  intro Q hq A ha
  rw [mem_singleton] at ha
  subst A
  exact lt_of_le_of_ne (hP _ (mem_erase.mp hq).2) (mt (fun he => rho_inj he) (Ne.symm (mem_erase.mp hq).1))

theorem front_split (h : before S T) (hp : P ∈ S) :
    above (S ∪ T) P = above S P := by
  ext Q
  simp only [above,mem_filter,mem_union]
  exact ⟨fun hh => ⟨hh.1.resolve_right (fun hq => (h _ hp _ hq).not_gt hh.2),hh.2⟩,
    fun hh => ⟨Or.inl hh.1,hh.2⟩⟩

theorem rear_split (h : before S T) (hp : P ∈ T) :
    above (S ∪ T) P = S ∪ above T P := by
  ext Q
  simp only [above,mem_filter,mem_union]
  exact ⟨fun hh => hh.1.imp_right (fun hq => ⟨hq,hh.2⟩),
    fun hh => hh.elim (fun hq => ⟨Or.inl hq,h _ hq _ hp⟩) fun hq => ⟨Or.inr hq.1,hq.2⟩⟩

theorem size_empty : size ∅ = 0 := sum_empty
theorem size_single (P : R3) : size {P} = P.natDegree := sum_singleton _ _
theorem size_join (h : Disjoint S T) : size (S ∪ T) = size S + size T :=
  sum_union h
theorem size_mono (h : S ⊆ T) : size S ≤ size T :=
  sum_le_sum_of_subset h
theorem size_mem (hp : P ∈ S) : P.natDegree ≤ size S :=
  (size_single P).symm.le.trans (size_mono (singleton_subset_iff.mpr hp))

theorem size_card (hs : PList S) : S.card ≤ size S := by
  simpa [size, FqMonicThree.TracePolynomial.primeSetDegree] using sum_le_sum (s := S) (f := fun _ => 1) (g := natDegree)
    fun P hp => (hs P hp).1.natDegree_pos_of_not_isUnit (hs P hp).2.not_isUnit

theorem combined_join (h : Disjoint S T) : combined (S ∪ T) = combined S * combined T :=
  prod_union h
theorem combined_single (P : R3) : combined {P} = P := prod_singleton _ _
theorem combined_empty : combined ∅ = 1 := prod_empty
theorem gmass_join (h : Disjoint S T) : gmass (S ∪ T) = gmass S * gmass T :=
  prod_union h
theorem gmass_single (P : R3) : gmass {P} = density P := prod_singleton _ _

theorem join_erase (hp : P ∈ S) : {P} ∪ S.erase P = S := by
  rw [singleton_union,insert_erase hp]
theorem erase_join (hp : P ∈ S) : S.erase P ∪ {P} = S := by
  rw [union_comm,join_erase hp]
theorem erase_size (hp : P ∈ S) : size (S.erase P) + P.natDegree = size S := by
  rw [← size_single P,← size_join (disjoint_singleton_right.mpr (notMem_erase _ _)),erase_join hp]

def turn (e : Bool) (k : ℕ) := Bool.not^[k] e
theorem turn_zero (e : Bool) : turn e 0 = e := rfl
theorem turn_succ (e : Bool) (k : ℕ) : turn e (k+1) = !(turn e k) :=
  Function.iterate_succ_apply' _ _ _
theorem turn_add (e : Bool) (k j : ℕ) : turn e (k+j) = turn (turn e k) j := by
  rw [turn,add_comm,Function.iterate_add_apply]
  rfl
theorem turn_flip (e : Bool) (k : ℕ) : turn (!e) k = !(turn e k) := by
  simpa only [turn,Function.iterate_one] using
    (turn_add e 1 k).symm.trans ((congrArg (turn e) (add_comm 1 k)).trans (turn_succ e k))

def need (e : Bool) := if e then 3 else 2
def passes (m : ℕ) (e : Bool) (S : Batch) (P : R3) :=
  size S + need (turn e S.card) * P.natDegree < m
def allowed (m : ℕ) (e : Bool) (S : Batch) := ∀ P ∈ S, passes m e (above S P) P
def admissible (m : ℕ) (e : Bool) (U : Batch) := U.powerset.filter (allowed m e)

theorem adm_mem : S ∈ admissible m e U ↔ S ⊆ U ∧ allowed m e S := by
  rw [admissible,mem_filter,mem_powerset]
theorem empty_ok (m : ℕ) (e : Bool) : allowed m e ∅ := by simp [allowed]
theorem singleton_ok : allowed m e {P} ↔ need e * P.natDegree < m := by
  have h : above {P} P = ∅ := by ext; simp [above];rintro rfl;exact le_rfl
  simp [allowed,h,passes,size_empty,turn_zero]

theorem allowed_join (h : before S T) :
    allowed m e (S ∪ T) ↔ allowed m e S ∧ allowed (m-size S) (turn e S.card) T := by
  have hx (P : R3) (hp : P ∈ T) :
      passes m e (above (S ∪ T) P) P ↔ passes (m-size S) (turn e S.card) (above T P) P := by
    have hd : Disjoint S (above T P) := h.disj.mono_right (filter_subset _ _)
    rw [passes,passes,rear_split h hp,card_union_of_disjoint hd,turn_add,size_join hd]
    omega
  refine ⟨fun hs => ⟨fun P hp => ?_,fun P hp => (hx P hp).mp (hs P (mem_union_right _ hp))⟩,?_⟩
  · rw [← front_split h hp]
    exact hs _ (mem_union_left _ hp)
  rintro ⟨hs,ht⟩ P hp
  rcases mem_union.mp hp with hp|hp
  · rw [front_split h hp];exact hs P hp
  exact (hx P hp).mpr (ht _ hp)

theorem low_step (h : before S {P}) :
    allowed m e (S ∪ {P}) ↔ allowed m e S ∧ passes m e S P := by
  rw [allowed_join h,singleton_ok,passes,lt_tsub_iff_right]
  simp only [add_comm]

theorem high_step (h : before {P} S) :
    allowed m e ({P} ∪ S) ↔ need e * P.natDegree < m ∧ allowed (m-P.natDegree) (!e) S := by
  rw [allowed_join h,singleton_ok,card_singleton,size_single]
  rfl

theorem need_ge (e : Bool) : 2 ≤ need e := by cases e <;> decide
theorem allowed.size_le (hs : allowed m e S) : size S ≤ m := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · rw [size_empty];omega
  obtain ⟨P,hp,h⟩ := low_exists h
  have hh := ((low_step h).mp (by rwa [erase_join hp] : allowed m e _)).2
  unfold passes at hh
  have he := erase_size hp
  have he' := Nat.mul_le_mul_right P.natDegree (need_ge (turn e (S.erase P).card))
  omega

theorem allowed.bins (hs : allowed m e S) (hb : m ≤ b) (hd : d ≤ b) :
    ∃ T ⊆ S, size T ≤ d ∧ size S ≤ size T + (b-d) := by
  induction S using Finset.strongInductionOn generalizing m b d e with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,Subset.rfl,by rw [size_empty];omega,by omega⟩
    obtain ⟨P,hp,h⟩ := top_exists h
    obtain ⟨h₁,h₂⟩ := (high_step h).mp (by rwa [join_erase hp] : allowed m e _)
    have h₀ := Nat.mul_le_mul_right P.natDegree (need_ge e)
    have he := erase_size hp
    by_cases hx : P.natDegree ≤ d
    · obtain ⟨T,ht,hu,hv⟩ := ih _ (erase_ssubset hp) h₂
        (by omega : m-P.natDegree ≤ b-P.natDegree) (by omega : d-P.natDegree ≤ b-P.natDegree)
      have hh : Disjoint {P} T := h.disj.mono_right ht
      refine ⟨{P} ∪ T,union_subset (singleton_subset_iff.mpr hp) (ht.trans (erase_subset _ _)),?_⟩
      rw [size_join hh,size_single];omega
    obtain ⟨T,ht,hu,hv⟩ := ih _ (erase_ssubset hp) h₂
      (by omega : m-P.natDegree ≤ b-P.natDegree) (by omega : d ≤ b-P.natDegree)
    exact ⟨T,ht.trans (erase_subset _ _),hu,by omega⟩

def activeMark (m : ℕ) (e : Bool) (U : Batch) (f : R3) :=
  Squarefree f ∧ factors f ∈ admissible m e U

def rosser (m : ℕ) (e : Bool) (U : Batch) (f : R3) :=
  if activeMark m e U f then parity f else 0

theorem rosser_ne (hu : rosser m e U f ≠ 0) : activeMark m e U f :=
  by_contra fun hh => hu (ite_eq_right hh)

theorem rosser_light (m : ℕ) (e : Bool) (U : Batch) (y : ℕ) : light y (rosser m e U) := by
  intro f _
  rw [rosser]
  split
  · rw [parity_norm]
  simp

theorem rosser_factorable (hb : m ≤ b) (e : Bool) (U : Batch) (y : ℕ) :
    factorable b y (rosser m e U) := by
  intro f hf hg d hd
  obtain ⟨hs,hS⟩ := rosser_ne hg
  have hm := (box_spec.mp hf).1
  obtain ⟨T,ht,hu,hv⟩ := (adm_mem.mp hS).2.bins hb hd
  have hp := p_sub (p_factors hm) ht
  refine ⟨combined T,combined_monic hp,?_,(degree_combined hp).le.trans hu,?_⟩
  · simpa only [combined_eq hm hs] using combined_dvd ht
  rw [degree_combined hp]
  rw [← degree_combined (p_factors hm),combined_eq hm hs] at hv
  exact hv

def avoids (U : Batch) (h : R3) := ∀ P ∈ U, ¬ P ∣ h

theorem coprime_of_avoids (hu : PList U) (hh : avoids U h) :
    IsCoprime (combined U) h := by
  exact IsCoprime.prod_left (fun P hp => (hu P hp).2.coprime_iff_not_dvd.mpr (hh P hp))

theorem avoids.subset (hh : avoids U h) (hS : S ⊆ U) : avoids S h :=
  fun _ hp => hh _ (hS hp)

theorem rosser_clean (hh : avoids U h) (m : ℕ) (e : Bool) (y : ℕ) :
    cleanRay y h (rosser m e U) := by
  intro f hf hg
  obtain ⟨hs,hS⟩ := rosser_ne hg
  have hm := (box_spec.mp hf).1
  simpa only [combined_eq hm hs] using coprime_of_avoids (p_factors hm) (hh.subset (adm_mem.mp hS).1)

def crossed (p : ℕ) (S : Batch) :=
  p ≤ size S ∧ ∀ P ∈ S, size (above S P) < p

def cutBatch (p : ℕ) (S : Batch) := S.filter fun P => size (above S P) < p

theorem cut_eq (hb : before S T) (hc : crossed p S) : cutBatch p (S ∪ T) = S := by
  ext P
  rw [cutBatch,mem_filter]
  constructor
  · rintro ⟨hp,hh⟩
    refine (mem_union.mp hp).resolve_right fun ht => ?_
    rw [rear_split hb ht] at hh
    exact hh.not_ge (hc.1.trans (size_mono subset_union_left))
  exact fun hp => ⟨mem_union_left _ hp,by rw [front_split hb hp];exact hc.2 _ hp⟩

theorem crossed_exists (hp : 0 < p) (h : p ≤ size S) :
    ∃ D T, S = D ∪ T ∧ before D T ∧ crossed p D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hn : S.Nonempty := nonempty_iff_ne_empty.mpr fun hs => by rw [hs,size_empty] at h;omega
    obtain ⟨P,hp,h₀⟩ := low_exists hn
    by_cases hx : p ≤ size (S.erase P)
    · obtain ⟨D,T,he,hb,hc⟩ := ih _ (erase_ssubset hp) hx
      refine ⟨D,T ∪ {P},by rw [← union_assoc,← he,erase_join hp],?_,hc⟩
      intro A ha Q hq
      rcases mem_union.mp hq with hq|hq
      · exact hb _ ha _ hq
      apply h₀ _ _ _ hq
      rw [he];exact mem_union_left _ ha
    refine ⟨S,∅,(union_empty _).symm,by simp [before],h,?_⟩
    intro Q hq
    refine lt_of_le_of_lt (size_mono ?_) (lt_of_not_ge hx)
    intro L hl
    obtain ⟨hl,hq'⟩ := mem_filter.mp hl
    refine mem_erase.mpr ⟨?_,hl⟩
    rintro rfl
    by_cases he : Q=L
    · rw [he] at hq';omega
    exact (h₀ Q (mem_erase.mpr ⟨he,hq⟩) L (mem_singleton_self _)).not_gt hq'

theorem crossed_size (hc : crossed p S) (hz : ∀ P ∈ S, P.natDegree ≤ z)
    (hp : 0 < p) : size S < p+z := by
  have hn : S.Nonempty := nonempty_iff_ne_empty.mpr fun he => by have := hc.1;rw [he,size_empty] at this;omega
  obtain ⟨P,hP,hb⟩ := low_exists hn
  have ht : S.erase P ⊆ above S P := fun Q hq =>
    mem_filter.mpr ⟨(mem_erase.mp hq).2,hb _ hq _ (mem_singleton_self _)⟩
  have hh := (size_mono ht).trans_lt (hc.2 P hP)
  have := erase_size hP
  have := hz P hP
  omega

def headKey (n : ℕ) (D : R3) := (factors D).sup fun P => 3^(n+1) - rho P
def tailKey (n : ℕ) (T : R3) := 3^(n+1) - (factors T).sup fun P => rho P + 1

theorem headKey_le (n : ℕ) (D : R3) : headKey n D ≤ 3^(n+1) :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

theorem key_before {Z : R3} (hZ : ∀ Q ∈ factors Z, Q.natDegree < n) :
    headKey n D ≤ tailKey n Z ↔ before (factors D) (factors Z) := by
  let f := fun P => 3^(n+1)-rho P
  let g := fun P => rho P+1
  have hu : (factors Z).sup g ≤ 3^(n+1) :=
    Finset.sup_le fun Q hq => rho_bound (hZ Q hq)
  change (factors D).sup f ≤ 3^(n+1) - (factors Z).sup g ↔ _
  constructor
  · intro h P hp Q hq
    have hh : 3^(n+1)-rho P ≤ _ := le_sup (f := f) hp
    have hl : rho Q+1 ≤ _ := le_sup (f := g) hq
    omega
  intro h
  apply Finset.sup_le
  intro P hp
  have hh : (factors Z).sup g ≤ rho P := Finset.sup_le fun Q hq => h _ hp _ hq
  exact Nat.sub_le_sub_left hh _

theorem join_list (hs : PList S) (ht : PList T) : PList (S ∪ T) :=
  fun P hp => (mem_union.mp hp).elim (hs P) (ht P)

theorem size_fac (hm : f.Monic) (hs : Squarefree f) : size (factors f) = f.natDegree := by
  rw [← degree_combined (p_factors hm),combined_eq hm hs]

theorem active_combined (hs : PList S) :
    activeMark m e U (combined S) ↔ S ∈ admissible m e U := by
  rw [activeMark,factors_combined hs,and_iff_right (combined_sf hs)]

theorem adm_join (h : before S T) :
    S ∪ T ∈ admissible m e U ↔ S ∈ admissible m e U ∧
      T ∈ admissible (m-size S) (turn e S.card) U := by
  rw [adm_mem,adm_mem,adm_mem,union_subset_iff,allowed_join h]
  tauto

def labelR (p : ℕ) (f : R3) :=
  (size (cutBatch p (factors f)),(cutBatch p (factors f)).card)

def tagMark (m p : ℕ) (e : Bool) (U : Batch) (l : ℕ × ℕ) (E : R3) : ℂ :=
  if labelR p E = l then rosser m e U E else 0

def validHead (m p j : ℕ) (e : Bool) (U : Batch) (D : R3) :=
  activeMark m e U D ∧ crossed p (factors D) ∧ (factors D).card = j

def coeffHead (m p j : ℕ) (e : Bool) (U : Batch) (D : R3) :=
  if validHead m p j e U D then parity D else 0

def mergeTag (n m p x j : ℕ) (e : Bool) (U : Batch) (D Z : R3) :=
  if headKey n D ≤ tailKey n Z then coeffHead m p j e U D * rosser (m-x) (turn e j) U Z else 0

variable {Z : R3}

theorem merge_valid (hd : D ∈ box x) (hz : Z.Monic) (hu : ∀ Q ∈ U, Q.natDegree < n)
    (hw : mergeTag n m p x j e U D Z ≠ 0) :
    activeMark m e U (D*Z) ∧ labelR p (D*Z) = (x,j) ∧ combined (cutBatch p (factors (D*Z))) = D := by
  have hm := (box_spec.mp hd).1
  rw [mergeTag] at hw
  split at hw
  case isFalse => exact (hw rfl).elim
  case isTrue hb =>
    have ha : validHead m p j e U D :=
      by_contra fun h => hw (by rw [coeffHead,ite_eq_right h,zero_mul])
    obtain ⟨⟨hs,hS⟩,hc,hj⟩ := ha
    obtain ⟨ht,hT⟩ := rosser_ne (right_ne_zero_of_mul hw)
    have hh := (key_before fun Q hq => hu _ ((adm_mem.mp hT).1 hq)).mp hb
    have he := size_fac hm hs |>.trans (box_spec.mp hd).2
    have hr : factors (D*Z) = factors D ∪ factors Z := by
      rw [factors,normalizedFactors_mul hm.ne_zero hz.ne_zero,Multiset.toFinset_add]
      rfl
    have hs' : Squarefree (D*Z) := by
      have h := combined_sf (join_list (p_factors hm) (p_factors hz))
      rwa [combined_join hh.disj,combined_eq hm hs,combined_eq hz ht] at h
    rw [labelR,activeMark,hr,cut_eq hh hc,adm_join hh,he,hj,combined_eq hm hs]
    exact ⟨⟨hs',hS,hT⟩,rfl,rfl⟩

theorem merge_exists (hf : f.Monic) (ha : activeMark m e U f) (hp : 0 < p)
    (hy : p ≤ f.natDegree) (hl : labelR p f = (x,j)) (hu : ∀ Q ∈ U, Q.natDegree < n) :
    ∃ D ∈ box x, D ∣ f ∧ mergeTag n m p x j e U D (f /ₘ D) = parity f ∧
      D = combined (cutBatch p (factors f)) := by
  obtain ⟨hs,hS⟩ := ha
  have he := size_fac hf hs
  obtain ⟨B,T,hf',hb,hc⟩ := crossed_exists hp (by omega : p ≤ size (factors f))
  have hb' : PList B := p_sub (p_factors hf) (by rw [hf'];exact subset_union_left)
  have ht' : PList T := p_sub (p_factors hf) (by rw [hf'];exact subset_union_right)
  have hx : size B = x ∧ B.card = j := by
    rwa [labelR,hf',cut_eq hb hc,Prod.mk.injEq] at hl
  rw [hf',adm_join hb,hx.1,hx.2] at hS
  have heq : combined B * combined T = f := by rw [← combined_join hb.disj,← hf',combined_eq hf hs]
  have hm := combined_monic hb'
  have hu' : ∀ Q ∈ factors (combined T), Q.natDegree < n := by
    rw [factors_combined ht']
    exact fun _ hq => hu _ ((adm_mem.mp hS.2).1 hq)
  have hh : headKey n (combined B) ≤ tailKey n (combined T) :=
    (key_before hu').mpr (by rwa [factors_combined hb',factors_combined ht'])
  have hw : validHead m p j e U (combined B) := by
    rw [validHead,active_combined hb',factors_combined hb']
    exact ⟨hS.1,hc,hx.2⟩
  refine ⟨combined B,box_spec.mpr ⟨hm,(degree_combined hb').trans hx.1⟩,
    dvd_of_mul_right_eq _ heq,?_,by rw [hf',cut_eq hb hc]⟩
  rw [← heq,mul_divByMonic_cancel_left _ hm,mergeTag,ite_eq_left hh,coeffHead,ite_eq_left hw,
    rosser,ite_eq_left ((active_combined ht').mpr hS.2),parity_mul hm (combined_monic ht')]

theorem tag_slice (hf : f.Monic) (hp : 0 < p) (hy : p ≤ f.natDegree)
    (hu : ∀ Q ∈ U, Q.natDegree < n) (m x j : ℕ) (e : Bool) :
    tagMark m p e U (x,j) f = slice x (mergeTag n m p x j e U) f := by
  have hw (D : R3) (hd : D ∈ box x) (h : D ∣ f)
      (h₁ : mergeTag n m p x j e U D (f /ₘ D) ≠ 0) :
      activeMark m e U f ∧ labelR p f = (x,j) ∧ combined (cutBatch p (factors f)) = D := by
    have hh := merge_valid hd (div_monic hf (box_spec.mp hd).1 h) hu h₁
    rwa [mul_quot (box_spec.mp hd).1 h] at hh
  rw [tagMark,slice]
  by_cases he : activeMark m e U f ∧ labelR p f = (x,j)
  · obtain ⟨D,hd,h,hD,hx⟩ := merge_exists hf he.1 hp hy he.2 hu
    rw [ite_eq_left he.2,rosser,ite_eq_left he.1,sum_eq_single_of_mem D hd,ite_eq_left h,hD]
    intro E hE hn
    split
    next hv => exact by_contra fun h₁ => hn ((hw E hE hv h₁).2.2.symm.trans hx.symm)
    rfl
  rw [sum_eq_zero]
  · by_cases hl : labelR p f = (x,j)
    · rw [ite_eq_left hl,rosser,ite_eq_right (show ¬activeMark m e U f from fun h => he ⟨h,hl⟩)]
    rw [ite_eq_right hl]
  intro D hd
  split
  next hv =>
    exact by_contra fun h₁ => he ⟨(hw D hd hv h₁).1,(hw D hd hv h₁).2.1⟩
  rfl

def tags (n p y : ℕ) := (range (y+1) ×ˢ range (y+1)).filter fun l => p ≤ l.1 ∧ 8*l.1 ≤ n

theorem tag_mem (hf : f ∈ box y) (ha : activeMark m e U f) (hp : 0 < p)
    (hy : p ≤ y) (hz : ∀ Q ∈ U, Q.natDegree ≤ z) (hn : 8*(p+z) ≤ n) :
    labelR p f ∈ tags n p y := by
  obtain ⟨hm,hx⟩ := box_spec.mp hf
  have he := (size_fac hm ha.1).trans hx
  obtain ⟨S,T,hf',hb,hc⟩ := crossed_exists hp (by omega : p ≤ size (factors f))
  have hh : S ⊆ factors f := by rw [hf'];exact subset_union_left
  have h₁ := (size_mono hh).trans_eq he
  have h₂ := size_card (p_sub (p_factors hm) hh)
  have h₃ := crossed_size hc (fun _ hq => hz _ ((adm_mem.mp ha.2).1 (hh hq))) hp
  rw [labelR,hf',cut_eq hb hc,tags,mem_filter,mem_product,mem_range,mem_range]
  exact ⟨⟨by dsimp;omega,by dsimp;omega⟩,hc.1,by dsimp;omega⟩

theorem rosser_ordered (hh : avoids U h) (hp : 0 < p) (hy : p < y) (hy' : y ≤ n)
    (hz : ∀ Q ∈ U, Q.natDegree ≤ z) (hn : 8*(p+z) ≤ n) (m : ℕ) (e : Bool) :
    ordered n p y h (rosser m e U) := by
  refine ⟨tags n p y,tagMark m p e U,?_,?_,?_⟩
  · refine (card_filter_le _ _).trans ?_
    rw [card_product,card_range,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  · rintro ⟨x,j⟩ ht
    simp only [tags,mem_filter,mem_product,mem_range] at ht
    have hx : x ≤ y := by omega
    have hu : ∀ Q ∈ U, Q.natDegree < n := fun Q hq => (hz Q hq).trans_lt (by omega)
    refine ⟨ht.2.1,ht.2.2,hx,coeffHead m p j e U,rosser (m-x) (turn e j) U,
      headKey n,tailKey n,?_,rosser_light _ _ _ _,?_,fun D _ => headKey_le _ _,
      fun _ _ => Nat.sub_le _ _,?_⟩
    · intro D _
      rw [coeffHead];split
      · rw [parity_norm]
      simp
    · intro D hd ha
      apply rosser_clean hh m e x D hd
      have h : validHead m p j e U D := by_contra fun h => ha (ite_eq_right h)
      rw [rosser,ite_eq_left h.1]
      rwa [coeffHead,ite_eq_left h] at ha
    · intro E hE
      rw [Nat.add_sub_of_le hx] at hE
      exact tag_slice (box_spec.mp hE).1 hp (by rw [(box_spec.mp hE).2];omega) hu m x j e
  · intro E hE
    by_cases h : activeMark m e U E
    · rw [sum_eq_single_of_mem (labelR p E) (tag_mem hE h hp hy.le hz hn),tagMark,ite_eq_left rfl]
      exact fun _ _ hn => ite_eq_right (Ne.symm hn)
    simp [tagMark,rosser,h]

def sign (k : ℕ) := (-1:ℝ)^k
def liou (f : R3) := sign (om f)

theorem sign_succ (k : ℕ) : sign (k+1) = -sign k := by rw [sign,pow_succ,sign,mul_neg_one]
theorem abs_sign (k : ℕ) : |sign k| = 1 := by simp [sign]
theorem sign_cases (k : ℕ) : sign k = 1 ∨ sign k = -1 :=
  abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (abs_sign _)
theorem liou_cast (f : R3) : (liou f:ℂ) = parity f := by
  simp [liou,sign,om,parity]
theorem liou_mul (hD : D.Monic) (hE : E.Monic) : liou (D*E) = liou D * liou E := by
  rw [liou,om_mul hD hE,sign,pow_add];rfl
theorem liou_combined (hS : PList S) : liou (combined S) = sign S.card := by
  rw [liou,om,combined_nf hS];rfl

def direction (e : Bool) : ℝ := if e then 1 else -1

theorem direction_neg (e : Bool) : direction (!e) = -direction e := by cases e <;> simp [direction]
theorem direction_turn (e : Bool) (k : ℕ) : direction (turn e k) = direction e * sign k := by
  induction k with
  | zero => simp [turn_zero,sign]
  | succ k ih => rw [turn_succ,direction_neg,ih,sign_succ,mul_neg]

def room (m : ℕ) (e : Bool) (U : Batch) :=
  ∀ P ∈ U, (need (!e)-1)*P.natDegree < m

theorem room_upper (hu : ∀ P ∈ U, P.natDegree < m) : room m true U := by
  simpa [room,need] using hu
theorem room_lower (hu : ∀ P ∈ U, 2*P.natDegree < m) : room m false U := by
  simpa [room,need] using hu

theorem room.after (h : room m e U) (hs : allowed m e S) (hp : P ∈ U) (hb : before S {P}) :
    size S + (need (!(turn e S.card))-1) * P.natDegree < m := by
  rcases S.eq_empty_or_nonempty with rfl|h₀
  · rw [size_empty,card_empty,turn_zero,zero_add];exact h P hp
  obtain ⟨Q,hq,hQ⟩ := low_exists h₀
  have hh := ((low_step hQ).mp (by rwa [erase_join hq] : allowed m e _)).2
  have hx : P.natDegree ≤ Q.natDegree := deg_rho (hb _ hq _ (mem_singleton_self _)).le
  have hc := card_erase_add_one hq
  have hd := erase_size hq
  rw [← hc,turn_succ,Bool.not_not]
  rw [passes] at hh
  cases he : turn e (S.erase Q).card <;> rw [he] at hh <;> simp [need] at hh ⊢ <;> omega

def freeOf (U S : Batch) (f : R3) := ∀ P ∈ U, before S {P} → ¬P ∣ f

def hits (U : Batch) (f : R3) : ℝ := if avoids U f then 1 else 0

def settled (U S : Batch) (f : R3) := if freeOf U S f then tests S f else 0

def edgeSet (m : ℕ) (e : Bool) (U S : Batch) :=
  U.filter fun P => before S {P} ∧ passes m e S P

def blocked (m : ℕ) (e : Bool) (U S : Batch) (f : R3) :=
  combined S ∣ f ∧ ∃ P ∈ U, before S {P} ∧ ¬passes m e S P ∧ P ∣ f ∧ freeOf U (S ∪ {P}) f

def stopMass (m : ℕ) (e : Bool) (U S : Batch) (f : R3) : ℝ :=
  if blocked m e U S f then 1 else 0

theorem settled_zero (U : Batch) (f : R3) : settled U ∅ f = hits U f := by
  have h : freeOf U ∅ f ↔ avoids U f := by simp [freeOf,before,avoids]
  simp [settled,hits,h,tests,combined_empty]

theorem precedes (hp : before S {P}) (hq : rho Q < rho P) :
    before (S ∪ {P}) {Q} := by
  intro D hd E he
  rw [mem_singleton] at he
  subst E
  rcases mem_union.mp hd with h|h
  · exact hq.trans (hp _ h _ (mem_singleton_self _))
  rw [mem_singleton.mp h]
  exact hq

theorem lowest (h₀ : before S {P}) (hf : freeOf U (S ∪ {P}) f) (hq : Q ∈ U) (hd : Q ∣ f) :
    rho P ≤ rho Q := le_of_not_gt fun h => hf _ hq (precedes h₀ h) hd

theorem child_unique (hp : P ∈ U) (hb : before S {P}) (hd : P ∣ f) (hf : freeOf U (S ∪ {P}) f)
    (hq : Q ∈ U) (hc : before S {Q}) (he : Q ∣ f) (hg : freeOf U (S ∪ {Q}) f) :
    P = Q := rho_inj (le_antisymm (lowest hb hf hq he) (lowest hc hg hp hd))

theorem settled_ne (hz : settled U S f ≠ 0) : combined S ∣ f ∧ freeOf U S f := by
  rw [settled] at hz
  split at hz
  next h => exact ⟨by_contra fun hd => hz (ite_eq_right hd),h⟩
  exact (hz rfl).elim

theorem settled_of (hs : combined S ∣ f) (hf : freeOf U S f) : settled U S f = 1 := by
  rw [settled,ite_eq_left hf,tests,ite_eq_left hs]

theorem settled_dvd (hq : Q ∈ S) (hz : settled U S f ≠ 0) : Q ∣ f :=
  (dvd_prod_of_mem id hq).trans (settled_ne hz).1

theorem next_factor (hh : ¬freeOf U S f) :
    ∃ P ∈ U, before S {P} ∧ P ∣ f ∧ freeOf U (S ∪ {P}) f := by
  let W := U.filter (· ∣ f)
  unfold freeOf at hh
  push Not at hh
  obtain ⟨Q,hq,hb,hd⟩ := hh
  obtain ⟨P,hp,hP⟩ := exists_min_image W rho ⟨Q,mem_filter.mpr ⟨hq,hd⟩⟩
  have h := hP Q (mem_filter.mpr ⟨hq,hd⟩)
  refine ⟨P,(mem_filter.mp hp).1,?_,(mem_filter.mp hp).2,?_⟩
  · intro D hD E hE
    rw [mem_singleton.mp hE]
    exact h.trans_lt (hb D hD _ (mem_singleton_self _))
  intro D hD hb' hD'
  exact (hP D (mem_filter.mpr ⟨hD,hD'⟩)).not_gt
    (hb' P (mem_union_right _ (mem_singleton_self _)) _ (mem_singleton_self _))

theorem linear_step (hu : PList U) (hs : S ⊆ U) (f : R3) (m : ℕ) (e : Bool) :
    tests S f = settled U S f +
      (∑ P ∈ edgeSet m e U S, settled U (S ∪ {P}) f) + stopMass m e U S f := by
  have hj (Q) (hq : Q ∈ edgeSet m e U S) (hz : settled U (S ∪ {Q}) f ≠ 0) :
      combined S ∣ f ∧ Q ∈ U ∧ before S {Q} ∧ passes m e S Q ∧ Q ∣ f ∧ freeOf U (S ∪ {Q}) f :=
    ⟨(combined_dvd subset_union_left).trans (settled_ne hz).1,(mem_filter.mp hq).1,
      (mem_filter.mp hq).2.1,(mem_filter.mp hq).2.2,
      settled_dvd (mem_union_right _ (mem_singleton_self _)) hz,(settled_ne hz).2⟩
  by_cases h : combined S ∣ f
  case neg =>
    have hs' : settled U S f = 0 := by_contra fun hh => h (settled_ne hh).1
    have hb : ¬blocked m e U S f := fun he => h he.1
    rw [tests,ite_eq_right h,hs',sum_eq_zero,stopMass,ite_eq_right hb,add_zero,add_zero]
    exact fun Q hq => by_contra fun hz => h (hj Q hq hz).1
  by_cases hr : freeOf U S f
  · have hb : ¬blocked m e U S f := by
      rintro ⟨_,P,hp,hu,_,hd,_⟩
      exact hr P hp hu hd
    rw [tests,ite_eq_left h,settled_of h hr,sum_eq_zero,stopMass,ite_eq_right hb,add_zero,add_zero]
    intro Q hq
    apply by_contra
    intro hz
    obtain ⟨_,hq,hb,_,hd,_⟩ := hj Q hq hz
    exact hr Q hq hb hd
  obtain ⟨P,hp,hb,hd,hf⟩ := next_factor hr
  have he : combined (S ∪ {P}) ∣ f := by
    rw [combined_join hb.disj,combined_single]
    have hc : IsCoprime P (combined S) := (hu P hp).2.coprime_iff_not_dvd.mpr (by
      rw [FqMonicThree.TracePolynomial.primeSet_dvd_iff U hu P hp S hs]
      exact disjoint_singleton_right.mp hb.disj)
    exact hc.symm.mul_dvd h hd
  rw [tests,ite_eq_left h,settled,ite_eq_right hr,zero_add]
  by_cases ha : passes m e S P
  · have h₀ : ¬blocked m e U S f := by
      rintro ⟨_,Q,hq,hc,hx,hy,hz⟩
      exact hx ((child_unique hp hb hd hf hq hc hy hz) ▸ ha)
    rw [sum_eq_single_of_mem P (show P ∈ edgeSet m e U S from mem_filter.mpr ⟨hp,hb,ha⟩),settled_of he hf,
      stopMass,ite_eq_right h₀,add_zero]
    intro Q hq hne
    exact by_contra fun hz => by
      obtain ⟨_,hq,hc,_,hy,hz⟩ := hj Q hq hz
      exact hne (child_unique hp hb hd hf hq hc hy hz).symm
  have hx : blocked m e U S f := ⟨h,P,hp,hb,ha,hd,hf⟩
  rw [stopMass,ite_eq_left hx,sum_eq_zero,zero_add]
  intro Q hq
  exact by_contra fun hz => by
    obtain ⟨_,hq,hc,hx,hy,hz⟩ := hj Q hq hz
    exact ha ((child_unique hp hb hd hf hq hc hy hz).symm ▸ hx)

theorem low_max (h : before S {P}) (hq : Q ∈ S ∪ {P}) : rho P ≤ rho Q := by
  rcases mem_union.mp hq with hq|hq
  · exact (h Q hq _ (mem_singleton_self _)).le
  rw [mem_singleton.mp hq]

theorem child_inj (ha : before S {P}) (hb : before T {Q}) (h : S ∪ {P} = T ∪ {Q}) :
    S=T ∧ P=Q := by
  have he : P=Q := rho_inj (le_antisymm
    (low_max ha (by rw [h];exact mem_union_right _ (mem_singleton_self _)))
    (low_max hb (by rw [← h];exact mem_union_right _ (mem_singleton_self _))))
  subst Q
  refine ⟨?_,rfl⟩
  rw [union_comm S,union_comm T,← insert_eq,← insert_eq] at h
  have hh := congrArg (fun K => Finset.erase K P) h
  simp only [erase_insert (disjoint_singleton_right.mp ha.disj),
    erase_insert (disjoint_singleton_right.mp hb.disj)] at hh
  exact hh

theorem child_sum {V : Type} [AddCommMonoid V] (m : ℕ) (e : Bool) (U : Batch) (w : Batch → V) :
    ∑ S ∈ admissible m e U, ∑ P ∈ edgeSet m e U S, w (S ∪ {P}) =
    ∑ S ∈ (admissible m e U).erase ∅, w S := by
  rw [sum_sigma' (σ := fun _ : Batch => R3)]
  refine sum_bij (fun i _ => i.1 ∪ {i.2}) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨S,P⟩ h
    obtain ⟨hs,hp⟩ := mem_sigma.mp h
    obtain ⟨hp,hb,hc⟩ := mem_filter.mp hp
    obtain ⟨hu,ha⟩ := adm_mem.mp hs
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨P,mem_union_right _ (mem_singleton_self _)⟩,
      adm_mem.mpr ⟨union_subset hu (singleton_subset_iff.mpr hp),(low_step hb).mpr ⟨ha,hc⟩⟩⟩
  · rintro ⟨S,P⟩ h ⟨T,Q⟩ h' he
    obtain ⟨rfl,rfl⟩ := child_inj (mem_filter.mp (mem_sigma.mp h).2).2.1
      (mem_filter.mp (mem_sigma.mp h').2).2.1 he
    rfl
  · intro S h
    obtain ⟨hne,hs⟩ := mem_erase.mp h
    obtain ⟨hu,ha⟩ := adm_mem.mp hs
    obtain ⟨P,hp,hb⟩ := low_exists (nonempty_iff_ne_empty.mpr hne)
    have ht := (low_step hb).mp (by rwa [erase_join hp] : allowed m e _)
    exact ⟨⟨S.erase P,P⟩,mem_sigma.mpr ⟨adm_mem.mpr ⟨(erase_subset _ _).trans hu,ht.1⟩,
      mem_filter.mpr ⟨hu hp,hb,ht.2⟩⟩,erase_join hp⟩

theorem blocked_upper (hr : room m e U) (hs : allowed m e S) (hb : blocked m e U S f) :
    turn e S.card = true := by
  obtain ⟨_,P,hp,hb,hn,_⟩ := hb
  have hh := hr.after hs hp hb
  cases he : turn e S.card
  · rw [he] at hh
    rw [passes,he] at hn
    exact (hn (by simpa [need] using hh)).elim
  rfl

theorem stop_eq (hr : room m e U) (hs : allowed m e S) (f : R3) :
    sign S.card * stopMass m e U S f = direction e * stopMass m e U S f := by
  rw [stopMass]
  split
  next h =>
    have hh := direction_turn e S.card
    rw [blocked_upper hr hs h] at hh
    cases e <;> simp [direction] at hh ⊢ <;> linarith
  simp

def rule (m : ℕ) (e : Bool) (U : Batch) (f : R3) : ℝ :=
  ∑ S ∈ admissible m e U, sign S.card * tests S f
def mainTerm (m : ℕ) (e : Bool) (U : Batch) : ℝ :=
  ∑ S ∈ admissible m e U, sign S.card * gmass S

theorem rule_eq (hr : room m e U) (hu : PList U) (f : R3) :
    rule m e U f = hits U f + direction e * ∑ S ∈ admissible m e U, stopMass m e U S f := by
  let W := fun S : Batch => sign S.card * settled U S f
  have hh (S : Batch) (hs : S ∈ admissible m e U) :
      sign S.card * tests S f = W S - (∑ P ∈ edgeSet m e U S, W (S ∪ {P})) +
        direction e * stopMass m e U S f := by
    obtain ⟨hs,ha⟩ := adm_mem.mp hs
    rw [linear_step hu hs f m e,mul_add,mul_add,mul_sum,stop_eq hr ha,sub_eq_add_neg,← sum_neg_distrib]
    refine congrArg (· + direction e * stopMass m e U S f) (congrArg (W S + ·) (sum_congr rfl ?_))
    intro P hp
    have hb := (mem_filter.mp hp).2.1
    simp only [W,card_union_of_disjoint hb.disj,card_singleton,sign_succ,neg_mul,neg_neg]
  rw [rule,sum_congr rfl hh,sum_add_distrib,sum_sub_distrib,child_sum,← mul_sum]
  have he : ∅ ∈ admissible m e U := adm_mem.mpr ⟨empty_subset _,empty_ok _ _⟩
  rw [sum_erase_eq_sub he,sub_sub_cancel]
  simp [W,sign,settled_zero]

theorem rule_lower (hr : room m false U) (hu : PList U) (f : R3) : rule m false U f ≤ hits U f := by
  rw [rule_eq hr hu,direction,ite_eq_right (by decide),neg_one_mul]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (sum_nonneg fun _ _ => by unfold stopMass;split <;> simp))

theorem rule_upper (hr : room m true U) (hu : PList U) (f : R3) : hits U f ≤ rule m true U f := by
  rw [rule_eq hr hu,direction,ite_eq_left rfl,one_mul]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold stopMass;split <;> simp)

open FqMonicThree.TracePolynomial
open Unbal (primeIn)
abbrev whole (z : ℕ) := centrePrimes Field3 z
def screen (z : ℕ) (h : R3) := (whole z).filter (fun P => ¬P ∣ h)

theorem whole_mem : P ∈ whole z ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z :=
  mem_centrePrimes_iff z P

theorem whole_list (z : ℕ) : PList (whole z) :=
  fun _ hp => ⟨(whole_mem.mp hp).1,(whole_mem.mp hp).2.1⟩

theorem screen_sub (z : ℕ) (h : R3) : screen z h ⊆ whole z := filter_subset _ _
theorem screen_list (z : ℕ) (h : R3) : PList (screen z h) := p_sub (whole_list z) (screen_sub _ _)
theorem screen_avoids (z : ℕ) (h : R3) : avoids (screen z h) h :=
  fun _ hp => (mem_filter.mp hp).2

theorem screen_deg (P : R3) (hp : P ∈ screen z h) : P.natDegree ≤ z :=
  (whole_mem.mp (screen_sub z h hp)).2.2

theorem room_screen (h : R3) (e : Bool) (hz : 2*z < m) : room m e (screen z h) := by
  intro P hp
  have := screen_deg _ hp
  cases e <;> simp [need] <;> omega

theorem hits_mem (hr : rough z f) (h : R3) : hits (screen z h) f = 1 := by
  apply ite_eq_left
  exact fun P hp hd => (hr P ⟨(screen_list z h P hp).1,(screen_list z h P hp).2,hd⟩).not_ge
    (screen_deg _ hp)

theorem rough_of_hits (ha : avoids (factors f) h) (hf : f.Monic)
    (hh : avoids (screen z h) f) : rough z f := by
  intro P hp
  by_contra! h₁
  exact hh P (mem_filter.mpr ⟨whole_mem.mpr ⟨hp.1,hp.2.1,h₁⟩,ha _ ((fac_mem hf).mpr hp)⟩) hp.2.2

theorem fac_mul (hf : f.Monic) (hd : D.Monic) : factors (f*D) = factors f ∪ factors D := by
  rw [factors,normalizedFactors_mul hf.ne_zero hd.ne_zero,Multiset.toFinset_add]
  rfl

theorem fac_mono (hf : f.Monic) (hd : D.Monic) (h : D ∣ f) : factors D ⊆ factors f := by
  intro P hp
  exact (fac_mem hf).mpr (((fac_mem hd).mp hp).mono h)

theorem om_not_zero (hf : f.Monic) (h : 0 < f.natDegree) : 0 < om f :=
  Nat.pos_of_ne_zero fun hh => by rw [(om_zero hf).mp hh,natDegree_one] at h;omega

theorem split_om (hf : f.Monic) (hj : om f = j+1) :
    ∃ P D : R3, P.Monic ∧ Irreducible P ∧ D.Monic ∧ om D = j ∧ f = P*D := by
  have hn : ¬IsUnit f := fun hu => by
    have := (om_zero hf).mpr (hf.eq_one_of_isUnit hu);omega
  obtain ⟨P,hp,hi,D,rfl⟩ := exists_monic_irreducible_factor f hn
  have hd := hp.of_mul_monic_left hf
  rw [om_mul hp hd,om_prime hi] at hj
  exact ⟨P,D,hp,hi,hd,by omega,rfl⟩

theorem om_one (hf : f.Monic) : om f = 1 ↔ Irreducible f := by
  refine ⟨fun hh => ?_,om_prime⟩
  obtain ⟨P,D,_,hi,hd,he,rfl⟩ := split_om hf (j := 0) hh
  rwa [(om_zero hd).mp he,mul_one]

theorem om_deg (hf : f.Monic) (hr : ∀ P, primeIn P f → d ≤ P.natDegree) :
    om f * d ≤ f.natDegree := by
  generalize he : om f = j
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    obtain ⟨P,D,hp,hi,hd,hj,rfl⟩ := split_om hf he
    have hh := ih hd (fun Q hq => hr Q (hq.mono (dvd_mul_left _ _))) hj
    have := hr P ⟨hp,hi,dvd_mul_right _ _⟩
    rw [hp.natDegree_mul hd,add_mul,one_mul]
    omega

theorem rough_deg (hf : f.Monic) (hr : rough z f) : om f * (z+1) ≤ f.natDegree :=
  om_deg hf hr

theorem liou_three (hf : f.Monic) (hr : ∀ P, primeIn P f → d ≤ P.natDegree)
    (hp₀ : ∃ P ∈ primes d, P ∣ f)
    (hd : d < f.natDegree) (hd' : f.natDegree ≤ 3*d) (hl : liou f = -1) :
    f.natDegree = 3*d ∧ ∃ P ∈ primes d, ∃ Q ∈ primes d, ∃ R ∈ primes d, f = P*Q*R := by
  have hj : om f = 3 := by
    have hu := om_deg hf hr
    have hh : om f ≤ 3 := le_of_mul_le_mul_right (hu.trans hd') (by omega : 0 < d)
    have hh' := om_not_zero hf (by omega)
    have hn : om f ≠ 1 := by
      intro hi
      have hp := (om_one hf).mp hi
      obtain ⟨P,hP,ht⟩ := hp₀
      obtain ⟨hm,hi,hx⟩ := prime_mem.mp hP
      have h := Unbal.prime_dvd hp (show primeIn P f from ⟨hm,hi,ht⟩) hf
      rw [h] at hx;omega
    have h₂ : om f ≠ 2 := fun h => by norm_num [liou,h,sign] at hl
    omega
  obtain ⟨P,D,hp,hi,hdm,he,rfl⟩ := split_om hf (j := 2) hj
  obtain ⟨Q,R,hq,hqi,hrm,he',rfl⟩ := split_om hdm (j := 1) he
  have hri := (om_one hrm).mp he'
  have h₁ := hr _ ⟨hp,hi,dvd_mul_right _ _⟩
  have h₂ := hr _ ⟨hq,hqi,(dvd_mul_right _ _).mul_left _⟩
  have h₃ := hr _ ⟨hrm,hri,(dvd_mul_left _ _).mul_left _⟩
  rw [hp.natDegree_mul hdm,hq.natDegree_mul hrm] at hd' ⊢
  exact ⟨by omega,P,prime_mem.mpr ⟨hp,hi,by omega⟩,Q,prime_mem.mpr ⟨hq,hqi,by omega⟩,
    R,prime_mem.mpr ⟨hrm,hri,by omega⟩,(mul_assoc _ _ _).symm⟩

def gateParity (e : Bool) (f : R3) := 1-direction e*liou f

theorem gateParity_mem (e : Bool) (f : R3) : gateParity e f = 0 ∨ gateParity e f = 2 := by
  rcases sign_cases (om f) with h|h <;> cases e <;> norm_num [gateParity,direction,liou,h]

theorem gateParity_le (e : Bool) (f : R3) : 0 ≤ gateParity e f ∧ gateParity e f ≤ 2 := by
  rcases gateParity_mem e f with he|he <;> rw [he] <;> norm_num

theorem gate_mul (hs : PList S) (hf : f.Monic) (e : Bool) :
    gateParity e (combined S*f) = gateParity (turn e S.card) f := by
  rw [gateParity,gateParity,liou_mul (combined_monic hs) hf,liou_combined hs,direction_turn,mul_assoc]

def tie (m : ℕ) (S : Batch) (d : ℕ) :=
  0 < d ∧ size S + 3*d = m ∧ ∀ P ∈ S, d ≤ P.natDegree

theorem blocked_case (hr : room m e (screen z h)) (hs : S ∈ admissible m e (screen z h))
    (hf : f ∈ box m) (ha : avoids (factors f) h) (hg : gateParity e f ≠ 0)
    (hb : blocked m e (screen z h) S f) :
    ∃ d, tie m S d ∧ ∃ P ∈ primes d, ∃ Q ∈ primes d, ∃ R ∈ primes d,
      f = combined S * (P*Q*R) := by
  obtain ⟨hs,hs'⟩ := adm_mem.mp hs
  have hu := screen_list z h
  have hS := p_sub hu hs
  have hM := combined_monic hS
  have hh := blocked_upper hr hs' hb
  obtain ⟨hf',P,hp,hb,hn,hp',he⟩ := hb
  obtain ⟨hm,hi⟩ := hu P hp
  have hpz := screen_deg P hp
  let d := P.natDegree
  have hp₀ : P ∈ primes d := prime_mem.mpr ⟨hm,hi,rfl⟩
  have h₀ := hr.after hs' hp hb
  rw [passes,hh] at hn
  rw [hh] at h₀
  simp only [need,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Nat.reduceSub,one_mul] at hn h₀
  obtain ⟨Z,rfl⟩ := hf'
  obtain ⟨hf,hx⟩ := box_spec.mp hf
  have hz := hM.of_mul_monic_left hf
  rw [hM.natDegree_mul hz,degree_combined hS] at hx
  have hP : P ∣ Z := by
    refine (hi.prime.dvd_or_dvd hp').resolve_left ?_
    rw [primeSet_dvd_iff _ hu P hp _ hs]
    exact disjoint_singleton_right.mp hb.disj
  have hlow (Q : R3) (hq : primeIn Q Z) : d ≤ Q.natDegree := by
    by_contra! hq'
    have hqf := hq.mono (dvd_mul_left Z (combined S))
    have hqU : Q ∈ screen z h :=
      mem_filter.mpr ⟨whole_mem.mpr ⟨hq.1,hq.2.1,hq'.le.trans hpz⟩,ha Q ((fac_mem hf).mpr hqf)⟩
    exact he Q hqU (precedes hb (rho_deg hq')) hqf.2.2
  have hli : liou Z = -1 := by
    rw [gate_mul hS hz,hh] at hg
    rcases sign_cases (om Z) with h|h
    · exact (hg (by simp [gateParity,liou,h,direction])).elim
    exact h
  have hd₁ : d < Z.natDegree := by unfold d;omega
  have hd₂ : Z.natDegree ≤ 3*d := by unfold d;omega
  obtain ⟨ht,P',hp',Q,hq,R,hR,heq⟩ := liou_three hz hlow ⟨P,hp₀,hP⟩ hd₁ hd₂ hli
  exact ⟨d,⟨hm.natDegree_pos_of_not_isUnit hi.not_isUnit,by omega,fun Q hq =>
    deg_rho (hb Q hq _ (mem_singleton_self _)).le⟩,P',hp',Q,hq,R,hR,congrArg (combined S * ·) heq⟩

theorem test_join (hs : PList S) (ht : PList T) (hd : Disjoint S T) (f : R3) :
    tests (S ∪ T) f = tests S f * tests T f := by
  have hc : IsCoprime (combined S) (combined T) := by
    apply coprime_of_avoids hs
    intro P hp
    rw [primeSet_dvd_iff (S ∪ T) (join_list hs ht) P (mem_union_left _ hp) T subset_union_right]
    exact disjoint_left.mp hd hp
  have he : combined (S ∪ T) ∣ f ↔ combined S ∣ f ∧ combined T ∣ f := by
    rw [combined_join hd]
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,fun h => hc.mul_dvd h.1 h.2⟩
  simp only [tests,he]
  split_ifs <;> norm_num <;> tauto

theorem rosser_batch (hm : D.Monic) (hs : PList S) (he : combined S = D) (hS : S ∈ admissible m e U) :
    rosser m e U D = (sign S.card:ℂ) := by
  subst D
  rw [rosser,ite_eq_left ((active_combined hs).mpr hS),← liou_combined hs,liou_cast]

theorem rule_sum (hu : PList U) (m : ℕ) (e : Bool) (f : R3) :
    (rule m e U f:ℂ) = ∑ y ∈ range (m+1), divisor y (rosser m e U) f := by
  let W := fun S : Batch => (sign S.card : ℂ)*(tests S f:ℂ)
  have hx (S) (hs : S ∈ admissible m e U) : size S ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (adm_mem.mp hs).2.size_le)
  rw [rule,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [← sum_fiberwise_of_maps_to hx W]
  refine sum_congr rfl fun y _ => ?_
  let D := (box y).filter (activeMark m e U)
  let V := fun E => if E ∣ f then rosser m e U E else 0
  trans ∑ E ∈ D, V E
  · refine sum_bij (fun S _ => combined S) ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      have hS := p_sub hu (adm_mem.mp hs).1
      exact mem_filter.mpr ⟨box_spec.mpr ⟨combined_monic hS,(degree_combined hS).trans he⟩,
        (active_combined hS).mpr hs⟩
    · exact fun _ hs _ ht he => primeSetPoly_injOn U hu
        (mem_powerset.mpr (adm_mem.mp (mem_filter.mp hs).1).1)
        (mem_powerset.mpr (adm_mem.mp (mem_filter.mp ht).1).1) he
    · intro E hE
      obtain ⟨hh,hs,he⟩ := mem_filter.mp hE
      obtain ⟨hm,hx⟩ := box_spec.mp hh
      exact ⟨factors E,mem_filter.mpr ⟨he,(size_fac hm hs).trans hx⟩,combined_eq hm hs⟩
    intro S hs
    have ht := (mem_filter.mp hs).1
    have hS := p_sub hu (adm_mem.mp ht).1
    unfold V W
    rw [rosser_batch (combined_monic hS) hS rfl ht,tests]
    split <;> simp
  exact sum_subset (filter_subset _ _) fun E hE hn => by
    have h : ¬activeMark m e U E := fun h => hn (mem_filter.mpr ⟨hE,h⟩)
    simp [V,rosser,h]

theorem rule_signed (hu : PList U) (m : ℕ) (e : Bool) (f : R3) :
    ((liou f*rule m e U f:ℝ):ℂ) = ∑ y ∈ range (m+1), signedDiv y (rosser m e U) f := by
  rw [Complex.ofReal_mul,liou_cast,rule_sum hu,mul_sum]
  rfl

def tinyError (n L : ℕ) (r : ℝ) := |r| * tax n L ≤ 1
theorem tinyError.iff {r : ℝ} : tinyError n L r ↔ |r| ≤ 1/tax n L :=
  (le_div_iff₀ (tax_pos _ _)).symm

theorem tinyError.upper {r : ℝ} (h : tinyError n L r) : r ≤ 1/tax n L :=
  (le_abs_self _).trans (tinyError.iff.mp h)

theorem save_joint {u v : R3 → ℝ} {U' V' : R3 → ℂ}
    (hu : ∀ f, (u f:ℂ) = U' f) (hv : ∀ f, (v f:ℂ) = V' f)
    (hs : saving n L (corr n lam h U' V')) : tinyError n L (joint n lam h u v) := by
  have he : ((∑ f ∈ box n, u f*v (shift lam h f):ℝ):ℂ) = corr n lam h U' V' := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,hu,hv,corr]
  unfold tinyError joint mean
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^n),div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    one_mul,← Real.norm_eq_abs,← Complex.norm_real,he]
  exact hs

theorem rule_save {F : R3 → ℝ} {A : R3 → ℂ} (hu : PList U) (hm : m ≤ n)
    (hF : ∀ f, (F f:ℂ) = A f)
    (hs : ∀ y ≤ m, saving n (L+1) (corr n lam h A (signedDiv y (rosser m e U)))) :
    tinyError n L (joint n lam h F (fun G => liou G * rule m e U G)) := by
  refine save_joint hF (rule_signed hu m e) ?_
  rw [corr_sum_right]
  exact save_sum (by rw [card_range];omega) fun y hy => hs y (Nat.le_of_lt_succ (mem_range.mp hy))

def roughSign (z : ℕ) (f : R3) := if rough z f then liou f else 0
def counted (z d : ℕ) (W : R3 → ℝ) (f : R3) := if rough z f then
  ∑ D ∈ box d, if D ∣ f then W D else 0 else 0

variable {a₁ : ℕ}

theorem SignedSetup.sign (B : SignedSetup n a₁ b p (L+1)) (H : Shifted n lam h)
    (hm : m ≤ b) (hz : 8*(p+z) ≤ n) (e : Bool) :
    tinyError n L (joint n lam h (roughSign a₁)
      (fun G => liou G * rule m e (screen z h) G)) := by
  have hb := B.hb
  refine rule_save (A := sift a₁ Paired.parity) (screen_list z h) (by omega) ?_ fun y hy =>
    B.parity H (by omega) (rosser_light _ _ _ _) (rosser_factorable hm _ _ _) fun hp =>
      rosser_ordered (screen_avoids z h) B.hp hp (by omega) screen_deg hz _ _
  intro f
  rw [roughSign,sift]
  split
  · rw [liou_cast]
  simp

theorem SignedSetup.mark (B : SignedSetup n a₁ b p (L+1)) (T : RayBound n p) (H : Shifted n lam h)
    (hm : m ≤ b) (z : ℕ) (e : Bool) (hd : 2*d+10*p ≤ n) {W : R3 → ℝ}
    (hw : roughWeight a₁ d (fun D => (W D:ℂ))) :
    tinyError n L (joint n lam h (counted a₁ d W)
      (fun G => liou G * rule m e (screen z h) G)) := by
  have hb := B.hb
  refine rule_save (A := sift a₁ (Paired.divisor d (fun D => (W D:ℂ)))) (screen_list z h)
    (by omega) ?_ fun y hy => B.divisor_full T H (by omega) (rosser_light _ _ _ _)
      (rosser_clean (screen_avoids z h) _ _ _) (rosser_factorable hm _ _ _) hw hd
  intro f
  simp [counted,sift,Paired.divisor,slice,apply_ite Complex.ofReal]

theorem mean_linear {α : Type*} (n : ℕ) (I : Finset α) (a : α → ℝ) (V : α → R3 → ℝ) :
    mean n (fun f => ∑ i ∈ I, a i*V i f) = ∑ i ∈ I, a i*mean n (V i) := by
  simp only [mean,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]

theorem joint_right {α : Type*} (I : Finset α) (a : α → ℝ) (V : α → R3 → ℝ) (u : R3 → ℝ) :
    joint n lam h u (fun G => ∑ i ∈ I, a i*V i G) = ∑ i ∈ I, a i*joint n lam h u (V i) := by
  rw [joint]
  simp only [mul_sum,mul_left_comm (u _) (a _)]
  exact mean_linear n I a (fun i f => u f*V i (shift lam h f))

theorem joint_left {α : Type*} (I : Finset α) (a : α → ℝ) (V : α → R3 → ℝ) (u : R3 → ℝ) :
    joint n lam h (fun f => ∑ i ∈ I, a i*V i f) u = ∑ i ∈ I, a i*joint n lam h (V i) u := by
  rw [joint]
  simp only [sum_mul,mul_assoc]
  exact mean_linear n I a (fun i f => V i f*u (shift lam h f))

theorem layer_count {I : Finset Batch} (hu : PList U) (hI : ∀ S ∈ I, S ⊆ U)
    (d : ℕ) : (I.filter (fun S => size S = d)).card ≤ 3^d := by
  have hh : I.filter (fun S => size S = d) ⊆ primeLayer U d := by
    intro S hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (hI _ hs),h⟩
  refine (card_le_card hh).trans ?_
  simpa only [Nat.card_eq_fintype_card,show Fintype.card Field3 = 3 from ZMod.card 3]
    using primeLayer_card_le U hu d

theorem tiny_layers {I : Finset Batch} {v : Batch → ℝ}
    (hu : PList U) (hI : ∀ S ∈ I, S ⊆ U ∧ size S ≤ n)
    (hv : ∀ S ∈ I, |v S| * 3^(size S) * tax n (L+1) ≤ 1) :
    tinyError n L (∑ S ∈ I, v S) := by
  let V := fun d => ∑ S ∈ I.filter (fun S => size S = d), v S
  have he (d : ℕ) : |V d| * tax n (L+1) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^d)
    rw [one_mul,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
      (by positivity)) (tax_pos _ _).le).trans ?_
    rw [sum_mul,sum_mul]
    refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro S hs
      rw [← (mem_filter.mp hs).2]
      exact hv _ (mem_filter.mp hs).1
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast layer_count hu (fun _ hs => (hI _ hs).1) d
  have ht (S : Batch) (hs : S ∈ I) : size S ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hI S hs).2)
  rw [tinyError,← sum_fiberwise_of_maps_to ht v]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n+1 by positivity)
  rw [one_mul,mul_assoc,← tax_succ]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (tax_pos _ _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ 1 (fun d _ => he d)).trans_eq ?_
  rw [card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]

variable {u : R3 → ℝ} {Z₀ : ℝ}

theorem Distribution.marked (H : Distribution n b (L+1) lam h u Z₀)
    (hb : b ≤ n) (hm : size J + m ≤ b) (hJ : PList J) (hj : avoids J h)
    (hu : PList U) (hh : avoids U h) (hd : Disjoint J U) (e : Bool) :
    tinyError n L ((joint n lam h u (fun G => tests J G * rule m e U G) -
      Z₀ * gmass J * mainTerm m e U) * 3^(size J)) := by
  let A := admissible m e U
  let E := fun S => (joint n lam h u (tests (J ∪ S)) - Z₀ * gmass (J ∪ S))
  have hI (S : Batch) (hs : S ∈ A) : S ⊆ U ∧ size S ≤ m :=
    ⟨(adm_mem.mp hs).1,(adm_mem.mp hs).2.size_le⟩
  have hi (S : Batch) (hs : S ∈ A) :
      |sign S.card * E S * 3^(size J)| * 3^(size S) * tax n (L+1) ≤ 1 := by
    have hsub := (hI S hs).1
    have hd' := hd.mono_right hsub
    have hP := join_list hJ (p_sub hu hsub)
    have hsub₁ : avoids (J ∪ S) h := fun P hp =>
      (mem_union.mp hp).elim (hj P) (hh.subset hsub P)
    have ht := H (J ∪ S) hP (by rw [size_join hd'];have := (hI S hs).2;omega)
      (coprime_of_avoids hP hsub₁)
    rw [abs_mul,abs_mul,abs_sign,one_mul,abs_of_pos (by positivity : (0:ℝ) < 3^(size J))]
    rw [size_join hd',pow_add,← mul_assoc] at ht
    exact ht
  have hsmall := tiny_layers (L := L) (I := A) hu (fun S hs =>
    ⟨(hI S hs).1,by have := (hI S hs).2;omega⟩) hi
  have hv : (fun G => tests J G * rule m e U G) = fun G =>
      ∑ S ∈ A, sign S.card * tests (J ∪ S) G := by
    funext G
    rw [rule,mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have hsub := (hI S hs).1
    rw [test_join hJ (p_sub hu hsub) (hd.mono_right hsub),mul_left_comm]
  rw [hv,joint_right,mainTerm,mul_sum,← sum_sub_distrib,sum_mul]
  refine Eq.mp (congrArg (tinyError n L) (sum_congr rfl fun S hs => ?_)) hsmall
  have hsub := (hI S hs).1
  unfold E
  rw [gmass_join (hd.mono_right hsub)]
  ring

theorem Distribution.rule (H : Distribution n b (L+1) lam h u Z₀)
    (hb : b ≤ n) (hm : m ≤ b) (hu : PList U) (hh : avoids U h) (e : Bool) :
    tinyError n L (joint n lam h u (Paired.rule m e U) - Z₀ * mainTerm m e U) := by
  have hs : PList ∅ := fun _ hp => (notMem_empty _ hp).elim
  have ha : avoids ∅ h := fun _ hp => (notMem_empty _ hp).elim
  have ht := H.marked (m := m) hb (by rw [size_empty,zero_add];exact hm) hs ha hu hh (by simp) e
  simpa [tests,combined_empty,gmass,size_empty] using ht

/- Reverse the allowed chains at a fixed residual degree r. -/
namespace Back
variable {r q A t : ℕ}

def cost (e : Bool) := need (!e) - 1
def unit (e : Bool) : ℝ := if e then 6 else 5
def ratio (e : Bool) (r A : ℕ) := max (need e : ℝ) ((r:ℝ)/A)
def budget (e : Bool) (r A : ℕ) := unit e * (ratio e r A - 1)^2
def rate : ℝ := 1.02
def step (P : R3) : ℝ := rate * density P
def weight (S : Batch) := rate^S.card * gmass S

theorem cost_pos (e : Bool) : 1 ≤ cost e := by cases e <;> decide
theorem unit_pos (e : Bool) : 0 < unit e := by cases e <;> norm_num [unit]
theorem ratio_ge (e : Bool) (r A : ℕ) : 2 ≤ ratio e r A :=
  le_trans (by exact_mod_cast need_ge e) (le_max_left _ _)
theorem budget_ge (e : Bool) (r A : ℕ) : 5 ≤ budget e r A := by
  have h := ratio_ge e r A
  have hu : 5 ≤ unit e := by cases e <;> norm_num [unit]
  exact hu.trans (le_mul_of_one_le_right (unit_pos e).le (one_le_pow₀ (by linarith)))
theorem budget_pos (e : Bool) (r A : ℕ) : 0 < budget e r A :=
  lt_of_lt_of_le (by norm_num) (budget_ge e r A)
theorem step_pos (hu : PList U) (hp : P ∈ U) : 0 < step P :=
  mul_pos (by norm_num [rate]) (density_bound (hu P hp).1 (hu P hp).2).1
theorem weight_pos (hs : PList S) : 0 < weight S :=
  mul_pos (pow_pos (by norm_num [rate]) _) (gmass_pos hs)

theorem budget_step (he : cost e * d < r) (hd : 0 < d) :
    budget (!e) (r+d) d = unit (!e) * ((r:ℝ)/d)^2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : need (!e) * d ≤ r+d := by
    unfold cost at he
    have h : need (!e) = (need (!e) - 1) + 1 := by have := need_ge (!e);omega
    rw [h,add_mul,one_mul];omega
  rw [budget,ratio,max_eq_right ((le_div_iff₀ hd').mpr (by exact_mod_cast hc)),Nat.cast_add,add_div,div_self hd'.ne',add_sub_cancel_right]

theorem short_step (he : cost e * d < r) (hA : 0 < A) (hd : A ≤ d) :
    budget (!e) (r+d) d ≤ 5 * budget e r A := by
  have hr := ratio_ge e r A
  have ht : (r:ℝ)/d ≤ ratio e r A :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hA : (0:ℝ)<A)
      (by exact_mod_cast hd)).trans (le_max_right _ _)
  have hu : unit (!e) ≤ 6 := by cases e <;> norm_num [unit]
  have hv : 5 ≤ unit e := by cases e <;> norm_num [unit]
  rw [budget_step he (by omega),budget]
  refine (mul_le_mul hu (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _) (by norm_num)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
    (by norm_num : (0:ℝ)≤5))
  nlinarith [sq_nonneg (ratio e r A-2)]

theorem step_sum {I : Batch} (hi : I ⊆ primes d) (hd : 200 ≤ d) :
    ∑ P ∈ I, step P ≤ 1.03/(d:ℝ) := by
  have h₁ : (103:ℝ) ≤ 3^d :=
    (by norm_num : (103:ℝ) ≤ 3^5).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₂ : (d:ℝ)*I.card ≤ 3^d := by
    exact_mod_cast (Nat.mul_le_mul_left d (card_le_card hi)).trans (prime_mass (by omega))
  have h₀ : (0:ℝ) < d := by exact_mod_cast (by omega : 0<d)
  have hs (P : R3) (hp : P ∈ I) : step P = 1.02 * (1/((3:ℝ)^d-1)) := by
    rw [step,density,(prime_mem.mp (hi hp)).2.2,rate]
  rw [sum_congr rfl hs,sum_const,nsmul_eq_mul,le_div_iff₀ h₀]
  field_simp
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem telescoping (r d : ℕ) (hd : 200 ≤ d) :
    1.03/(d:ℝ)*((r:ℝ)/d)^2 ≤ 0.52 * (((r:ℝ)/d)^2-((r:ℝ)/(d+1))^2) := by
  have h₀ : (200:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (0:ℝ) < d := by linarith
  have h : 1.03/(d:ℝ)*(1/(d:ℝ))^2 ≤ 0.52*((1/(d:ℝ))^2-(1/(d+1:ℝ))^2) := by
    field_simp
    nlinarith [sq_nonneg ((d:ℝ)-200)]
  calc
    _ = (1.03/(d:ℝ)*(1/(d:ℝ))^2)*(r:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

theorem quadratics (x : ℝ) (he : (need e:ℝ) ≤ x) :
    unit (!e) * (0.52 * (x^2 - 0.98 * (cost e:ℝ)^2)) ≤
      0.9 * (unit e * (x-1)^2) := by
  cases e <;> norm_num [need,unit,cost] at * <;> nlinarith [sq_nonneg (x-3),sq_nonneg (x-3.2)]

theorem sum_interval (e : Bool) (r A : ℕ) (hq : 200 ≤ q) (ha : A ≤ q) (hA : 0 < A)
    (ht : t = r / cost e) :
    unit (!e) * (∑ d ∈ Ico q (t+1), 1.03/(d:ℝ)*((r:ℝ)/d)^2) ≤
      0.9 * budget e r A := by
  by_cases he : q ≤ t
  case neg =>
    rw [Ico_eq_empty_of_le (by omega : t+1≤q),sum_empty,mul_zero]
    exact mul_nonneg (by norm_num) (budget_pos _ _ _).le
  have h₁ := Nat.div_mul_le_self r (cost e)
  rw [← ht] at h₁
  have h₂ : (0.99:ℝ) * cost e ≤ r/(t+1:ℝ) := by
    have hh : (t:ℝ) * cost e ≤ r := by exact_mod_cast h₁
    have h₀ : (200:ℝ) ≤ t := by exact_mod_cast hq.trans he
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (Nat.cast_nonneg (α := ℝ) (cost e))]
  have h₃ : (r:ℝ)/q ≤ ratio e r A :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hA : (0:ℝ)<A)
      (by exact_mod_cast ha)).trans (le_max_right _ _)
  refine le_trans ?_ (quadratics (e := e) (ratio e r A) (le_max_left _ _))
  apply mul_le_mul_of_nonneg_left _ (unit_pos _).le
  let F := fun d : ℕ => -((r:ℝ)/d)^2
  have hstep (d : ℕ) (hd : d ∈ Ico q (t+1)) :
      1.03/(d:ℝ)*((r:ℝ)/d)^2 ≤ 0.52*(F (d+1) - F d) := by
    rw [show F (d+1)-F d = ((r:ℝ)/d)^2 - ((r:ℝ)/(d+1))^2 by unfold F;rw [Nat.cast_add,Nat.cast_one];ring]
    exact telescoping _ _ (hq.trans (mem_Ico.mp hd).1)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum,sum_Ico_sub F (by omega)]
  unfold F
  rw [Nat.cast_add,Nat.cast_one]
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
  nlinarith [sq_nonneg (cost e:ℝ)]

def candidates (U : Batch) (e : Bool) (r A : ℕ) :=
  U.filter fun P => A ≤ P.natDegree ∧ cost e * P.natDegree < r

theorem long_step (hu : PList U) (e : Bool) (r : ℕ) (hA : 0 < A) :
    (∑ P ∈ (candidates U e r A).filter (fun P => ¬P.natDegree < 200),
      step P * budget (!e) (r+P.natDegree) P.natDegree) ≤ 0.9 * budget e r A := by
  let I := (candidates U e r A).filter (fun P => ¬P.natDegree < 200)
  let V := fun P : R3 => step P * budget (!e) (r+P.natDegree) P.natDegree
  let t := r / cost e
  let q := max A 200
  have hi (P : R3) (hp : P ∈ I) : P.natDegree ∈ Ico q (t+1) := by
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    obtain ⟨_,ha,hr⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨max_le ha (le_of_not_gt hq),Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (cost_pos e)).mpr (by rw [mul_comm];exact hr.le))⟩
  refine le_trans ?_ (sum_interval e r A (le_max_right A 200) (le_max_left A 200) hA rfl)
  rw [← sum_fiberwise_of_maps_to hi V,mul_sum]
  refine sum_le_sum fun d hd => ?_
  let J := I.filter (fun P => P.natDegree = d)
  have hj : J ⊆ primes d := by
    intro P hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have h := (mem_filter.mp (mem_filter.mp hp).1).1
    exact prime_mem.mpr ⟨(hu P h).1,(hu P h).2,he⟩
  have hd₀ : 200 ≤ d := (le_max_right _ _).trans (mem_Ico.mp hd).1
  have he (P : R3) (hp : P ∈ J) : V P = step P * (unit (!e)*((r:ℝ)/d)^2) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have h := (mem_filter.mp (mem_filter.mp hp).1).2.2
    rw [he] at h
    unfold V
    rw [he,budget_step h (by omega)]
  rw [sum_congr rfl he,← sum_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (step_sum hj hd₀)
    (sq_nonneg _)) (unit_pos _).le

theorem turn_twice (e : Bool) (k : ℕ) : turn (turn e k) k = e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [turn_succ,turn_succ,turn_flip,ih,Bool.not_not]

def backSet (U : Batch) (e : Bool) (r A : ℕ) :=
  U.powerset.filter fun S => allowed (size S+r) (turn e S.card) S ∧ ∀ P ∈ S, A ≤ P.natDegree

theorem back_mem :
    S ∈ backSet U e r A ↔ S ⊆ U ∧ allowed (size S+r) (turn e S.card) S ∧ ∀ P ∈ S, A ≤ P.natDegree := by
  rw [backSet,mem_filter,mem_powerset]

theorem back_intro (hs : S ∈ admissible m e U) (hr : size S + r = m)
    (ha : ∀ P ∈ S, A ≤ P.natDegree) : S ∈ backSet U (turn e S.card) r A := by
  rw [back_mem,hr,turn_twice]
  exact ⟨(adm_mem.mp hs).1,(adm_mem.mp hs).2,ha⟩

theorem back_erase (hs : S ∈ backSet U e r A) (hp : P ∈ S) (hb : before (S.erase P) {P}) :
    P ∈ candidates U e r A ∧ S.erase P ∈ backSet (U.erase P) (!e) (r+P.natDegree) P.natDegree := by
  obtain ⟨hs,hw,ha⟩ := back_mem.mp hs
  have h₀ : turn e S.card = turn (!e) (S.erase P).card := by
    rw [← card_erase_add_one hp,turn_succ,turn_flip]
  rw [h₀] at hw
  obtain ⟨hw,hx⟩ := (low_step hb).mp (by rwa [erase_join hp] : allowed (size S+r) (turn (!e) (S.erase P).card) _)
  rw [passes,turn_twice] at hx
  have he := erase_size hp
  have hd : cost e * P.natDegree < r := by
    rw [show need (!e) = cost e + 1 by unfold cost;have := need_ge (!e);omega,add_mul,one_mul] at hx
    omega
  refine ⟨mem_filter.mpr ⟨hs hp,ha P hp,hd⟩,back_mem.mpr ⟨erase_subset_erase _ hs,?_,?_⟩⟩
  · rwa [show size (S.erase P)+(r+P.natDegree)=size S+r by omega]
  exact fun Q hq => deg_rho (hb Q hq P (mem_singleton_self _)).le

theorem weight_erase (hp : P ∈ S) : weight S = step P * weight (S.erase P) := by
  have h : gmass S = density P * gmass (S.erase P) := by
    rw [← gmass_single,← gmass_join (disjoint_singleton_left.mpr (notMem_erase _ _)),join_erase hp]
  rw [weight,h,← card_erase_add_one hp,pow_succ,step,weight]
  ring

theorem back_sum (hu : PList U) (e : Bool) (r A : ℕ) :
    (∑ S ∈ backSet U e r A, weight S) ≤
      1 + ∑ P ∈ candidates U e r A, step P *
        ∑ T ∈ backSet (U.erase P) (!e) (r+P.natDegree) P.natDegree, weight T := by
  have hem : ∅ ∈ backSet U e r A := back_mem.mpr ⟨empty_subset _,empty_ok _ _,by simp⟩
  let I := (backSet U e r A).erase ∅
  have hx (S : Batch) : ∃ P, S ∈ I → P ∈ S ∧ before (S.erase P) {P} := by
    by_cases hs : S ∈ I
    · obtain ⟨P,hp,hb⟩ := low_exists (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
      exact ⟨P,fun _ => ⟨hp,hb⟩⟩
    exact ⟨0,fun h => (hs h).elim⟩
  choose P hP using hx
  let X := fun S : Batch => (⟨P S,S.erase (P S)⟩ : (_ : R3) × Batch)
  rw [← add_sum_erase _ _ hem,show weight ∅=1 by simp [weight,gmass]]
  refine add_le_add le_rfl ?_
  simp only [mul_sum]
  rw [sum_sigma' (σ := fun _ : R3 => Batch)]
  refine sum_le_sum_of_injOn X ?_ ?_ ?_ ?_
  · intro S hs T ht he
    have h := congrArg (fun i : (_ : R3) × Batch => {i.1} ∪ i.2) he
    simpa only [X,join_erase (hP _ hs).1,join_erase (hP _ ht).1] using h
  · refine image_subset_iff.mpr fun S hs => ?_
    exact mem_sigma.mpr (back_erase (mem_erase.mp hs).2 (hP _ hs).1 (hP _ hs).2)
  · exact fun S hs => (weight_erase (hP _ hs).1).le
  · rintro ⟨Q,T⟩ ht _
    obtain ⟨hp,ht⟩ := mem_sigma.mp ht
    exact mul_nonneg (step_pos hu (mem_filter.mp hp).1).le
      (weight_pos (p_sub hu ((back_mem.mp ht).1.trans (erase_subset _ _)))).le

def smalls (U : Batch) := U.filter (fun P => P.natDegree < 200)
def many := ((3^201:ℕ):ℝ)+1
def coeff (U : Batch) := 10 * (1000*many)^(smalls U).card


theorem many_ge : 1 ≤ many := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem many_pos : 0 < many := zero_lt_one.trans_le many_ge
theorem size_ge : 1 ≤ 1000*many := by linarith [many_ge]
theorem coeff_ge (U : Batch) : 10 ≤ coeff U :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ size_ge)
theorem coeff_pos (U : Batch) : 0 < coeff U := lt_of_lt_of_le (by norm_num) (coeff_ge _)

theorem smalls_le (U : Batch) : (smalls U).card ≤ 3^201 := by
  rw [← card_range (3^201)]
  exact card_le_card_of_injOn rho (fun _ hp => mem_range.mpr (rho_bound (mem_filter.mp hp).2)) rho_inj.injOn
theorem universal_spec : ∃ u : ℝ, 10 ≤ u ∧ ∀ U : Batch, coeff U ≤ u :=
  ⟨10 * (1000*many)^(3^201:ℕ),le_mul_of_one_le_right (by norm_num) (one_le_pow₀ size_ge),
    fun U => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ size_ge (smalls_le U)) (by norm_num)⟩
def universal := Classical.choose universal_spec
theorem universal_ge : 10 ≤ universal := (Classical.choose_spec universal_spec).1
theorem coeff_le (U : Batch) : coeff U ≤ universal := (Classical.choose_spec universal_spec).2 U
theorem coeff_mono (ht : T ⊆ U) : coeff T ≤ coeff U :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ size_ge (card_le_card (filter_subset_filter _ ht)))
    (by norm_num)
theorem coeff_erase (hp : P ∈ U) (hd : P.natDegree < 200) :
    coeff (U.erase P) * (1000*many) = coeff U := by
  have he : smalls (U.erase P) = (smalls U).erase P := by
    ext; simp [smalls,and_assoc]
  rw [coeff,coeff,mul_assoc,← pow_succ,he,card_erase_add_one (show P ∈ smalls U from mem_filter.mpr ⟨hp,hd⟩)]

theorem step_le (hu : PList U) (hp : P ∈ U) : step P ≤ 1 := by
  have h : 3 ≤ (3:ℝ)^P.natDegree := by
    simpa using pow_le_pow_right₀ (by norm_num : 1≤(3:ℝ))
      ((hu P hp).1.natDegree_pos_of_not_isUnit (hu P hp).2.not_isUnit)
  rw [step,rate,density,← mul_div_assoc,mul_one,div_le_iff₀ (by linarith)]
  linarith

theorem small_total (hu : PList U) (e : Bool) (r : ℕ) (hA : 0 < A) :
    (∑ P ∈ smalls (candidates U e r A),
      step P * (coeff (U.erase P) * budget (!e) (r+P.natDegree) P.natDegree)) ≤
    0.01 * (coeff U * budget e r A) := by
  let I := smalls (candidates U e r A)
  have h : I.card ≤ 3^201 := smalls_le _
  have hi : (I.card:ℝ) ≤ many := (Nat.cast_le.mpr h).trans
    (le_add_of_nonneg_right zero_le_one)
  let W := 0.01 * (coeff U * budget e r A)
  have hw : 0 ≤ W := mul_nonneg (by norm_num) (mul_nonneg (coeff_pos U).le (budget_pos _ _ _).le)
  refine (sum_le_card_nsmul _ _ (W / many) ?_).trans ?_
  · intro P hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hp,ha,he⟩ := mem_filter.mp hp
    refine (mul_le_of_le_one_left (mul_nonneg (coeff_pos _).le (budget_pos _ _ _).le)
      (step_le hu hp)).trans ?_
    refine (mul_le_mul_of_nonneg_left (short_step he hA ha) (coeff_pos _).le).trans ?_
    rw [le_div_iff₀ many_pos]
    unfold W
    rw [← coeff_erase hp hd]
    have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
        x*(5*y)*z ≤ 0.01*(x*(1000*z)*y) := by nlinarith [mul_nonneg (mul_nonneg hx hy) hz]
    exact aux _ _ _ (coeff_pos _).le (budget_pos _ _ _).le many_pos.le
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ many_pos,mul_comm W]
  exact mul_le_mul_of_nonneg_right hi hw

theorem long_total (hu : PList U) (e : Bool) (r : ℕ) (hA : 0 < A) :
    (∑ P ∈ (candidates U e r A).filter (fun P => ¬P.natDegree < 200),
      step P * (coeff (U.erase P) * budget (!e) (r+P.natDegree) P.natDegree)) ≤
    0.9 * (coeff U * budget e r A) := by
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (long_step hu e r hA) (coeff_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun P hp => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (coeff_mono (erase_subset _ _))
    (mul_nonneg (step_pos hu (mem_filter.mp (mem_filter.mp hp).1).1).le (budget_pos _ _ _).le)

theorem back_bound (hu : PList U) (e : Bool) (r : ℕ) (hA : 0 < A) :
    ∑ S ∈ backSet U e r A, weight S ≤ coeff U * budget e r A := by
  induction U using Finset.strongInductionOn generalizing e r A with
  | _ U ih =>
    refine (back_sum hu e r A).trans ?_
    let R := fun P : R3 => step P * (coeff (U.erase P) * budget (!e) (r+P.natDegree) P.natDegree)
    apply le_trans (b := 1 + ∑ P ∈ candidates U e r A, R P)
    · refine add_le_add le_rfl (sum_le_sum fun P hp => ?_)
      obtain ⟨hp,ha,_⟩ := mem_filter.mp hp
      exact mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hp) (p_sub hu (erase_subset _ _)) _ _
        (hA.trans_le ha)) (step_pos hu hp).le
    have hx := add_le_add (small_total hu e r hA) (long_total hu e r hA)
    have hh : 10 * 5 ≤ coeff U * budget e r A :=
      mul_le_mul (coeff_ge _) (budget_ge _ _ _) (by norm_num) (coeff_pos _).le
    unfold smalls at hx
    rw [sum_filter_add_sum_filter_not] at hx
    unfold R
    linarith

theorem length_bound (hs : S ∈ backSet U e r A) :
    r + size S ≤ r * 2^S.card := by
  induction S using Finset.strongInductionOn generalizing r U e A with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hh
    · simp [size_empty]
    obtain ⟨P,hp,hb⟩ := low_exists hh
    obtain ⟨hc,ht⟩ := back_erase hs hp hb
    have h := ih _ (erase_ssubset hp) ht
    have hd : P.natDegree ≤ r := (Nat.le_mul_of_pos_left _ (cost_pos e)).trans
      (mem_filter.mp hc).2.2.le
    have he := erase_size hp
    rw [← card_erase_add_one hp,pow_succ',← mul_assoc]
    exact le_trans (by omega) (h.trans (Nat.mul_le_mul_right _ (by omega : r+P.natDegree ≤ r*2)))

theorem rate_big : 2 ≤ rate^50 := by norm_num [rate]

variable {I : Finset ℕ} {B : ℕ}

def start (B : ℕ) := B^3 * (B^40)^50

theorem grow (hB : 1 ≤ B) (hr : r ≤ B^3) (hm : start B ≤ r + size S)
    (hs : S ∈ backSet U e r A) : (B:ℝ)^40 ≤ rate^S.card := by
  have hh : B^3 * (B^40)^50 ≤ B^3 * 2^S.card :=
    hm.trans ((length_bound hs).trans (Nat.mul_le_mul_right _ hr))
  have ht := le_of_mul_le_mul_left hh (by positivity : 0 < B^3)
  have hv : ((B:ℝ)^40)^50 ≤ 2^S.card := by exact_mod_cast ht
  refine le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (pow_nonneg (by norm_num [rate] : 0 ≤ rate) S.card) ?_
  rw [← pow_mul rate,mul_comm S.card,pow_mul rate]
  exact hv.trans (pow_le_pow_left₀ (by norm_num) rate_big _)

def ends (I : Finset ℕ) (U : Batch) (e : Bool) (r A : ℕ) :=
  U.powerset.filter fun S => size S+r ∈ I ∧ allowed (size S+r) e S ∧ ∀ P ∈ S, A ≤ P.natDegree

theorem ends_mem : S ∈ ends I U e r A ↔
    S ⊆ U ∧ size S+r ∈ I ∧ allowed (size S+r) e S ∧ ∀ P ∈ S, A ≤ P.natDegree := by
  rw [ends,mem_filter,mem_powerset]

theorem ends_back (hs : S ∈ ends I U e r A) : S ∈ backSet U (turn e S.card) r A := by
  obtain ⟨hu,_,h,h'⟩ := ends_mem.mp hs
  exact back_intro (adm_mem.mpr ⟨hu,h⟩) rfl h'

theorem ends_bound (hu : PList U) (I : Finset ℕ) (r : ℕ) (hA : 0 < A) (e : Bool) :
    (∑ S ∈ ends I U e r A, weight S) ≤
      universal * budget true r A + universal * budget false r A := by
  have hs : ends I U e r A ⊆ backSet U true r A ∪ backSet U false r A := by
    intro S hS
    have h := ends_back hS
    cases he : turn e S.card
    · rw [he] at h;exact mem_union_right _ h
    rw [he] at h;exact mem_union_left _ h
  have hpos (S : Batch) (hs : S ∈ backSet U true r A ∪ backSet U false r A) :
      0 ≤ weight S := by
    rcases mem_union.mp hs with hs|hs <;> exact (weight_pos (p_sub hu (back_mem.mp hs).1)).le
  have h₀ := sum_union_inter (s₁ := backSet U true r A) (s₂ := backSet U false r A) (f := weight)
  have h₁ := sum_nonneg (s := backSet U true r A ∩ backSet U false r A)
    (fun S hS => hpos S (mem_union_left _ (mem_inter.mp hS).1))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun S hS _ => hpos S hS)).trans ?_
  have hb (e : Bool) : ∑ S ∈ backSet U e r A, weight S ≤ universal * budget e r A :=
    (back_bound hu e r hA).trans (mul_le_mul_of_nonneg_right (coeff_le U) (budget_pos _ _ _).le)
  exact (le_add_of_nonneg_right h₁).trans (h₀.le.trans (add_le_add (hb true) (hb false)))

theorem budget_le (_hA : 0 < A) {q : ℝ} (hq : 3 ≤ q) (hh : (r:ℝ)/A ≤ q) (e : Bool) :
    budget e r A ≤ 6*q^2 := by
  have h : ratio e r A ≤ q := max_le (by cases e <;> norm_num [need] <;> linarith) hh
  rw [budget]
  exact mul_le_mul (by cases e <;> norm_num [unit]) (pow_le_pow_left₀
    (by linarith [ratio_ge e r A]) (by linarith) 2) (sq_nonneg _) (by norm_num)

theorem ends_basic (hu : PList U) (I : Finset ℕ) (hA : 0 < A) {q : ℝ}
    (hq : 3 ≤ q) (hh : (r:ℝ)/A ≤ q) (e : Bool) :
    (∑ S ∈ ends I U e r A, weight S) ≤ 12 * universal * q^2 := by
  have hx (e : Bool) : universal * budget e r A ≤ universal * (6*q^2) :=
    mul_le_mul_of_nonneg_left (budget_le hA hq hh e) (by linarith [universal_ge])
  exact (ends_bound hu I r hA e).trans ((add_le_add (hx true) (hx false)).trans_eq (by ring))

theorem ends_small (hB : 3 ≤ B) (hu : PList U) (hi : ∀ m ∈ I, start B ≤ m)
    (hr : r ≤ B^3) (e : Bool) :
    (∑ S ∈ ends I U e r 1, gmass S) ≤ 12 * universal / (B:ℝ)^34 := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0<B)
  have hv : 3 ≤ (B:ℝ)^3 := by
    exact_mod_cast hB.trans (Nat.le_self_pow (by decide) _)
  have hh : (r:ℝ)/(1:ℕ) ≤ (B:ℝ)^3 := by rw [Nat.cast_one,div_one];exact_mod_cast hr
  have hpos : 0 < (B:ℝ)^40 := by positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [sum_mul]
  refine (sum_le_sum (g := weight) ?_).trans ((ends_basic hu I (Nat.lt_succ_self 0) hv hh e).trans_eq ?_)
  · intro S hs
    have h := ends_mem.mp hs
    have ht := grow (by omega) hr (by rw [add_comm];exact hi _ h.2.1) (ends_back hs)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ht (gmass_pos (p_sub hu h.1)).le
  rw [← pow_mul,show 40 = 34 + 3*2 by decide,pow_add,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem ends_tie (hu : PList U) (I : Finset ℕ) (hd : 0 < d) (e : Bool) :
    (∑ S ∈ ends I U e (3*d) d, gmass S) ≤ 108 * universal := by
  have hh : ((3*d:ℕ):ℝ)/d ≤ 3 := by
    rw [div_le_iff₀ (by positivity)];norm_num
  refine (sum_le_sum (g := weight) ?_).trans ((ends_basic hu I hd (by norm_num) hh e).trans_eq (by ring))
  intro S hs
  exact le_mul_of_one_le_left (gmass_pos (p_sub hu (ends_mem.mp hs).1)).le
    (one_le_pow₀ (by norm_num [rate]))

theorem split_residual {V : Type*} [AddCommMonoid V] (I : Finset ℕ) (U : Batch)
    (e : Bool) (r A : ℕ) (w : Batch → V) :
    ∑ m ∈ I, ∑ S ∈ (admissible m e U).filter
      (fun S => size S+r=m ∧ ∀ P ∈ S, A ≤ P.natDegree), w S =
    ∑ S ∈ ends I U e r A, w S := by
  rw [sum_sigma' (σ := fun _ : ℕ => Batch)]
  refine sum_bij (fun i _ => i.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨m,S⟩ h
    obtain ⟨hm,hs⟩ := mem_sigma.mp h
    obtain ⟨hs,he,ha⟩ := mem_filter.mp hs
    exact ends_mem.mpr ⟨(adm_mem.mp hs).1,he.symm ▸ hm,he.symm ▸ (adm_mem.mp hs).2,ha⟩
  · rintro ⟨m,S⟩ h ⟨k,T⟩ h' he
    change S=T at he
    subst T
    have hx : m=k := (mem_filter.mp (mem_sigma.mp h).2).2.1.symm.trans (mem_filter.mp (mem_sigma.mp h').2).2.1
    rw [hx]
  · intro S hs
    obtain ⟨hu,hm,h,ha⟩ := ends_mem.mp hs
    exact ⟨⟨size S+r,S⟩,mem_sigma.mpr ⟨hm,mem_filter.mpr ⟨adm_mem.mpr ⟨hu,h⟩,rfl,ha⟩⟩,rfl⟩

def kernel (m : ℕ) (e : Bool) (U : Batch) (r A : ℕ) :=
  ∑ S ∈ (admissible m e U).filter (fun S => size S+r=m ∧ ∀ P ∈ S, A ≤ P.natDegree), gmass S

def smallMass (B m : ℕ) (e : Bool) (U : Batch) :=
  ∑ r ∈ range (B^3+1), kernel m e U r 1

def tieMass (B n m : ℕ) (e : Bool) (U : Batch) :=
  ∑ d ∈ Icc (B^2) n, kernel m e U (3*d) d / (d:ℝ)^3

theorem kernel_nonneg (hu : PList U) (m : ℕ) (e : Bool) (r A : ℕ) :
    0 ≤ kernel m e U r A :=
  sum_nonneg fun _ hs => (gmass_pos (p_sub hu (adm_mem.mp (mem_filter.mp hs).1).1)).le

theorem small_nonneg (hu : PList U) (B m : ℕ) (e : Bool) : 0 ≤ smallMass B m e U :=
  sum_nonneg fun _ _ => kernel_nonneg hu _ _ _ _

theorem tie_nonneg (hu : PList U) (B n m : ℕ) (e : Bool) : 0 ≤ tieMass B n m e U :=
  sum_nonneg fun _ _ => div_nonneg (kernel_nonneg hu _ _ _ _) (by positivity)

theorem small_sum (hB : 3 ≤ B) (hu : PList U) (hi : ∀ m ∈ I, start B ≤ m) (e : Bool) :
    (∑ m ∈ I, smallMass B m e U) ≤ 24 * universal / (B:ℝ)^31 := by
  simp only [smallMass]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (12*universal/(B:ℝ)^34) ?_).trans ?_
  · intro r hr
    simp only [kernel,split_residual]
    exact ends_small hB hu hi (Nat.le_of_lt_succ (mem_range.mp hr)) e
  have hb : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hh : 1 ≤ (B:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
  have h₀ : 0 < universal := lt_of_lt_of_le (by norm_num) universal_ge
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (by linarith : (B:ℝ)^3+1 ≤ 2*B^3)
    (by positivity : 0 ≤ 12*universal/(B:ℝ)^34)).trans_eq ?_
  rw [show 34=3+31 by decide,pow_add]
  field_simp
  ring

theorem invSq_sum (hq : 1 ≤ q) (n : ℕ) :
    ∑ d ∈ Icc q n, 1/(d:ℝ)^2 ≤ 2 := by
  by_cases ht : q ≤ n
  case neg => rw [Icc_eq_empty_of_lt (by omega : n < q),sum_empty];norm_num
  let F := fun d : ℕ => -(2:ℝ)/d
  have hh (d : ℕ) (hd : d ∈ Ico q (n+1)) :
      1/(d:ℝ)^2 ≤ F (d+1)-F d := by
    have h : (1:ℝ) ≤ d := by exact_mod_cast hq.trans (mem_Ico.mp hd).1
    have hd' : 0 < (d:ℝ) := by linarith
    unfold F
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  rw [show Icc q n = Ico q (n+1) by ext;rw [mem_Icc,mem_Ico,Nat.lt_succ_iff]]
  refine (sum_le_sum hh).trans ?_
  rw [sum_Ico_sub F (by omega)]
  have h : 2/(q:ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hq)
  have h' : 0 ≤ 2/((n+1:ℕ):ℝ) := by positivity
  unfold F
  rw [neg_div,neg_div]
  linarith

theorem tie_sum (hB : 3 ≤ B) (hu : PList U) (I : Finset ℕ) (n : ℕ) (e : Bool) :
    (∑ m ∈ I, tieMass B n m e U) ≤ 216 * universal / (B:ℝ)^2 := by
  have hb : 1 ≤ B^2 := Nat.one_le_pow 2 B (by omega)
  have hu₀ : 0 < universal := lt_of_lt_of_le (by norm_num) universal_ge
  have hb₀ : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  simp only [tieMass]
  rw [sum_comm]
  apply le_trans (b := (108*universal / (B:ℝ)^2) * ∑ d ∈ Icc (B^2) n, 1/(d:ℝ)^2)
  · rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have h := (mem_Icc.mp hd).1
    have hd₀ : 0<d := hb.trans h
    simp only [← sum_div,kernel,split_residual]
    refine (div_le_div_of_nonneg_right (ends_tie hu I hd₀ e) (by positivity : 0 ≤ (d:ℝ)^3)).trans ?_
    rw [pow_succ' (d:ℝ) 2,show ∀ x y z : ℝ, x/(y*z)=x/y/z by intros;ring,one_div,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast h)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (invSq_sum hb n) (by positivity)).trans_eq ?_
  ring

def nice (B n m : ℕ) (e : Bool) (U : Batch) :=
  n * ((B:ℝ)^20 * smallMass B m e U + tieMass B n m e U) ≤ 240 * universal / (B:ℝ)

theorem choose_nice (hB : 3 ≤ B) (hu : PList U) (hi : ∀ m ∈ I, start B ≤ m)
    (hn : 1 ≤ n) (hc : n ≤ B * I.card) (e : Bool) :
    ∃ m ∈ I, nice B n m e U := by
  have hu₀ : 0 < universal := lt_of_lt_of_le (by norm_num) universal_ge
  have hb₀ : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have h₁ : (B:ℝ)^20 * ∑ m ∈ I, smallMass B m e U ≤ 24 * universal / (B:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left (small_sum hB hu hi e) (by positivity)).trans ?_
    rw [show 31=20+11 by decide,pow_add,show ∀ x y z : ℝ, x/(y*z)=x/y/z by intros;ring,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hb (by decide))
  have h₂ := add_le_add h₁ (tie_sum hB hu I n e)
  have h₃ : (24*universal/(B:ℝ)^2 + 216*universal/(B:ℝ)^2)*n ≤
      I.card * (240 * universal / B) := by
    refine (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ B*(I.card:ℝ) by exact_mod_cast hc)
      (by positivity)).trans_eq ?_
    field_simp
    ring
  have hpos : I.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun hh => by
    rw [hh,mul_zero] at hc;omega)
  by_contra! h
  have ht (m : ℕ) (hm : m ∈ I) :
      240*universal/B < ((B:ℝ)^20 * smallMass B m e U + tieMass B n m e U)*n := by
    rw [mul_comm _ (n:ℝ)]
    exact lt_of_not_ge (h m hm)
  have hh := sum_lt_sum_of_nonempty hpos ht
  rw [sum_const,nsmul_eq_mul,← sum_mul,sum_add_distrib,← mul_sum] at hh
  exact hh.not_ge ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans h₃)

end Back

theorem gmass_layer (hu : PList U) (k : ℕ) :
    ∑ S ∈ primeLayer U k, gmass S ≤ 4 := by
  have he : Nat.card Field3 = 3 := by rw [Nat.card_eq_fintype_card];exact ZMod.card _
  have hh := FqMonicThree.RayApprox.prime_layer_totient U hu k (by rw [he])
  rw [he,Nat.cast_ofNat] at hh
  norm_num [FqMonicThree.RayApprox.layerTotientWeight] at hh
  simpa [gmass,density] using hh

theorem gmass_cap {I : Finset Batch} (hu : PList U) (hi : ∀ S ∈ I, S ⊆ U ∧ size S ≤ m) :
    ∑ S ∈ I, gmass S ≤ (m+1:ℝ)*4 := by
  have h (S : Batch) (hs : S ∈ I) : size S ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hi _ hs).2)
  rw [← sum_fiberwise_of_maps_to h gmass]
  refine (sum_le_card_nsmul _ _ 4 ?_).trans_eq ?_
  · intro d _
    have he : I.filter (fun S => size S = d) ⊆ primeLayer U d :=
      fun S hs => mem_filter.mpr
        ⟨mem_powerset.mpr (hi _ (mem_filter.mp hs).1).1,(mem_filter.mp hs).2⟩
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ hs _ =>
      (gmass_pos (p_sub hu (mem_powerset.mp (mem_filter.mp hs).1))).le)).trans (gmass_layer hu d)
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem gmass_adm (hu : PList U) (m : ℕ) (e : Bool) :
    ∑ S ∈ admissible m e U, gmass S ≤ (m+1:ℝ)*4 :=
  gmass_cap hu fun _ hs => ⟨(adm_mem.mp hs).1,(adm_mem.mp hs).2.size_le⟩

namespace Back
variable {B : ℕ}

def shortCost (B m : ℕ) (S : Batch) := if m-size S ≤ B^3 then gmass S else 0

def tieCost (B n m : ℕ) (S : Batch) :=
  ∑ d ∈ Icc (B^2) n, if size S+3*d=m ∧ ∀ P ∈ S, d ≤ P.natDegree then gmass S/(d:ℝ)^3 else 0

theorem tieCost_pos (hs : PList S) (B n m : ℕ) : 0 ≤ tieCost B n m S := by
  refine sum_nonneg fun d _ => ?_
  split
  · exact div_nonneg (gmass_pos hs).le (by positivity)
  exact le_rfl

theorem tieCost_at (hs : PList S) (ht : tie m S d) (hd : d ∈ Icc (B^2) n) :
    gmass S/(d:ℝ)^3 ≤ tieCost B n m S := by
  unfold tieCost
  refine le_trans ?_ (single_le_sum (fun i _ => ?_) hd)
  · rw [ite_eq_left ht.2]
  split
  · exact div_nonneg (gmass_pos hs).le (by positivity)
  exact le_rfl

theorem cost_sum (hu : PList U) (B m : ℕ) (e : Bool) :
    ∑ S ∈ admissible m e U, shortCost B m S = smallMass B m e U := by
  simp only [smallMass,kernel,sum_filter]
  rw [sum_comm (s := range (B^3+1))]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,ha⟩ := adm_mem.mp hs
  have he := ha.size_le
  have hp (P : R3) (h : P ∈ S) : 1 ≤ P.natDegree :=
    (hu P (hs h)).1.natDegree_pos_of_not_isUnit (hu P (hs h)).2.not_isUnit
  rw [shortCost]
  split
  next hr =>
    rw [sum_eq_single_of_mem (m-size S) (mem_range.mpr (Nat.lt_succ_of_le hr)),
      ite_eq_left (show size S + (m-size S) = m ∧ ∀ P ∈ S, 1 ≤ P.natDegree from
        ⟨by omega,hp⟩)]
    exact fun r _ hh => ite_eq_right (fun h => hh (by have := h.1;omega))
  next hr =>
    symm
    refine sum_eq_zero fun r h => ite_eq_right fun hh => ?_
    have := mem_range.mp h;have := hh.1;omega

theorem tieCost_sum (U : Batch) (B n m : ℕ) (e : Bool) :
    ∑ S ∈ admissible m e U, tieCost B n m S = tieMass B n m e U := by
  simp only [tieCost,tieMass,kernel,sum_div,sum_filter,ite_div,zero_div]
  rw [sum_comm]

theorem collapse (hu : PList U) (B n m : ℕ) (e : Bool) {v : Batch → ℝ} {C D T : ℝ}
    (hT : 0 ≤ T)
    (hv : ∀ S ∈ admissible m e U, |v S| ≤
      C*shortCost B m S + D*tieCost B n m S + T*gmass S) :
    |∑ S ∈ admissible m e U, v S| ≤
      C*smallMass B m e U + D*tieMass B n m e U + T*((m+1:ℝ)*4) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hv).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,cost_sum hu,tieCost_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (gmass_adm hu m e) hT)
end Back
