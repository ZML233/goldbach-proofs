import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part12Gapped
-- SPDX-License-Identifier: Apache-2.0

-- Damage
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def exceptions (H : K[X]) (z j : ℕ) :=
  (hard (smallPrimes K z) j).filter fun F => ¬Rough (obstacle H z) F

lemma avoid_failure (hH : H ≠ 0)
    (h1 : Rough (smallPrimes K z) F) (h2 : ¬Rough (obstacle H z) F) :
    ∃ P ∈ obstacle H z, ¬P.natDegree ≤ z ∧ P ∣ F := by
  by_contra! hh
  exact h2 fun P hp hd => hh P hp (lt_of_not_ge fun hl =>
    h1 P (mem_smallPrimes.mpr ⟨((mem_obstacle hH).mp hp).1,hl⟩) hd) hd

lemma multiple_count_le (hm : A.Monic) (j : ℕ) :
    (((monics K j).filter (A ∣ ·)).card:ℝ) ≤ (Fintype.card K:ℝ)^j/normP A := by
  by_cases he : j < A.natDegree
  · rw [empty_multiples K he,card_empty,Nat.cast_zero,normP]
    positivity
  have hl := le_of_not_gt he
  rw [count_multiple hm hl,Nat.cast_pow,normP,le_div_iff₀ (by positivity),
    ←pow_add,Nat.sub_add_cancel hl]

lemma damaged (hH : H ≠ 0) (hd : H.natDegree ≤ n) (j z : ℕ) :
    ((exceptions H z j).card:ℝ) ≤ n*((Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^z) := by
  let S := (obstacle H z).filter (fun P => ¬ P.natDegree ≤ z)
  have hs : PrimeSet S := (obstacle_set _ _).sub (filter_subset _ _)
  have hS : S.card ≤ n := (hs.card_le hH (fun P hp =>
    ((mem_obstacle hH).mp (mem_filter.mp hp).1).2.resolve_left (mem_filter.mp hp).2)).trans hd
  let W (P : K[X]) := (monics K j).filter (P ∣ ·)
  have ht : exceptions H z j ⊆ S.biUnion W := by
    intro F hf
    obtain ⟨hg,hn⟩ := mem_filter.mp hf
    obtain ⟨hm,hr⟩ := mem_filter.mp hg
    obtain ⟨P,hp,hz,hP⟩ := avoid_failure hH hr hn
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hp,hz⟩,mem_filter.mpr ⟨hm,hP⟩⟩
  calc
    _ ≤ ∑ P ∈ S, ((W P).card:ℝ) := by exact_mod_cast (card_le_card ht).trans card_biUnion_le
    _ ≤ ∑ _P ∈ S, (Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^z := by
      refine sum_le_sum fun P hp => (multiple_count_le (hs P hp).1 j).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K))
          (le_of_not_ge (mem_filter.mp hp).2))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

lemma FieldStage.exception_bound (t : FieldStage r n) (hH : H ≠ 0) (hd : H.natDegree ≤ n)
    (j : ℕ) :
    ((exceptions H (r.zone n) j).card:ℝ) ≤ (Fintype.card K:ℝ)^j/r.factor n^100018 := by
  refine (damaged hH hd j _).trans ?_
  rw [←mul_div_assoc,mul_comm (n:ℝ)]
  exact scaled_le t.factor_one (by positivity)
    ((pow_le_pow_right₀ t.factor_one (by decide : 1+100018 ≤ 10000000)).trans t.zone_factor)
    (by rw [pow_one];exact le_trans (le_add_of_nonneg_right zero_le_one) t.n_size)

end
end ShiftFactor

-- Restore
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

lemma sum_compare {X : Type*} {S T : Finset X} {f g : X → ℝ}
    (h : ∀ x ∈ T, f x ≠ g x → x ∈ S ∧ |f x-g x| ≤ 1) :
    |∑ x ∈ T, f x| ≤ |∑ x ∈ T, g x| + (S.card:ℝ) := by
  have he : |(∑ x ∈ T, f x) - ∑ x ∈ T, g x| ≤ (S.card:ℝ) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ T, if x ∈ S then (1:ℝ) else 0 := by
        refine sum_le_sum fun x hx => ?_
        by_cases he : f x = g x
        · rw [he,sub_self,abs_zero]
          split <;> norm_num
        rw [ite_eq_left (h x hx he).1]
        exact (h x hx he).2
      _ ≤ _ := by
        rw [sum_boole]
        exact Nat.cast_le.mpr (card_le_card fun x hx => (mem_filter.mp hx).2)
  have hi := add_le_add (le_refl |∑ x ∈ T, g x|) he
  exact le_trans (by simpa only [add_sub_cancel] using abs_add_le (∑ x ∈ T, g x) ((∑ x ∈ T, f x)-∑ x ∈ T, g x)) hi

lemma sift_compare {T : Finset (K[X])} (hT : T ⊆ monics K j) (hH : H ≠ 0)
    (hu : ∀ F ∈ monics K j, |α F| ≤ 1) (z : ℕ) :
    |∑ F ∈ T, sift (obstacle H z) α F| ≤
      |∑ F ∈ T.filter (Rough (smallPrimes K z)), α F| + ((exceptions H z j).card:ℝ) := by
  rw [sum_filter]
  refine sum_compare fun F hF he => ?_
  have hh : ¬Rough (obstacle H z) F := by
    intro hr
    have hh : Rough (smallPrimes K z) F := fun _ hp => hr _ (small_sub_obstacle hH _ hp)
    exact he (by simp [sift,hr,hh])
  have hr : Rough (smallPrimes K z) F := by
    by_contra hn
    exact he (by simp [sift,hh,hn])
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hT hF,hr⟩,hh⟩,?_⟩
  simpa [sift,hh,hr] using hu _ (hT hF)

lemma FieldStage.restore (t : FieldStage r n) (hH : H ≠ 0) (hd : H.natDegree ≤ n)
    (hu : ∀ F ∈ monics K j, |α F| ≤ 1)
    (hf : ∀ D G : K[X], ∀ l, D ≠ 0 → G ∈ monics K j → D.natDegree+l ≤ n →
      |∑ F ∈ (classSet D G j l).filter (Rough (smallPrimes K (r.zone n))), α F| ≤
        (Fintype.card K:ℝ)^j/r.factor n^100018) :
    Flat r n j (sift (obstacle H (r.zone n)) α) := by
  intro D G l hD hg hl
  refine (sift_compare (filter_subset _ _) hH hu _).trans ?_
  rw [Regime.apLoss,show (r.order n)^2=r.quad n from rfl,r.factor_pow]
  refine le_trans (add_le_add (hf D G l hD hg (hl.trans (Nat.sub_le ..)))
    (t.exception_bound hH hd j)) ?_
  exact scaled_add t.factor_big (by positivity) (by decide)

end
end ShiftFactor

-- Oscillation
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

lemma FieldStage.oscillate (t : FieldStage r n) (hH : H ≠ 0) (hd : H.natDegree ≤ n)
    (hj : n ≤ 100*j) (hu : ∀ F ∈ monics K j, |α F| ≤ 1) (hf : StrongAP r n j α) :
    Flat r n j (sift (obstacle H (r.zone n)) α) := by
  refine t.restore hH hd hu fun D G l hD _ hl => ?_
  have hr : Avoid.Rules H (smallPrimes K (r.zone n)) ∅ :=
    ⟨small_primeSet _ _,empty_subset _,by simp⟩
  refine le_trans ?_ (scaled_drop t.factor_one (by positivity)
    (by decide : (100018:ℕ) ≤ 100020))
  have he : (classSet D G j l).filter
      (fun F => Rough (smallPrimes K (r.zone n)) F ∧ Rough ∅ (0*F-H)) =
      (classSet D G j l).filter (Rough (smallPrimes K (r.zone n))) := by
    refine filter_congr fun _ _ => and_iff_left ?_
    exact fun P hp => (notMem_empty P hp).elim
  have ha := t.test_bound hr hj hu hf hD hl G 0
  rw [he] at ha
  exact ha

lemma FieldStage.row (t : FieldStage r n) (h0 : shape 0 n 0 s h) (hj : n ≤ 100*j)
    (hf : StrongAP r n j (kernel lam s h A)) :
    Flat r n j (sift (obstacle (shift s h) (r.zone n)) (fun F => r.hitSign n lam s h (A*F))) := by
  obtain ⟨hh,hd⟩ := h0.shift_degree
  refine t.restore hh hd (fun _ _ => p.entry_le ..) fun D G l hD _ hl => ?_
  have hp := t.select_hits hh hd hj (fun _ _ => kernel_small ..) hf hD hl G A
  simp only [r.hitProduct,Plan.entry,Plan.hit,mask,Plan.Sparse,few,not_lt]
  rw [sum_filter (s:=(classSet D G j l).filter (Rough (smallPrimes K (r.zone n))))] at hp
  exact hp

end
end ShiftFactor

-- GlobalAP
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def standardT (K : Type) [Fintype K] := (Fintype.card K:ℝ)^(((1:ℝ)/4)/16)

lemma standard_large (K : Type) [Fintype K] [Field K] : 1 < standardT K :=
  Real.one_lt_rpow (by exact_mod_cast Fintype.one_lt_card (α:=K)) (by norm_num)

lemma cheap_AP (K : Type) [Field K] [Fintype K] :
    ∀ᶠ a : ℕ in atTop, ∀ v j : ℕ, 10*v ≤ j → 3*a ≤ 4*j →
      charBudget K a (standardT K) ≤ (Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^v := by
  filter_upwards [pay_budget K (show (0:ℝ)<1/4 by norm_num)] with a h v j hv hj
  rw [le_div_iff₀ (by positivity),mul_comm]
  have h1 : 10*(v:ℝ) ≤ j := by exact_mod_cast hv
  have h2 : 3*(a:ℝ) ≤ 4*j := by exact_mod_cast hj
  simpa only [Nat.cast_zero,zero_add,one_mul,pow_zero,standardT] using
    h v 0 j (Nat.zero_le _) (by push_cast;linarith)

lemma WideStage.globalize (t : WideStage r n) (hj : n ≤ 100*j)
    (hf : ∀ F ∈ monics K j, |α F| ≤ 1)
    (hu : Uniform α j j
      ((Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^(r.limit n+r.order n^3))) :
    StrongAP r n j α := by
  intro D G l hd hg _
  by_cases h : D.natDegree+l ≤ j
  · exact hu _ _ _ hd hg h
  have hc := class_card (l:=l) hd hg
  rw [show j-l-D.natDegree=0 by omega,pow_zero] at hc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun _ hx => hf _ (mem_class.mp hx).1).trans ?_
  rw [sum_const,hc,one_smul,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ r.rq1 (by have := t.room_sum hj;omega)

lemma tight_sign (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ∀ᶠ j : ℕ in atTop, ∀ lam : Bool, Uniform (signs (K:=K) lam) j j (charBudget K j (standardT K)) := by
  filter_upwards [progression K (standard_large K)] with j hn lam D G l hd hg hl
  have hk := hn (normalize D) G l lam (monic_normalize hd) hg
    (by rw [natDegree_normalize];omega)
  rw [class_normalize] at hk
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  refine le_trans (le_of_eq (congrArg Norm.norm (sum_congr rfl ?_))) hk
  intro F hF
  rw [signs_eq lam (mem_monics.mp (mem_class.mp hF).1).1]

omit [Fintype K] in
lemma sign_small (lam : Bool) (F : K[X]) : |signs lam F| ≤ 1 := by
  unfold signs
  split_ifs <;> norm_num

end
end ShiftFactor

-- SupportCost
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

lemma FieldStage.sieve_count (t : FieldStage r n) (ha : n ≤ 100*a) :
    ((hard (smallPrimes K (r.zone n)) a).card:ℝ) ≤
      2*(Fintype.card K:ℝ)^a/((r.zone n:ℝ)+1) := by
  have box : Twin.Tests (0:K[X]) (smallPrimes K (r.zone n)) ∅ a (r.zone n) (r.depth n) :=
    ⟨small_primeSet K _,empty_subset _,by simp,by simp,fun _ hp => (mem_smallPrimes.mp hp).2,
      t.fits ha⟩
  simpa [Twin.spared,Rough,primeMass] using box.saving t.rank

lemma FieldStage.screen_count (t : FieldStage r n) (ha : n ≤ 100*a) (hH : H ≠ 0)
    (hα : Screened r n H α) (hu : ∀ M, |α M| ≤ 1) :
    ∑ M ∈ monics K a, |α M| ≤ 2*(Fintype.card K:ℝ)^a/((r.zone n:ℝ)+1) := by
  refine le_trans ?_ (t.sieve_count ha)
  have he : (∑ M ∈ monics K a, |α M|) =
      ∑ M ∈ hard (smallPrimes K (r.zone n)) a, |α M| := by
    symm
    refine sum_subset (filter_subset _ _) fun M hm hn => ?_
    by_cases hm' : α M = 0
    · exact abs_eq_zero.mpr hm'
    exact (hn (mem_filter.mpr ⟨hm,fun _ hp => hα _ hm' _ (small_sub_obstacle hH _ hp)⟩)).elim
  rw [he]
  simpa using sum_le_sum (s:=hard (smallPrimes K (r.zone n)) a) fun M _ => hu M

end
end ShiftFactor

-- FlatStage
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

structure FlatStage (r : Regime p (Fintype.card K)) (n : ℕ) : Prop extends FieldStage r n where
  filtered : ∀ H : K[X], H ≠ 0 → H.natDegree ≤ n → ∀ j : ℕ, n ≤ 100*j →
    Flat r n j (sift (obstacle H (r.zone n)) (signs false))
  shifted : ∀ (s : K) (h A : K[X]) (j : ℕ), shape 0 n 0 s h →
    A.Monic → A.natDegree+j=n → 3*n ≤ 4*j → ∀ lam : Bool,
    Flat r n j (sift (obstacle (shift s h) (r.zone n)) (fun F => r.hitSign n lam s h (A*F)))

theorem Regime.flat_ready (r : Regime p (Fintype.card K)) :
    ∀ᶠ n : ℕ in atTop, FlatStage r n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((cheap_AP K).and (tight_sign K))
  filter_upwards [r.field_ready, eventually_ge_atTop (100*k),cheap_AP K,
    row_progression (c:=0) K (standard_large K)] with n t hN hn hp
  refine ⟨t,?_,?_⟩
  · intro H hH hd j hj
    have h0 := hk j (by omega)
    refine t.oscillate hH hd hj (fun F _ => sign_small ..) (t.globalize hj
      (fun F _ => sign_small ..) ?_)
    intro D G l hD hg hl
    exact (h0.2 false _ _ _ hD hg hl).trans (h0.1 _ _ (t.room_sum hj) (by omega))
  intro s h A j h0 hm he hj lam
  have hj' : n ≤ 100*j := by omega
  refine t.row h0 hj' (t.globalize hj' (fun F _ => kernel_small ..) ?_)
  intro D G l hD hg hl
  exact (hp _ _ _ _ _ _ _ _ _ h0 hm he hD hg (by omega)).trans (hn _ _ (t.room_sum hj') hj)

lemma FlatStage.ready_left (t : FlatStage r n) (h0 : shape 0 n 0 s h)
    (hj : n ≤ 100*j) :
    Flat r n j (sift (obstacle (shift s h) (r.zone n)) (signs false)) :=
  t.filtered _ h0.shift_degree.1 h0.shift_degree.2 _ hj

end
end ShiftFactor
