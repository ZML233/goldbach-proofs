import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open Finset MvPolynomial LecCross
open scoped Classical

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m k n : ℕ}
variable {E V R : Type} [CommRing R]
variable {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}


def tag (S : Finset E) : E →₀ ℕ := Finsupp.indicator S fun _ _ => 1

@[simp] lemma tagAt (e : E) (S : Finset E) : tag S e = if e ∈ S then 1 else 0 := by
  by_cases he : e ∈ S
  · simp [tag,he]
  · simp [tag,he]

@[simp] lemma tagSupp (S : Finset E) : (tag S).support = S := by
  ext e
  simp

def pf [Fintype E] (R : Type) [CommRing R] (g : E → Sym2 V)
    (S : Finset E) (o : Fin n ↪ V) : MvPolynomial E R :=
  ∑ M ∈ univ.filter (PM g S), monomial (tag M) (MS g o M : R)

variable [Fintype E]

lemma pf_map {T : Type} [CommRing T] (f : R →+* T) :
    MvPolynomial.map f (pf R g S o) = pf T g S o := by simp [pf]

lemma pfPow (k : ℕ) :
    pf R g S o ^ k =
    ∑ A ∈ Fintype.piFinset (fun _ : Fin k => univ.filter (PM g S)),
      monomial (∑ i, tag (A i)) (∏ i, (MS g o (A i) : R)) := by
  rw [← show (∏ _ : Fin k, pf R g S o) = pf R g S o ^ k by simp]
  unfold pf
  rw [Finset.prod_univ_sum]
  refine sum_congr rfl fun A _ => ?_
  generalize (univ : Finset (Fin k)) = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, monomial_mul_monomial]

def pmTables (g : E → Sym2 V) (S : Finset E) (k : ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => univ.filter (PM g S))).filter
    fun A => (∑ i, tag (A i)) = tag S

lemma memTable {A : Fin k → Finset E} :
    A ∈ pmTables g S k ↔ (∀ i, PM g S (A i)) ∧ (∑ i, tag (A i)) = tag S := by
  simp [pmTables,Fintype.mem_piFinset]

lemma clsTable {c : ↥S → Fin k} (hr : Reg g S k) (hc : Good g c) :
    cls c ∈ pmTables g S k := by
  refine memTable.mpr ⟨cls_pm hr hc,?_⟩
  ext e
  by_cases he : e ∈ S
  · have hm (i : Fin k) : e ∈ cls c i ↔ c ⟨e,he⟩ = i := mem_cls ⟨e,he⟩
    simp [he, hm]
  · have hm (i : Fin k) : e ∉ cls c i := fun hh => he ((cls_pm hr hc i).1 hh)
    simp [he, hm]


lemma tableOnto {A : Fin k → Finset E} (ha : A ∈ pmTables g S k) :
    ∃ c ∈ goodSet g S k, cls c = A := by
  obtain ⟨hm,he⟩ := memTable.mp ha
  have h1 (e : ↥S) : (univ.filter (fun i => e.val ∈ A i)).card = 1 := by
    have h := DFunLike.congr_fun he e.val
    simpa [Finset.sum_boole] using h
  choose c hc using fun e => card_eq_one.mp (h1 e)
  have hf (i : Fin k) (e : ↥S) : e.val ∈ A i ↔ c e = i := by
    have hh := Finset.ext_iff.mp (hc e) i
    simpa [eq_comm] using hh
  refine ⟨c,mem_good.mpr ?_,?_⟩
  · intro v x hx y hy hxy
    apply Subtype.ext
    exact pm_one (hm (c y)) ((hf _ x).mpr hxy) ((hf _ y).mpr rfl)
      (mem_fan.mp hx) (mem_fan.mp hy)
  · funext i
    ext e
    by_cases h : e ∈ S
    · exact (mem_cls ⟨e,h⟩).trans (hf i ⟨e,h⟩).symm
    · exact iff_of_false (fun hz => h (cls_sub hz)) (fun hz => h ((hm i).1 hz))

lemma pfCoeff (hr : Reg g S k) (hn : (Act g S).Nonempty) :
    (pf R g S o ^ k).coeff (tag S) = (k.factorial : R) * (PF g o S k : R) := by
  rw [pfPow, coeff_sum]
  simp only [coeff_monomial]
  rw [← sum_filter]
  have he : (∑ A ∈ pmTables g S k, ∏ i, (MS g o (A i) : R)) =
      ∑ c ∈ goodSet g S k, (factorizationSign g o (grouping c) : R) := by
    symm
    refine sum_bij (fun c _ => cls c) ?_ ?_ ?_ ?_
    · exact fun c hc => clsTable hr (mem_good.mp hc)
    · intro c _ d _ h
      funext e
      apply (mem_cls (c:=c) e).mp
      rw [h]
      exact (mem_cls e).mpr rfl
    · intro A ha
      obtain ⟨c,hc,he⟩ := tableOnto ha
      exact ⟨c,hc,he⟩
    · intro c hc
      unfold factorizationSign grouping
      rw [prod_image (cls_inj hr (mem_good.mp hc) hn).injOn, Int.cast_prod]
  change (∑ A ∈ pmTables g S k, ∏ i, (MS g o (A i) : R)) = _
  rw [he, ← Int.cast_sum, grouped_sum hr hn o]
  simp


lemma pfFrob :
    pf (ZMod p) g S o ^ p =
      ∑ M ∈ univ.filter (PM g S), monomial (p • tag M) (MS g o M : ZMod p) := by
  change frobenius _ p (pf (ZMod p) g S o) = _
  rw [pf, map_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [frobenius_def, monomial_pow, ZMod.pow_card]


def target (p : ℕ) (S M : Finset E) := tag S + p • tag M

lemma factLower (p : ℕ) [Fact p.Prime] : ((p-2).factorial : ZMod p) = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have he : (↑(p-1) : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R:=ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    exact ZMod.natCast_self p
  have h := ZMod.wilsons_lemma p
  rw [show p-1 = p-2+1 by omega, Nat.factorial_succ, Nat.cast_mul,
    show p-2+1=p-1 by omega, he] at h
  simpa using h

lemma pfSelect (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (p-2)) (hn : (Act g S).Nonempty) (hi : PM g S M)
    (hs : MS g o M = 1) :
    (pf (ZMod p) g S o ^ (2 * (p-1))).coeff (target p S M) =
      (PF g o S (p-2) : ZMod p) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [show 2*(p-1) = p-2+p by omega, pow_add, pfFrob, Finset.mul_sum, coeff_sum]
  rw [sum_eq_single_of_mem M (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  · rw [target, coeff_mul_monomial, hs, Int.cast_one, mul_one, pfCoeff hr hn,
      factLower, one_mul]
  intro N hN hne
  have hpm := (mem_filter.mp hN).2
  have hnot : ¬ N ⊆ M := by
    intro hsub
    have he := pm_card hg ho hpm
    have he' := pm_card hg ho hi
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨e,hen,hem⟩ := Finset.not_subset.mp hnot
  have hn' : ¬ p • tag N ≤ target p S M := by
    intro h
    have he := h e
    simp [target,Finsupp.smul_apply,hen,hem,hpm.1 hen] at he
    omega
  rw [coeff_mul_monomial', ite_eq_right hn']

end
end Glynn19
