import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.Vandermonde
import Conjectures.ArxivProblems.BinaryMatching.Pfaffian
import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open Finset OMA.BGS

namespace Glynn19
noncomputable section

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}


def AdjPairs (b : Fin m × Fin 2 ≃ Fin n) : Prop :=
  ∀ i j, (b (i,j)).val = i.val * 2 + j.val

lemma AdjPairs.lt {b : Fin m × Fin 2 ≃ Fin n} (hb : AdjPairs b) (i : Fin m) :
    b (i,0) < b (i,1) := by
  rw [Fin.lt_def,hb,hb]
  simp

lemma AdjPairs.card {b : Fin m × Fin 2 ≃ Fin n} (_ : AdjPairs b) :
    n = m * 2 := by simpa using (Fintype.card_congr b).symm

def anti (h : n = m * 2) : Fin m × Fin 2 ≃ Fin n :=
  let f (q : Fin m × Fin 2) : Fin n :=
    ⟨if q.2 = 0 then q.1.val else n-1-q.1.val, by split <;> omega⟩
  Equiv.ofBijective f (by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp [h]⟩
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hh := congrArg Fin.val he
    fin_cases u <;> fin_cases v <;> simp [f] at hh ⊢ <;> omega)

lemma antiPair (h : n = m * 2) (x : Fin m × Fin 2) :
    (anti h x).val + (anti h (baseInv m x)).val + 1 = n := by
  obtain ⟨i,t⟩ := x
  fin_cases t <;> simp [anti, baseInv] <;> omega

abbrev Choice (m : ℕ) := Equiv.Perm (Fin m) × (Fin m → Bool)

def encoding (b : Fin m × Fin 2 ≃ Fin n) (h : n = m * 2) (z : Choice m) :
    Equiv.Perm (Fin n) :=
  b.symm.trans ((pairAction z.1 z.2).trans (anti h))

lemma encode0 (b : Fin m × Fin 2 ≃ Fin n) (h : n = m * 2) (z : Choice m)
    (i : Fin m) :
    encoding b h z (b (i,0)) = anti h (z.1 i, if z.2 i then 1 else 0) := by
  simp [encoding, pairAction]

lemma encode1 (b : Fin m × Fin 2 ≃ Fin n) (h : n = m * 2) (z : Choice m)
    (i : Fin m) :
    encoding b h z (b (i,1)) = anti h (z.1 i, if z.2 i then 0 else 1) := by
  simp [encoding, pairAction]

lemma encodeGood (b : Fin m × Fin 2 ≃ Fin n) (h : n = m * 2) (z : Choice m) :
    paired b (encoding b h z) := by
  intro u
  rw [encode0,encode1]
  cases hz : z.2 u <;> simp [anti] <;> omega


lemma encodeInj (b : Fin m × Fin 2 ≃ Fin n) (h : n = m * 2) :
    Function.Injective (encoding b h) := by
  intro z w hzw
  have he (i : Fin m) := congrArg (fun π : Equiv.Perm (Fin n) => π (b (i,0))) hzw
  simp only [encode0, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at he
  apply Prod.ext
  · exact Equiv.ext fun i => (he i).1
  · funext i
    have hi := (he i).2
    cases e : z.2 i <;> cases f : w.2 i <;> simp_all

lemma encodeSurj (b : Fin m × Fin 2 ≃ Fin n) (h : n = m * 2)
    (π : Equiv.Perm (Fin n)) (hp : paired b π) :
    ∃ z, encoding b h z = π := by
  let g := b.trans (π.trans (anti h).symm)
  have hπ (x : Fin m × Fin 2) : anti h (g x) = π (b x) := by simp [g]
  have he (x : Fin m × Fin 2) :
      (π (b x)).val + (π (b (baseInv m x))).val + 1 = n := by
    rcases x with ⟨i,u⟩
    have hi := hp i
    fin_cases u <;> simp [baseInv] <;> omega
  have hc : g * baseInv m = baseInv m * g := by
    ext x : 1
    apply (anti h).injective
    apply Fin.ext
    simp only [Equiv.Perm.mul_apply, hπ]
    have ha := antiPair h (g x)
    rw [hπ] at ha
    have hx := he x
    omega
  obtain ⟨σ,f,hg⟩ := zz0q hc
  refine ⟨(σ,f), Equiv.ext fun i => ?_⟩
  change anti h (pairAction σ f (b.symm i)) = π i
  rw [← hg, hπ, Equiv.apply_symm_apply]


open LecCross in
lemma goodSign (b : Fin m × Fin 2 ≃ Fin n) (hb : AdjPairs b) (π : Equiv.Perm (Fin n))
    (hπ : paired b π) :
    (Equiv.Perm.sign π : ℤ) = ∏ i, iv π (b (i,0)) (b (i,1)) := by
  let g (i j : Fin m) :=
    (iv π (b (i,0)) (b (j,0)) * iv π (b (i,0)) (b (j,1))) *
    (iv π (b (i,1)) (b (j,0)) * iv π (b (i,1)) (b (j,1)))
  have hg (i : Fin m) : (∏ j, g i j) = iv π (b (i,0)) (b (i,1)) := by
    rw [prod_eq_single_of_mem i (mem_univ i)]
    · simp [g,iv,(hb.lt i).not_gt]
    intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · have he (s t : Fin 2) : ¬ b (i,s) < b (j,t) := by rw [Fin.lt_def,hb,hb]; omega
      simp [g,iv,he]
    · have he (s t : Fin 2) : b (i,s) < b (j,t) := by rw [Fin.lt_def,hb,hb]; omega
      have hne (s t : Fin 2) : π (b (i,s)) ≠ π (b (j,t)) :=
        π.injective.ne (he s t).ne
      have hp : (π (b (j,1)) < π (b (i,1))) ↔ ¬ π (b (j,0)) < π (b (i,0)) := by
        have := hπ i
        have := hπ j
        have := hne 0 0
        omega
      have hq : (π (b (j,0)) < π (b (i,1))) ↔ ¬ π (b (j,1)) < π (b (i,0)) := by
        have := hπ i
        have := hπ j
        have := hne 0 1
        omega
      simp only [g,iv,he,true_and,hp,hq]
      split_ifs <;> norm_num
  rw [sgn_prod, ← twinWeight b (fun i => ∏ j, iv π i j)]
  refine prod_congr rfl fun i _ => ?_
  rw [← hg i, ← twinWeight b (fun j => iv π (b (i,0)) j),
    ← twinWeight b (fun j => iv π (b (i,1)) j), ← prod_mul_distrib]

open LecCross in
lemma encodedCell (b : Fin m × Fin 2 ≃ Fin n) (hb : AdjPairs b)
    (h : n = m * 2) (hn : n = p-1)
    (z : Choice m) (i : Fin m) :
    (iv (encoding b h z) (b (i,0)) (b (i,1)) : ZMod p) *
       -invStep p (encoding b h z (b (i,0))).val = -invStep p (z.1 i).val := by
  rw [iv, encode0, encode1]
  have hlo : (z.1 i).val < n-1-(z.1 i).val := by omega
  have hc : (↑(n-1-(z.1 i).val+1) : ZMod p) = -((↑((z.1 i).val+1)) : ZMod p) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, show n-1-(z.1 i).val+1+((z.1 i).val+1) = p by omega]
    exact ZMod.natCast_self p
  cases hf : z.2 i
  · simp [hb.lt i,anti, Fin.lt_def, hlo.not_gt]
  · simp only [↓reduceIte, hb.lt i, true_and, Fin.lt_def]
    simp only [anti, Equiv.ofBijective_apply, one_ne_zero, ↓reduceIte, hlo]
    simp only [invStep, hc, inv_neg, neg_neg, Int.cast_neg, Int.cast_one, neg_one_mul]


lemma encodedSummand (b : Fin m × Fin 2 ≃ Fin n) (hb : AdjPairs b)
    (h : n = m * 2) (hn : n = p-1) (z : Choice m) :
    ((Equiv.Perm.sign (encoding b h z) : ℤ) : ZMod p) *
       (∏ i, -invStep p (encoding b h z (b (i,0))).val) =
      (-1:ZMod p)^m * (m.factorial : ZMod p)⁻¹ := by
  rw [goodSign b hb _ (encodeGood b h z), Int.cast_prod, ← prod_mul_distrib]
  simp_rw [encodedCell b hb h hn z]
  rw [Equiv.prod_comp z.1 (fun i => -invStep p i.val)]
  simp_rw [neg_eq_neg_one_mul (invStep p _), invStep]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, ← Nat.cast_prod, Fin.prod_univ_eq_prod_range
      (fun i => i+1), prod_range_add_one_eq_factorial]

lemma signedVand (b : Fin m × Fin 2 ≃ Fin n) (hb : AdjPairs b)
    (hn : n = p-1) (hp : Odd p) :
    (vand p (Fin n) * vw p b).coeff (allExp (Fin n) n) =
      (legendreSym p (-2) : ZMod p) := by
  classical
  have h := hb.card
  rw [vandSum b hn hp]
  have he :
      (∑ z : Choice m, (-1:ZMod p)^m * (m.factorial : ZMod p)⁻¹) =
      ∑ π ∈ admiss b, ((Equiv.Perm.sign π : ℤ) : ZMod p) *
        ∏ u, -invStep p (π (b (u,0))).val := by
    refine sum_bij (fun z _ => encoding b h z) ?_ ?_ ?_ ?_
    · exact fun z _ => mem_filter.mpr ⟨mem_univ _,encodeGood b h z⟩
    · exact fun _ _ _ _ heq => encodeInj b h heq
    · intro π hπ
      obtain ⟨z,hz⟩ := encodeSurj b h π (mem_filter.mp hπ).2
      exact ⟨z,mem_univ _,hz⟩
    · exact fun z _ => (encodedSummand b hb h hn z).symm
  rw [← he, sum_const, card_univ, nsmul_eq_mul, legendreSym.eq_pow]
  have hc : Fintype.card (Choice m) = m.factorial * 2^m := by
    simp [Choice,Fintype.card_prod,Fintype.card_perm]
  have hm : p/2 = m := by omega
  rw [hc, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat,
    neg_pow (2:ZMod p)]
  have hf := factNZ (p:=p) (n:=m) (by have := (Fact.out : p.Prime).two_le; omega)
  field_simp


open MvPolynomial in
theorem skewAnswer {E : Type} [DecidableEq E]
    (l : Fin n × Fin n → E) (hl : Set.InjOn l (upper (Fin n)))
    (μ : E →₀ ℕ) (hs : μ.support ⊆ (upper (Fin n)).image l)
    (b : Fin m × Fin 2 ≃ Fin n) (hb : AdjPairs b)
    (hn : n = p-1) (hp : Odd p)
    (hk : ∀ q ∈ upper (Fin n), μ (l q) = need p b q) :
    ((skew (fun q => X (l q) : Fin n × Fin n → MvPolynomial E (ZMod p))).det ^ (p-1)).coeff μ =
      (legendreSym p (-2) : ZMod p) := by
  rw [skewCoeff l hl μ hs b hb.lt (by simpa using hn) hk, atOneVand b hb.lt]
  have e : allExp (Fin n) (p-1) = allExp (Fin n) n := by rw [← hn]
  rw [e]
  exact signedVand b hb hn hp

lemma chooseAdj (he : Even n) : ∃ m, ∃ b : Fin m × Fin 2 ≃ Fin n, AdjPairs b := by
  obtain ⟨m,rfl⟩ := he
  rw [← mul_two]
  refine ⟨m,finProdFinEquiv,?_⟩
  intro i j
  simp only [finProdFinEquiv_apply_val]
  omega

end
end Glynn19
