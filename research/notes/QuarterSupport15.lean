import QuarterCharge14
namespace QuarterFifth.Dyadic11
open Finset Mass12
open scoped Classical
noncomputable section

/-- Include primes dividing N as well in this auxiliary support. -/
def small15 (N n : ℕ) := n.primeFactors.filter fun p => p^5 ≤ N
def odd15 (N : ℕ) := canonical12 N (cutoff14 N)

/-- A superset of the possible four-factor parents. -/
def parent15 (N n : ℕ) :=
  (powersetCard 3 ((small15 N n).erase n.minFac)).filter fun Q => prodPair Q ≤ cutoff14 N

theorem noFour15 {N n : ℕ} (hc : (small15 N n).card ≤ 4)
    (ho : odd15 N n ≠ 0) : parent15 N n = ∅ := by
  unfold odd15 canonical12 coeff12 at ho
  obtain ⟨⟨s,v⟩,hm,h⟩ := exists_ne_zero_of_sum_ne_zero ho
  obtain ⟨hz,he⟩ := mem_filter.mp hm
  change s*v = n at he
  have hv : 0 < v := (mem_Icc.mp (mem_product.mp hz).2).1
  have hs : multiplicity12 N (cutoff14 N) (base12 N) s v ≠ 0 := by exact_mod_cast h
  obtain ⟨pr,lo,P,hp,ha⟩ := active12 hs
  have hn : 0 < n := he ▸ Nat.mul_pos pr.pos hv
  have hd : s ∣ n := he ▸ dvd_mul_right s v
  have ne : n ≠ 1 := fun e => pr.ne_one (Nat.eq_one_of_dvd_one (e ▸ hd))
  have eq : n.minFac = s := le_antisymm (Nat.minFac_le_of_dvd pr.two_le hd)
    (least12 hv hs _ (Nat.minFac_prime ne) (he.symm ▸ Nat.minFac_dvd n))
  have hP : P ⊆ (small15 N n).erase s := by
    intro a hA
    have ht := ha.2.2.2.2.1 a hA
    obtain ⟨hsub,hu⟩ := mem_filter.mp hp
    obtain ⟨pa,d,_⟩ := Nat.mem_primeFactors.mp
      (mem_filter.mp ((mem_powersetCard.mp hsub).1 hA)).1
    exact mem_erase.mpr ⟨ht.ne',mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pa,d.trans (he ▸ dvd_mul_left v s),hn.ne'⟩,(hu a hA).1⟩⟩
  have hpc := (parent_dvd hp).1
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < P.card by omega)
  have sm : s ∈ small15 N n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hd,hn.ne'⟩,
    (Nat.pow_le_pow_left (ha.2.2.2.2.1 b hb).le 5).trans ((mem_filter.mp hp).2 b hb).1⟩
  unfold parent15
  rw [eq]
  apply eq_empty_of_forall_notMem
  intro Q hQ
  obtain ⟨hq,hcost⟩ := mem_filter.mp hQ
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hq
  have allQ := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem sm]; omega)
  have pq : P ⊆ Q := allQ.symm ▸ hP
  have hc1 : (Q \ P).card = 1 := by rw [card_sdiff_of_subset pq]; omega
  obtain ⟨a,ea⟩ := card_eq_one.mp hc1
  have hqa : a ∈ Q := (Finset.mem_sdiff.mp (show a ∈ Q \ P by rw [ea]; simp)).1
  have ma := (mem_erase.mp (hsub hqa)).2
  obtain ⟨pra,da,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp ma).1
  have hsa : s ≤ a := eq ▸ Nat.minFac_le_of_dvd pra.two_le da
  have hprod : prodPair Q = a * prodPair P := by
    unfold prodPair
    rw [← prod_sdiff pq,ea,prod_singleton]
  exact (not_le.mpr ha.2.2.1) ((Nat.mul_le_mul_right _ hsa).trans (hprod ▸ hcost))

theorem supportFour15 {N n s a b q r : ℕ}
    (he : n = s*a*b*q*r) (ps : s.Prime) (pa : a.Prime) (pb : b.Prime)
    (pq : q = 1 ∨ q.Prime) (hr : ∀ p : ℕ, p.Prime → p ∣ r → N < p^5) :
    (small15 N n).card ≤ 4 := by
  have sub : small15 N n ⊆ {s,a,b,q} := by
    intro p hp
    obtain ⟨hm,hu⟩ := mem_filter.mp hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hm
    rw [he,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul] at d
    have aux (t : ℕ) (ht : t.Prime) (hd : p ∣ t) :=
      ((Nat.dvd_prime ht).mp hd).resolve_left pr.ne_one
    simp only [mem_insert,mem_singleton]
    rcases d with (((h|h)|h)|h)|h
    · exact Or.inl (aux _ ps h)
    · exact Or.inr (Or.inl (aux _ pa h))
    · exact Or.inr (Or.inr (Or.inl (aux _ pb h)))
    · rcases pq with rfl|hq
      · exact False.elim (pr.ne_one (Nat.eq_one_of_dvd_one h))
      · exact Or.inr (Or.inr (Or.inr (aux _ hq h)))
    · exact False.elim ((not_lt.mpr hu) (hr p pr h))
  refine (card_le_card sub).trans ?_
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two (a := b) (b := q)))))

end
end QuarterFifth.Dyadic11
