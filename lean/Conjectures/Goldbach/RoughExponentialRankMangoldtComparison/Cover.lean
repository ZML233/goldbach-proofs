import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Tail

noncomputable section
open Finset Filter
open scoped Classical
namespace QRank

def Z (N : ℕ) (η : ℝ) := max (L N ^ 4) ((N:ℝ)^η)
def smallP (N : ℕ) (η : ℝ) := (Icc 2 ⌊Z N η⌋₊).filter Nat.Prime

private theorem unexc (N n : ℕ) (hL : 3 ≤ L N) (h : n ∈ Icc 1 N)
    (he : n ∉ exceptions N) :
    (N:ℝ) ≤ (n:ℝ)*L N^3 ∧
    (∀ p ∈ Ioc (cut N) N, ¬ p^2 ∣ n) ∧
    (∀ p ∈ N.primeFactors, cut N < p → ¬ p ∣ n) := by
  refine ⟨?_,fun p hp hd => he (mem_union_left _
    (mem_union_right _ (mem_filter.mpr ⟨h,p,hp,hd⟩))),
    fun p hp hb hd => he (mem_union_right _
      (mem_filter.mpr ⟨h,p,mem_filter.mpr ⟨hp,hb⟩,hd⟩))⟩
  have hl : 0 < L N := by linarith
  rw [← div_le_iff₀ (by positivity : 0 < L N ^ 3)]
  by_contra! hn
  exact he (mem_union_left _ (mem_union_left _
    (mem_Icc.mpr ⟨(mem_Icc.mp h).1,Nat.le_floor hn.le⟩)))

theorem covered {N n : ℕ} {η : ℝ} (hL : 3 ≤ L N) (hn : n ∈ I N)
    (he : n ∉ exceptions N) (he' : N-n ∉ exceptions N)
    (hs : ∀ p ∈ smallP N η, ¬ p ∣ n * (N-n)) : good N η n := by
  obtain ⟨a,b,c,d⟩ := mem_bounds hn
  obtain ⟨u,v,t⟩ := unexc N n hL (mem_Icc.mpr ⟨by omega,b⟩) he
  obtain ⟨u',v',_⟩ := unexc N (N-n) hL (mem_Icc.mpr ⟨by omega,d⟩) he'
  have large : ∀ p : ℕ, p.Prime → p ∣ n * (N-n) → Z N η < p := by
    intro p hp hd
    by_contra! ho
    exact hs p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_floor ho⟩,hp⟩) hd
  refine ⟨u,u',Nat.squarefree_iff_prime_squarefree.mpr ?_,?_⟩
  · intro p hp hd
    have hm : p ∣ n * (N-n) := dvd_trans (dvd_mul_right p p) hd
    have hb : cut N < p :=
      (Nat.floor_lt (by positivity : 0 ≤ L N^4)).mpr ((le_max_left _ _).trans_lt (large p hp hm))
    have hs2 : p^2 ∣ n * (N-n) := by simpa [sq] using hd
    have hmN : p ≤ N := by
      rcases hp.dvd_mul.mp hm with h | h
      · exact (Nat.le_of_dvd (by omega) h).trans b
      · exact (Nat.le_of_dvd (by omega) h).trans d
    have hi : p ∈ Ioc (cut N) N := mem_Ioc.mpr ⟨hb,hmN⟩
    by_cases hn' : p ∣ n
    · by_cases hk : p ∣ N-n
      · have hN : p ∣ N := by simpa [Nat.add_sub_of_le b] using dvd_add hn' hk
        exact t p (Nat.mem_primeFactors.mpr ⟨hp,hN,by omega⟩) hb hn'
      · exact v p hi (((hp.coprime_iff_not_dvd.mpr hk).pow_left 2).dvd_of_dvd_mul_right hs2)
    · exact v' p hi (((hp.coprime_iff_not_dvd.mpr hn').pow_left 2).dvd_of_dvd_mul_left hs2)
  · intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact (le_max_right _ _).trans (large p hp hd).le

theorem cover_w (N : ℕ) (η : ℝ) (hL : 3 ≤ L N) :
    (∑ n ∈ (I N).filter (fun n => ¬ good N η n), W N n) ≤
      2 * (exceptions N).card +
      ∑ p ∈ smallP N η, ∑ n ∈ (I N).filter (fun n => p ∣ n * (N-n)), W N n := by
  let e (n : ℕ) : ℝ := if n ∈ exceptions N then 1 else 0
  have he (n : ℕ) : 0 ≤ e n := by unfold e; split <;> norm_num
  let s (n p : ℕ) : ℝ := if p ∣ n * (N-n) then W N n else 0
  have hs (n p : ℕ) : 0 ≤ s n p := by unfold s; split; exact (w_range N n).1; exact le_rfl
  have hec (f : ℕ → ℕ) (hf : Set.InjOn f ↑(I N)) :
      (∑ n ∈ I N, e (f n)) ≤ ((exceptions N).card:ℝ) := by
    unfold e
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (card_le_card_of_injOn f (fun _ hn => (mem_filter.mp hn).2)
      (hf.mono (filter_subset _ _)))
  have hi : Set.InjOn (fun n => N-n) ↑(I N) := by
    intro n hn m hm h
    have a := (mem_bounds hn).2.1
    have b := (mem_bounds hm).2.1
    dsimp at h
    omega
  calc
    _ ≤ ∑ n ∈ I N, (e n + e (N-n) + ∑ p ∈ smallP N η, s n p) := by
      rw [sum_filter]
      refine sum_le_sum ?_
      intro n hn
      have h0 := he n
      have h1 := he (N-n)
      have h2 := sum_nonneg (s := smallP N η) (f := s n) (fun p _ => hs n p)
      split
      · rename_i h
        by_cases a : n ∈ exceptions N
        · have ha : e n = 1 := ite_eq_left a
          linarith [(w_range N n).2]
        by_cases b : N-n ∈ exceptions N
        · have hb : e (N-n) = 1 := ite_eq_left b
          linarith [(w_range N n).2]
        have hex : ¬ ∀ p ∈ smallP N η, ¬ p ∣ n * (N-n) := fun t => h (covered hL hn a b t)
        push Not at hex
        obtain ⟨p,hp,hd⟩ := hex
        have hc := single_le_sum (f := s n) (fun i _ => hs n i) hp
        have hh : s n p = W N n := ite_eq_left hd
        linarith
      · linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_comm (s := I N) (t := smallP N η)]
      refine add_le_add ?_ (le_of_eq (sum_congr rfl (fun p _ => ?_)))
      · have h := hec id (fun _ _ _ _ h => h)
        dsimp only [id] at h
        linarith [hec (fun n => N-n) hi]
      · exact (sum_filter _ _).symm

end QRank
