import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Rectangles
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.TotientDensity

/- The divisor-sum and odd-totient identities hold simultaneously.
   The reciprocal totient masses on the individual labels are exact. -/
noncomputable section
namespace L2c07.Ordered
open Finset Dyadic2k.RI
open scoped Classical

abbrev Ar := ArithmeticFunction ℝ
def Cut (A : ℕ) (f : Ar) : Prop := ∀ n, ¬ (Odd n ∧ n ≤ A) → f n = 0
def limit (N : ℕ) (l : Box) : ℕ := ⌊(N:ℝ)^(l.map Prod.snd).sum⌋₊
def WindowFit (N : ℕ) (U : Rect) (l : Box) : Prop :=
  List.Forall₂ (fun s w => s ⊆ window N w) U l

variable {N m : ℕ} {l : Box} {U : Rect} {w : Window} {s : Finset ℕ}
  {tag : Finset ℕ → Ar}

theorem fit_of_subset (h : List.Forall₂ (· ⊆ ·) U (windows N l)) : WindowFit N U l := by
  induction l generalizing U with
  | nil => cases h; exact .nil
  | cons w l ih =>
    cases h with
    | cons h ht => exact .cons h (ih ht)

def IsTag (tag : Finset ℕ → Ar) : Prop :=
  ∀ s : Finset ℕ, ∀ {p : ℕ}, p ≠ 0 → tag s p = if p ∈ s then 1 else 0

private theorem mem_of_tag (ht : IsTag tag) {q : ℕ} (h : tag s q ≠ 0) : q ∈ s := by
  have hn : q ≠ 0 := fun h' => h (by simp [h'])
  by_contra he
  exact h ((ht s hn).trans (ite_eq_right he))

private theorem tag_cut (ht : IsTag tag) (hs : s ⊆ window N w) :
    Cut ⌊(N:ℝ)^w.2⌋₊ (tag s) := by
  intro q hq
  by_contra h
  obtain ⟨_,_,ho,_,_,hu⟩ := mem_filter.mp (hs (mem_of_tag ht h))
  exact hq ⟨ho,Nat.le_floor hu.le⟩

private theorem tag_divisors (ht : IsTag tag) (_hs : s ⊆ window N w) (hm : m ≠ 0) :
    divisorSum (tag s) m = ∑ q ∈ s, factor m q := by
  unfold divisorSum
  trans ∑ q ∈ m.divisors, if q ∈ s then (1:ℝ) else 0
  · exact sum_congr rfl fun q hq => ht _ (Nat.pos_of_mem_divisors hq).ne'
  simp only [factor, ← sum_filter]
  congr 1
  ext q
  simp [Nat.mem_divisors,hm,and_comm]

private theorem tag_price (ht : IsTag tag) (hs : s ⊆ window N w) :
    oddTotientMass ⌊(N:ℝ)^w.2⌋₊ (tag s) = ∑ q ∈ s, phiW q := by
  unfold oddTotientMass
  trans ∑ q ∈ s, tag s q / (q.totient : ℝ)
  · symm
    apply sum_subset
    · intro p hp
      obtain ⟨_,hpr,ho,_,_,hu⟩ := mem_filter.mp (hs hp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor hu.le⟩,ho⟩
    intro p hp hp'
    have hpos := (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [ht s (by omega : p ≠ 0),ite_eq_right hp',zero_div]
  refine sum_congr rfl fun p hp => ?_
  have hpr := (mem_filter.mp (hs hp)).2.1
  rw [ht s hpr.ne_zero,ite_eq_left hp,Nat.totient_prime hpr,
    Nat.cast_sub hpr.pos,Nat.cast_one,phiW]

private theorem outside (ht : IsTag tag) (hf : WindowFit N U l)
    {q : ℕ} (hq : q.Prime) (hne : ∀ s ∈ U, q ∉ s) (n : ℕ)
    (hn : (U.map tag).prod n ≠ 0) : q.Coprime n := by
  induction hf generalizing n with
  | nil =>
    have hs : n = 1 := by
      by_contra hs
      exact hn (ArithmeticFunction.one_apply_ne hs)
    simp [hs]
  | @cons s w U l hs _ ih =>
    rw [List.map_cons,List.prod_cons,convolution_apply] at hn
    obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hs' := mem_of_tag ht (left_ne_zero_of_mul h)
    have hpr := (mem_filter.mp (hs hs')).2.1
    have hcp : q.Coprime p := hq.coprime_iff_not_dvd.mpr fun hd =>
      hne s List.mem_cons_self (((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd).symm ▸ hs')
    have hu := ih (fun a ha => hne a (List.mem_cons_of_mem _ ha)) (n/p) (right_ne_zero_of_mul h)
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp)) ▸ hcp.mul_right hu

private theorem limit_cons (hN : 1 < N) (w : Window) (l : Box) :
    ⌊(N:ℝ)^w.2⌋₊ * limit N l ≤ limit N (w::l) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold limit
  rw [List.map_cons,List.sum_cons,Real.rpow_add h]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)

theorem product_laws (hN : 1 < N) (ht : IsTag tag) (hf : WindowFit N U l)
    (hd : U.Pairwise Disjoint) :
    Cut (limit N l) (U.map tag).prod ∧
    oddTotientMass (limit N l) (U.map tag).prod = rectangular U phiW ∧
    ∀ m : ℕ, m ≠ 0 → divisorSum (U.map tag).prod m = rectangular U (factor m) := by
  induction hf with
  | nil =>
    have hl : limit N [] = 1 := by simp [limit]
    rw [hl,List.map_nil,List.prod_nil]
    refine ⟨?_,?_,?_⟩
    · exact fun n hn => ArithmeticFunction.one_apply_ne (fun h => hn (by simp [h]))
    · have h1 : oddModuli 1 = {1} := by
        ext q
        simp only [oddModuli,mem_filter,mem_Icc,mem_singleton]
        constructor
        · rintro ⟨⟨h,h'⟩,_⟩
          exact h'.antisymm h
        · rintro rfl
          simp
      simp [oddTotientMass,h1,rectangular]
    · intro m hm
      simpa only [divisorSum,rectangular,List.map_nil,List.prod_nil] using
        (sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hm)
          (f:=fun a => (1:Ar) a) (fun n _ hn => ArithmeticFunction.one_apply_ne hn)).trans
          (by simp)
  | @cons s w U l hs hf ih =>
    obtain ⟨hds,hd⟩ := List.pairwise_cons.mp hd
    obtain ⟨hcut,hprice,hval⟩ := ih hd
    have hcop (p n : ℕ) (hp : tag s p ≠ 0) (hn : (U.map tag).prod n ≠ 0) : p.Coprime n :=
      outside ht hf (mem_filter.mp (hs (mem_of_tag ht hp))).2.1
        (fun a ha => disjoint_left.mp (hds a ha) (mem_of_tag ht hp)) n hn
    rw [List.map_cons,List.prod_cons]
    have hle := limit_cons hN w l
    refine ⟨oddSupport_convolution hle (tag_cut ht hs) hcut,?_,?_⟩
    · rw [oddTotientMass_convolution hle (tag_cut ht hs) hcut hcop,tag_price ht hs,hprice]
      rfl
    · intro m hm
      rw [divisorSum_convolution_of_coprime hcop hm,tag_divisors ht hs hm,hval m hm]
      rfl

theorem factor_laws {A B D : ℕ} {a b : Ar} (hN : 1 < N)
    (ht : IsTag tag) (hf : WindowFit N U l) (hd : U.Pairwise Disjoint)
    (hD : limit N l * (A*B) ≤ D) (ha : Cut A a) (hb : Cut B b)
    (hc : ∀ i j : ℕ, a i ≠ 0 → b j ≠ 0 → i.Coprime j)
    (htc : ∀ i j : ℕ, (U.map tag).prod i ≠ 0 → (a*b) j ≠ 0 → i.Coprime j) :
    let c := a * ((U.map tag).prod * b)
    oddTotientMass D c = rectangular U phiW * (oddTotientMass A a * oddTotientMass B b) ∧
      ∀ m : ℕ, m ≠ 0 → divisorSum c m =
        rectangular U (factor m) * (divisorSum a m * divisorSum b m) := by
  obtain ⟨hts,htp,htv⟩ := product_laws hN ht hf hd
  dsimp only
  rw [mul_left_comm]
  constructor
  · rw [oddTotientMass_convolution hD hts (oddSupport_convolution le_rfl ha hb) htc,htp,
      oddTotientMass_convolution le_rfl ha hb hc]
  · intro m hm
    rw [divisorSum_convolution_of_coprime htc hm,htv m hm,divisorSum_convolution_of_coprime hc hm]

theorem uniform_convolution {A B D : ℕ} {a b : Ar} {X : Finset ℕ}
    (hN : 1 < N) (he : Even N) (hX : X ⊆ primeInputs N) (hl : l.length ≤ 3)
    (ht : IsTag tag) (hD : limit N l * (A*B) ≤ D) (ha : Cut A a) (hb : Cut B b)
    (hc : ∀ i j : ℕ, a i ≠ 0 → b j ≠ 0 → i.Coprime j)
    (htc : ∀ U, WindowFit N U l → ∀ i j : ℕ, (U.map tag).prod i ≠ 0 →
      (a*b) j ≠ 0 → i.Coprime j)
    {v e : ℝ} (he' : 0 ≤ e)
    (h : ∀ U, WindowFit N U l → U.Pairwise Disjoint →
      let c := a * ((U.map tag).prod * b)
      |(∑ p ∈ X, Real.log p * divisorSum c (N-p)) - v * oddTotientMass D c| ≤ e/27) :
    |(∑ p ∈ X, Real.log p * T l N (N-p) * (divisorSum a (N-p) * divisorSum b (N-p))) -
      v * P l N * oddTotientMass A a * oddTotientMass B b| ≤ e := by
  have hr : v * P l N * oddTotientMass A a * oddTotientMass B b =
      v * (oddTotientMass A a * oddTotientMass B b) * P l N := by ring
  rw [hr]
  refine uniform hN he hX hl (fun m => divisorSum a m * divisorSum b m) _ _ he' ?_
  intro U hU hd
  have hf := fit_of_subset hU
  obtain ⟨hp,hm⟩ := factor_laws hN ht hf hd hD ha hb hc (htc U hf)
  have hw := h U hf hd
  dsimp only at hw
  rw [hp] at hw
  have hr' : measured N X (fun m => divisorSum a m * divisorSum b m) U =
      ∑ p ∈ X, Real.log p * divisorSum (a * ((U.map tag).prod * b) : Ar) (N-p) := by
    refine sum_congr rfl fun p hpn => ?_
    have hlt : p < N := mem_range.mp (mem_filter.mp (hX hpn)).1
    rw [hm (N-p) (by omega),mul_assoc]
  rw [hr',mul_assoc v, mul_comm (oddTotientMass A a * oddTotientMass B b)]
  exact hw

end L2c07.Ordered
end
