import Mathlib

namespace QEbPF

open Ideal

section gen
variable {R : Type*} [CommRing R]

def bits (l : List R) : Set R :=
  List.rec {x | ∃ j : ℕ, j ≤ 1 ∧ (j : R) = x} (fun a _ ih => {x | ∃ y ∈ ih, ∃ z ∈ ih, y + a * z = x}) l

theorem mem_cons {a x : R} {l : List R} :
    x ∈ bits (a :: l) ↔ ∃ y ∈ bits l, ∃ z ∈ bits l, y + a * z = x := Iff.rfl

theorem zero_mem_bits (l : List R) : (0 : R) ∈ bits l := by
  induction l with
  | nil => exact ⟨0, Nat.zero_le _, Nat.cast_zero⟩
  | cons a l ih => exact mem_cons.2 ⟨0, ih, 0, ih, by simp⟩

def digits : ℕ → List R
  | 0 => []
  | k + 1 => ((2 ^ 2 ^ k : ℕ) : R) :: digits k

def pows (α : R) : ℕ → List R
  | 0 => []
  | j + 1 => α ^ 2 ^ j :: pows α j

theorem length_digits (k : ℕ) : (digits k : List R).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [digits, ih]

theorem length_pows (α : R) (j : ℕ) : (pows α j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pows, ih]

theorem natCast_mem_digits (k : ℕ) : ∀ n : ℕ, n < 2 ^ 2 ^ k → (n : R) ∈ bits (digits k : List R) := by
  induction k with
  | zero =>
    intro n hn
    refine ⟨n, ?_, rfl⟩
    simp at hn
    omega
  | succ k ih =>
    intro n hn
    have hM : 0 < 2 ^ 2 ^ k := by positivity
    have h1 : n % 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.mod_lt _ hM
    have h2 : n / 2 ^ 2 ^ k < 2 ^ 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul hM]
      calc n < 2 ^ 2 ^ (k+1) := hn
        _ = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by rw [pow_succ, pow_mul, sq]
    refine mem_cons.2 ⟨_, ih _ h1, _, ih _ h2, ?_⟩
    have := congrArg (fun m : ℕ => (m : R)) (Nat.mod_add_div n (2 ^ 2 ^ k))
    simp only [Nat.cast_add, Nat.cast_mul] at this
    exact this

theorem sum_mem_pows (α : R) (k : ℕ) (base : List R)
    (hbase : ∀ n : ℕ, n < 2 ^ 2 ^ k → (n : R) ∈ bits base) :
    ∀ j : ℕ, ∀ c : ℕ → ℕ, (∀ i, c i < 2 ^ 2 ^ k) →
      (∑ i ∈ Finset.range (2 ^ j), (c i : R) * α ^ i) ∈ bits (pows α j ++ base) := by
  intro j
  induction j with
  | zero => intro c hc; simpa [pows] using hbase (c 0) (hc 0)
  | succ j ih =>
    intro c hc
    show _ ∈ bits (α ^ 2 ^ j :: (pows α j ++ base))
    refine mem_cons.2 ⟨_, ih c hc, _, ih (fun i => c (2 ^ j + i)) (fun i => hc _), ?_⟩
    rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_add]
    ring

theorem exists_preimage {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ (l : List R) (u : S), u ∈ bits (l.map f) → ∃ y ∈ bits l, f y = u := by
  intro l
  induction l with
  | nil =>
    rintro u ⟨j, hj, rfl⟩
    exact ⟨j, ⟨j, hj, rfl⟩, map_natCast f j⟩
  | cons a l ih =>
    intro u hu
    rw [List.map_cons, mem_cons] at hu
    obtain ⟨y', hy', z', hz', rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := ih y' hy'
    obtain ⟨z, hz, rfl⟩ := ih z' hz'
    exact ⟨y + a * z, ⟨y, hy, z, hz, rfl⟩, by simp⟩

theorem map_pows {S : Type*} [CommRing S] (f : R →+* S) (α : R) (j : ℕ) :
    (pows α j).map f = pows (f α) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pows, ih, map_pow]

theorem map_digits {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    (digits k : List R).map f = digits k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [digits, ih, map_ofNat]

def Cov (T : Set R) (I : Ideal R) : Prop := ∀ x, ∃ y ∈ T, x - y ∈ I

theorem Cov.mono {T : Set R} {I J : Ideal R} (h : Cov T I) (hIJ : I ≤ J) : Cov T J :=
  fun x => let ⟨y, hy, hxy⟩ := h x; ⟨y, hy, hIJ hxy⟩

theorem cov_top (l : List R) : Cov (bits l) ⊤ := fun _ => ⟨0, zero_mem_bits l, Submodule.mem_top⟩

theorem cov_double {c : R} {l : List R} (h : Cov (bits l) (span {c})) :
    Cov (bits (c :: l)) (span {c * c}) := by
  intro x
  obtain ⟨y, hy, hxy⟩ := h x
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hxy
  obtain ⟨z, hz, hwz⟩ := h w
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hwz
  refine ⟨y + c * z, ⟨y, hy, z, hz, rfl⟩, Ideal.mem_span_singleton'.2 ⟨v, ?_⟩⟩
  linear_combination c * hv + hw

theorem cov_merge {e : R} {l : List R} {I J : Ideal R} (he1 : e - 1 ∈ I) (he0 : e ∈ J)
    (hI : Cov (bits l) I) (hJ : Cov (bits l) J) : Cov (bits (e :: l)) (I ⊓ J) := by
  intro x
  obtain ⟨y, hy, hxy⟩ := hJ x
  obtain ⟨z, hz, hz'⟩ := hI (x - y)
  refine ⟨y + e * z, ⟨y, hy, z, hz, rfl⟩, Ideal.mem_inf.2 ⟨?_, ?_⟩⟩
  · have e1 : x - (y + e * z) = (x - y - z) - (e - 1) * z := by ring
    rw [e1]
    exact I.sub_mem hz' (I.mul_mem_right z he1)
  · have e1 : x - (y + e * z) = (x - y) - e * z := by ring
    rw [e1]
    exact J.sub_mem hxy (J.mul_mem_right z he0)

theorem cov_pows (r : R) (base : List R) (h : Cov (bits base) (span {r})) :
    ∀ j : ℕ, Cov (bits (pows r j ++ base)) (span {r ^ 2 ^ j}) := by
  intro j
  induction j with
  | zero => simpa [pows] using h
  | succ j ih =>
    have := cov_double ih
    rw [← pow_add, ← two_mul, ← pow_succ'] at this
    exact this

end gen

theorem field_full (F : Type*) [Field F] [Finite F] :
    ∃ α : F, ∀ k : ℕ, Nat.card F ≤ 2 ^ 2 ^ k → ∀ x : F, x ∈ bits (pows α k ++ digits k) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar⟩ := CharP.exists F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
  refine ⟨pb.gen, fun k hk x => ?_⟩
  have hcard : Fintype.card F = p ^ pb.dim := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, pb.finrank]
  have hk' : p ^ pb.dim ≤ 2 ^ 2 ^ k := by
    rw [← hcard, ← Nat.card_eq_fintype_card]; exact hk
  have hdpos : 0 < pb.dim := by
    rw [← pb.finrank]; exact Module.finrank_pos
  have hp2 : 2 ≤ p := hp.two_le
  have hdim : pb.dim ≤ 2 ^ k := by
    have : 2 ^ pb.dim ≤ 2 ^ 2 ^ k :=
      (Nat.pow_le_pow_left hp2 _).trans hk'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hpk : p ≤ 2 ^ 2 ^ k :=
    (Nat.le_self_pow hdpos.ne' p).trans hk'
  have hsmul : ∀ (c : ZMod p) (g : F), c • g = ((c.val : ℕ) : F) * g := by
    intro c g
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [Algebra.smul_def, map_natCast]
  let c : ℕ → ℕ := fun i => if h : i < pb.dim then (pb.basis.repr x ⟨i, h⟩).val else 0
  have hc : ∀ i, c i < 2 ^ 2 ^ k := by
    intro i
    simp only [c]
    split_ifs
    · exact (ZMod.val_lt _).trans_le hpk
    · positivity
  have hx : x = ∑ i ∈ Finset.range (2 ^ k), (c i : F) * pb.gen ^ i := by
    conv_lhs => rw [← pb.basis.sum_repr x]
    rw [pb.coe_basis]
    simp only [hsmul]
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hdim)]
    · rw [← Fin.sum_univ_eq_sum_range (fun i => (c i : F) * pb.gen ^ i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [c, dif_pos i.2]
    · intro i _ hi
      have : ¬ i < pb.dim := fun h => hi (Finset.mem_range.2 h)
      simp only [c, dif_neg this, Nat.cast_zero, zero_mul]
  rw [hx]
  exact sum_mem_pows pb.gen k (digits k) (natCast_mem_digits k) k c hc

theorem nil_bound {A : Type*} [CommRing A] [Finite A] (r : A) (hr : IsNilpotent r) (k : ℕ)
    (hk : Nat.card A ≤ 2 ^ 2 ^ k) : r ^ 2 ^ k = 0 := by
  classical
  let n := Nat.find hr
  have hn : r ^ n = 0 := Nat.find_spec hr
  have hmin : ∀ i < n, r ^ i ≠ 0 := fun i hi => Nat.find_min hr hi
  have notmem : ∀ i < n, r ^ i ∉ Ideal.span {r ^ (i + 1)} := by
    intro i hi hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
    have key : ∀ m : ℕ, r ^ i = c ^ m * r ^ (i + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc r ^ i = c ^ m * r ^ (i + m) := ih
          _ = c ^ m * r ^ m * r ^ i := by ring
          _ = c ^ m * r ^ m * (c * r ^ (i + 1)) := by rw [hc]
          _ = c ^ (m + 1) * r ^ (i + (m + 1)) := by ring
    apply hmin i hi
    rw [key n, pow_add, hn, mul_zero, mul_zero]
  have step : ∀ i < n, 2 * Nat.card (Ideal.span {r ^ (i + 1)}) ≤ Nat.card (Ideal.span {r ^ i}) := by
    intro i hi
    have hsub : Ideal.span {r ^ (i + 1)} ≤ Ideal.span {r ^ i} := by
      rw [Ideal.span_singleton_le_span_singleton, pow_succ]
      exact dvd_mul_right _ _
    have hu : r ^ i ∈ Ideal.span {r ^ i} := Ideal.mem_span_singleton_self _
    let g : (Ideal.span {r ^ (i + 1)}) × Bool → (Ideal.span {r ^ i}) := fun p =>
      if p.2 then ⟨p.1.1 + r ^ i, Ideal.add_mem _ (hsub p.1.2) hu⟩ else ⟨p.1.1, hsub p.1.2⟩
    have hg : Function.Injective g := by
      rintro ⟨y, b⟩ ⟨y', b'⟩ h
      cases b <;> cases b' <;> simp only [g, Subtype.mk.injEq, if_true, if_false,
        Bool.false_eq_true] at h
      · rw [Subtype.ext h]
      · exfalso
        apply notmem i hi
        have : r ^ i = y.1 - y'.1 := by rw [h]; ring
        rw [this]
        exact Ideal.sub_mem _ y.2 y'.2
      · exfalso
        apply notmem i hi
        have : r ^ i = y'.1 - y.1 := by rw [← h]; ring
        rw [this]
        exact Ideal.sub_mem _ y'.2 y.2
      · have : y = y' := Subtype.ext (by simpa using h)
        rw [this]
    have := Nat.card_le_card_of_injective g hg
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    linarith
  have chain : ∀ i ≤ n, 2 ^ i * Nat.card (Ideal.span {r ^ i}) ≤ Nat.card A := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := step i (by omega)
      calc 2 ^ (i + 1) * Nat.card (Ideal.span {r ^ (i + 1)})
          = 2 ^ i * (2 * Nat.card (Ideal.span {r ^ (i + 1)})) := by ring
        _ ≤ 2 ^ i * Nat.card (Ideal.span {r ^ i}) := Nat.mul_le_mul_left _ h2
        _ ≤ Nat.card A := h1
  have h1 := chain n le_rfl
  have hpos : 1 ≤ Nat.card (Ideal.span {r ^ n}) := by
    have : Nonempty (Ideal.span {r ^ n}) := ⟨0⟩
    exact Nat.one_le_iff_ne_zero.2 (Nat.card_pos.ne')
  have h2 : 2 ^ n ≤ 2 ^ 2 ^ k := by nlinarith
  have h3 : n ≤ 2 ^ k := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  have : 2 ^ k = n + (2 ^ k - n) := by omega
  rw [this, pow_add, hn, zero_mul]

end QEbPF

open QEbPF in
theorem Conjectures.Bsd.ClosurePrincipalFullCyclicRing : (
by classical exact ∀ {A : Type*} [CommRing A] [Finite A] [IsPrincipalIdealRing A] (k : ℕ), Nat.card A ≤ 2 ^ (2 ^ k) → let bits1 : List A → Set A := fun l => List.rec {x | ∃ j : ℕ, j ≤ 1 ∧ (j : A) = x} (fun a _ ih => {x | ∃ y ∈ ih, ∃ z ∈ ih, y + a * z = x}) l; let Full : List A → Prop := fun l => ∀ x, x ∈ bits1 l; ∃ l : List A, l.length = 4 * k ∧ Full l
) := by
  intro A _ _ _ k hk bits1 Full
  classical
  have hbits : ∀ l, bits1 l = bits l := fun l => rfl
  let Mx := {m : Ideal A // m.IsMaximal}
  have : Finite (Ideal A) := Finite.of_injective (fun I : Ideal A => (I : Set A)) SetLike.coe_injective
  have : Fintype Mx := Fintype.ofFinite Mx
  have hcop : Pairwise (Function.onFun IsCoprime fun m : Mx => m.1) := by
    intro m m' hne
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    exact m.2.coprime_of_ne m'.2 (fun h => hne (Subtype.ext h))
  -- number of maximal ideals
  have hs : Fintype.card Mx ≤ 2 ^ k := by
    have hsurj : Function.Surjective (fun a : A => fun m : Mx => Ideal.Quotient.mk m.1 a) := by
      intro x
      obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective hcop x
      exact ⟨a, funext fun m => ha m⟩
    have h1 := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_pi] at h1
    have h2 : ∀ m : Mx, 2 ≤ Nat.card (A ⧸ m.1) := by
      intro m
      have hnt : Nontrivial (A ⧸ m.1) := Ideal.Quotient.nontrivial_iff.2 m.2.ne_top
      have : Finite (A ⧸ m.1) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
      exact Finite.one_lt_card_iff_nontrivial.2 hnt
    have h3 : 2 ^ Fintype.card Mx ≤ ∏ m : Mx, Nat.card (A ⧸ m.1) := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun m _ => h2 m)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h3.trans (h1.trans hk))
  let ι : Mx → ℕ := fun m => (Fintype.equivFin Mx m).val
  have hιinj : Function.Injective ι := fun a b h => (Fintype.equivFin Mx).injective (Fin.ext h)
  have hιlt : ∀ m, ι m < 2 ^ k := fun m => lt_of_lt_of_le (Fintype.equivFin Mx m).2 hs
  -- field part
  have hfield : ∀ m : Mx, ∃ α : A ⧸ m.1, ∀ x : A ⧸ m.1, x ∈ bits (pows α k ++ digits k) := by
    intro m
    have : m.1.IsMaximal := m.2
    let _ : Field (A ⧸ m.1) := Ideal.Quotient.field m.1
    have : Finite (A ⧸ m.1) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨α, hα⟩ := field_full (A ⧸ m.1)
    refine ⟨α, fun x => hα k ?_ x⟩
    exact (Nat.card_le_card_of_surjective _ Ideal.Quotient.mk_surjective).trans hk
  choose α hα using hfield
  obtain ⟨β, hβ⟩ := Ideal.pi_quotient_surjective hcop α
  let base : List A := pows β k ++ digits k
  have hbase : ∀ m : Mx, Cov (bits base) m.1 := by
    intro m x
    have hmem := hα m (Ideal.Quotient.mk m.1 x)
    have hl : base.map (Ideal.Quotient.mk m.1) = pows (α m) k ++ digits k := by
      simp only [base, List.map_append, map_pows, map_digits]
      congr 2
      exact hβ m
    rw [← hl] at hmem
    obtain ⟨y, hy, hxy⟩ := exists_preimage _ base _ hmem
    exact ⟨y, hy, Ideal.Quotient.eq.1 hxy.symm⟩
  -- merge elements
  have hE : ∀ j : ℕ, ∃ e : A, ∀ m : Mx,
      Ideal.Quotient.mk m.1 e = if (ι m / 2 ^ j) % 2 = 1 then 1 else 0 := by
    intro j
    obtain ⟨e, he⟩ := Ideal.pi_quotient_surjective hcop
      (fun m : Mx => (if (ι m / 2 ^ j) % 2 = 1 then 1 else 0 : A ⧸ m.1))
    exact ⟨e, fun m => he m⟩
  choose e he using hE
  let ML : ℕ → List A := fun j => (List.range j).reverse.map e ++ base
  have hML : ∀ j, ML (j + 1) = e j :: ML j := by
    intro j
    simp [ML, List.range_succ]
  let Blk : ℕ → ℕ → Ideal A := fun j c => ⨅ (m : Mx) (_ : ι m / 2 ^ j = c), m.1
  have hBlk : ∀ j c x, x ∈ Blk j c ↔ ∀ m : Mx, ι m / 2 ^ j = c → x ∈ m.1 := by
    intro j c x
    simp only [Blk, Ideal.mem_iInf]
  have hcov : ∀ j c, Cov (bits (ML j)) (Blk j c) := by
    intro j
    induction j with
    | zero =>
      intro c x
      by_cases hc : ∃ m : Mx, ι m = c
      · obtain ⟨m, rfl⟩ := hc
        obtain ⟨y, hy, hxy⟩ := hbase m x
        refine ⟨y, by simpa [ML] using hy, (hBlk _ _ _).2 (fun m' hm' => ?_)⟩
        simp only [pow_zero, Nat.div_one] at hm'
        rw [hιinj hm']
        exact hxy
      · refine ⟨0, zero_mem_bits _, (hBlk _ _ _).2 (fun m' hm' => ?_)⟩
        simp only [pow_zero, Nat.div_one] at hm'
        exact absurd ⟨m', hm'⟩ hc
    | succ j ih =>
      intro c
      rw [hML]
      have hm := cov_merge (e := e j) (I := Blk j (2 * c + 1)) (J := Blk j (2 * c))
        ((hBlk _ _ _).2 (fun m hm => by
          rw [← Ideal.Quotient.eq, map_one, he, hm, if_pos (by omega)]))
        ((hBlk _ _ _).2 (fun m hm => by
          rw [← Ideal.Quotient.eq_zero_iff_mem, he, hm, if_neg (by omega)]))
        (ih _) (ih _)
      refine hm.mono (fun x hx => (hBlk _ _ _).2 (fun m hmc => ?_))
      obtain ⟨h1, h2⟩ := Ideal.mem_inf.1 hx
      have hd : ι m / 2 ^ j / 2 = c := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        exact hmc
      rcases Nat.even_or_odd (ι m / 2 ^ j) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact (hBlk _ _ _).1 h2 m (by omega)
      · exact (hBlk _ _ _).1 h1 m (by omega)
  -- nilradical
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal (nilradical A))
  have hNr : nilradical A = Ideal.span {r} := hr
  have hKr : Blk k 0 ≤ Ideal.span {r} := by
    intro x hx
    rw [← hNr, nilradical_eq_sInf]
    refine Submodule.mem_sInf.2 (fun J hJ => ?_)
    have : Ideal.IsPrime J := hJ
    have hJm : Ideal.IsMaximal J := IsArtinianRing.isMaximal_of_isPrime J
    have := (hBlk _ _ _).1 hx ⟨J, hJm⟩ (Nat.div_eq_of_lt (hιlt _))
    exact this
  have hrnil : IsNilpotent r := by
    have : r ∈ nilradical A := by rw [hNr]; exact Ideal.mem_span_singleton_self r
    exact this
  have hfin := cov_pows r (ML k) ((hcov k 0).mono hKr) k
  rw [nil_bound r hrnil k hk, Ideal.span_singleton_eq_bot.2 rfl] at hfin
  refine ⟨pows r k ++ ML k, ?_, ?_⟩
  · simp only [ML, base, List.length_append, length_pows, List.length_map, List.length_reverse,
      List.length_range, length_digits]
    ring
  · intro x
    rw [hbits]
    obtain ⟨y, hy, hxy⟩ := hfin x
    rw [Submodule.mem_bot, sub_eq_zero] at hxy
    rw [hxy]
    exact hy
