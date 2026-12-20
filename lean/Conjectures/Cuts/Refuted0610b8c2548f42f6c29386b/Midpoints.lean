import Mathlib

namespace PrimePair
open Finset

noncomputable def nthP (i : ℕ) := Nat.nth Nat.Prime (i - 1)
noncomputable def sumP (i : ℕ) := nthP i + nthP (i+1)
def midpoint (b : ℕ) := ∃ i : ℕ, 0 < i ∧ sumP i = 2*b
def good (C b : ℕ) := 2 < b ∧ Odd b ∧ midpoint b ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ C → ¬ midpoint (j*b)
def admiss (H : Finset ℕ) :=
    ∀ p : ℕ, p.Prime → (H.image (fun h => h % p)).card < p
def AP : Prop := ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m+1 ≤ k ∧
  ∀ (H : Finset ℕ), k ≤ H.card → admiss H →
  ∀ Q v : ℕ, 0 < Q → (∀ h ∈ H, Nat.Coprime (v+h) Q) →
  ∀ X : ℕ, ∃ n : ℕ, X ≤ n ∧ n ≡ v [MOD Q] ∧
    m+1 ≤ (H.filter (fun h => Nat.Prime (n+h))).card
def Isolated : Prop := ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m+1 ≤ k ∧
  ∀ (H : Finset ℕ), k ≤ H.card → admiss H →
  ∀ Q v : ℕ, 0 < Q → (∀ h ∈ H, Nat.Coprime (v+h) Q) →
  ∀ X C L : ℕ, ∃ n : ℕ, X ≤ n ∧ n ≡ v [MOD Q] ∧
    m+1 ≤ (H.filter (fun h => Nat.Prime (n+h))).card ∧
    (∀ u : ℕ, u ≤ L → Nat.Prime (n+u) → u ∈ H) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ C → ∀ u : ℕ, u ≤ j*L → ¬Nat.Prime (j*n+u))
def Supply : Prop := ∀ C M : ℕ, 2 ≤ C → 0 < M → ∃ b, good C b ∧ Nat.Coprime b M
def PairExists : Prop := ∀ C : ℕ, 2 ≤ C → ∃ b a : ℕ, good C b ∧ midpoint a ∧ b < a ∧ b ∣ a
def Consecutive : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → ∃ i : ℕ, 0 < i ∧ sumP i = p+q
end PrimePair



namespace PrimePair
open Finset

theorem isolate : AP → Isolated := by
  intro ap m hm
  obtain ⟨k, hk, hap⟩ := ap m hm
  refine ⟨k, hk, ?_⟩
  intro H hcard hadm Q v hQ hv X C L
  have avoid : ∀ S : Finset (ℕ × ℕ),
      (∀ a ∈ S, 0 < a.1 ∧ ∀ h ∈ H, a.2 ≠ a.1 * h) →
      ∀ q w : ℕ, 0 < q → (∀ h ∈ H, Nat.Coprime (w+h) q) →
      ∀ Y : ℕ, ∃ n : ℕ, Y ≤ n ∧ n ≡ w [MOD q] ∧
        m+1 ≤ (H.filter (fun h => Nat.Prime (n+h))).card ∧
        ∀ a ∈ S, ¬Nat.Prime (a.1*n+a.2) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ q w hq hw Y
      obtain ⟨n, hn, hmod, hc⟩ := hap H hcard hadm q w hq hw Y
      exact ⟨n, hn, hmod, hc, by simp⟩
    | @insert a S _ ih =>
      obtain ⟨j, u⟩ := a
      intro hS q w hq hw Y
      obtain ⟨hj, hne⟩ := hS (j, u) (mem_insert_self _ _)
      change 0 < j at hj
      change ∀ h ∈ H, u ≠ j*h at hne
      obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes
        (q + L*C + L + C + j + u + H.sup (fun h => j*h) + 1)
      have hu : u < p := by omega
      have hjp : j.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj (by omega))).symm
      have hqp : q.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (by omega))).symm
      obtain ⟨t, htj, htp⟩ := Nat.chineseRemainder hjp 0 (p-u)
      obtain ⟨r, rfl⟩ := Nat.modEq_zero_iff_dvd.mp htj
      obtain ⟨z, hzq, hzp⟩ := Nat.chineseRemainder hqp w r
      have hz : j*z+u ≡ 0 [MOD p] := by
        refine (((hzp.mul_left j).trans htp).add_right u).trans ?_
        rw [Nat.sub_add_cancel hu.le, Nat.modEq_zero_iff_dvd]
      have hcop : ∀ h ∈ H, Nat.Coprime (z+h) (q*p) := by
        intro h hh
        have hq' : Nat.Coprime (z+h) q := by
          rw [Nat.coprime_iff_gcd_eq_one, (hzq.add_right h).gcd_eq]
          exact hw h hh
        refine hq'.mul_right (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_))
        intro hd
        have hzero := (Nat.modEq_zero_iff_dvd.mpr hd).mul_left j
        rw [Nat.mul_add, Nat.mul_zero] at hzero
        have heq : u ≡ j*h [MOD p] :=
          Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (hz.trans hzero.symm)
        have hle := Finset.le_sup (f := fun b => j*b) hh
        exact hne h hh (heq.eq_of_lt_of_lt hu (by omega))
      obtain ⟨n, hn, hmod, hc, hnS⟩ :=
        ih (fun b hb => hS b (mem_insert_of_mem hb)) (q*p) z
          (Nat.mul_pos hq hp.pos) hcop (Y+p+1)
      refine ⟨n, by omega, (hmod.of_dvd (Nat.dvd_mul_right q p)).trans hzq, hc, ?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · have hnp := hmod.of_dvd (Nat.dvd_mul_left p q)
        have hd := Nat.modEq_zero_iff_dvd.mp (((hnp.mul_left j).add_right u).trans hz)
        change ¬Nat.Prime (j*n+u)
        intro hprime
        have hle := Nat.le_mul_of_pos_left n hj
        rcases hprime.eq_one_or_self_of_dvd p hd with he | he
        · exact hp.ne_one he
        · omega
      · exact hnS b hb
  let S := (Icc 1 (C+1) ×ˢ Iic ((C+1)*L)).filter
    (fun a : ℕ × ℕ => ∀ h ∈ H, a.2 ≠ a.1*h)
  have hS : ∀ a ∈ S, 0 < a.1 ∧ ∀ h ∈ H, a.2 ≠ a.1*h := by
    intro a ha
    obtain ⟨hab, hne⟩ := mem_filter.mp ha
    exact ⟨(mem_Icc.mp (mem_product.mp hab).1).1, hne⟩
  obtain ⟨n, hn, hmod, hc, hnS⟩ := avoid S hS Q v hQ hv (X+2)
  refine ⟨n, by omega, hmod, hc, ?_, ?_⟩
  · intro u hu hprime
    by_contra hmiss
    apply hnS (1, u) ?_ (by simpa using hprime)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, by simp⟩,
      mem_Iic.mpr (hu.trans (Nat.le_mul_of_pos_left L (by omega)))⟩, ?_⟩
    intro h hh
    simpa using (show u ≠ h from fun he => hmiss (he.symm ▸ hh))
  · intro j hj hjC u hu
    by_cases h : ∃ b ∈ H, u = j*b
    · obtain ⟨b, _, rfl⟩ := h
      rw [← Nat.mul_add]
      exact Nat.not_prime_mul (by omega) (by omega)
    · apply hnS (j, u)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Iic.mpr ?_⟩, ?_⟩
      · change 1 ≤ j
        omega
      · change j ≤ C+1
        omega
      · exact hu.trans (Nat.mul_le_mul_right L (by omega))
      · exact fun b hb he => h ⟨b, hb, he⟩

end PrimePair



namespace PrimePair
open Finset

private theorem gap_midpoint_unique {a d x y : ℕ}
    (gap : ∀ u : ℕ, u ≤ d → ¬ Nat.Prime (a + u))
    (hx : a ≤ x ∧ x ≤ a + d) (hy : a ≤ y ∧ y ≤ a + d)
    (mx : midpoint x) (my : midpoint y) : x = y := by
  have mono : Monotone nthP := by
    intro i j hij
    exact (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).monotone
      (Nat.sub_le_sub_right hij 1)
  have bound : ∀ i j : ℕ, 2 * a ≤ sumP i → sumP j ≤ 2 * (a + d) → j ≤ i := by
    intro i j hi hj
    by_contra! hij
    unfold sumP at hi hj
    have h₁ : nthP i ≤ nthP (i + 1) := mono (Nat.le_succ i)
    have h₂ : nthP (i + 1) ≤ nthP j := mono hij
    have h₃ : nthP j ≤ nthP (j + 1) := mono (Nat.le_succ j)
    have hlo : a ≤ nthP (i + 1) := by omega
    apply gap (nthP (i + 1) - a) (by omega)
    rw [Nat.add_sub_of_le hlo]
    exact Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime _
  obtain ⟨i, _, hi⟩ := mx
  obtain ⟨j, _, hj⟩ := my
  have heq := le_antisymm (bound i j (by omega) (by omega))
    (bound j i (by omega) (by omega))
  subst j
  omega

private theorem offsets_admissible {k Q : ℕ} (hQ : 0 < Q) :
    let H := (range k).image (fun t => Q * k.factorial * t)
    k ≤ H.card ∧ admiss H := by
  intro H
  have hcard : H.card = k := by
    have hpos : 0 < Q * k.factorial := Nat.mul_pos hQ (Nat.factorial_pos k)
    exact (card_image_of_injective (range k)
      (fun _ _ he => Nat.mul_left_cancel hpos he)).trans (card_range k)
  refine ⟨hcard.ge, ?_⟩
  intro p hp
  by_cases hpk : p ≤ k
  · have hdiv : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
    have hz : (H.image (fun h => h % p)).card ≤ 1 := by
      apply card_le_one_iff_subset_singleton.mpr
      refine ⟨0, ?_⟩
      intro r hr
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hr
      obtain ⟨t, _, rfl⟩ := mem_image.mp hh
      exact mem_singleton.mpr (Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv Q) t))
    exact hz.trans_lt hp.one_lt
  · exact card_image_le.trans_lt (by omega)

private theorem middle_of_pair {M p q : ℕ} (hp : 3 ≤ p)
    (hpmod : p ≡ 1 [MOD 4 * M]) (hqmod : q ≡ 1 [MOD 4 * M]) :
    ∃ b : ℕ, p + q = 2 * b ∧ Odd b ∧ Nat.Coprime b M := by
  have hsum : 2 ≡ p + q [MOD 4 * M] := (hpmod.add hqmod).symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega : 2 ≤ p + q)).mp hsum
  refine ⟨1 + M * (2 * t), ?_, ?_, ?_⟩
  · calc
      p + q = 2 + 4 * M * t := by omega
      _ = 2 * (1 + M * (2 * t)) := by ring
  · exact ⟨M * t, by ring⟩
  · exact (Nat.coprime_add_mul_left_left 1 M (2 * t)).mpr (Nat.coprime_one_left M)

private theorem select_middle {C n L M : ℕ} (hn : 3 ≤ n)
    (gap : ∀ j : ℕ, 2 ≤ j → j ≤ C → ∀ u : ℕ, u ≤ j * L → ¬ Nat.Prime (j * n + u))
    (hC : 2 ≤ C) (p : Fin (C + 1) → ℕ) (hmono : StrictMono p)
    (hbounds : ∀ i, n ≤ p i ∧ p i ≤ n + L)
    (hmod : ∀ i, p i ≡ 1 [MOD 4 * M])
    (hpairs : ∀ i : Fin C, ∃ t : ℕ, 0 < t ∧ sumP t = p i.castSucc + p i.succ) :
    ∃ b, good C b ∧ Nat.Coprime b M := by
  have pairs (i : Fin C) := middle_of_pair (hn.trans (hbounds i.castSucc).1)
    (hmod i.castSucc) (hmod i.succ)
  choose b hsum hodd hcop using pairs
  have increasing : StrictMono b := by
    intro i k hik
    have hl := hmono (show i.castSucc < k.castSucc from hik)
    have hr := hmono (show i.succ < k.succ from Nat.succ_lt_succ hik)
    have hs := Nat.add_lt_add hl hr
    rw [hsum i, hsum k] at hs
    omega
  have bounds (i : Fin C) : n ≤ b i ∧ b i ≤ n + L := by
    have hl := hbounds i.castSucc
    have hr := hbounds i.succ
    have hs := hsum i
    omega
  have scaled (i : Fin C) (j : ℕ) :
      j * n ≤ j * b i ∧ j * b i ≤ j * n + j * L := by
    rw [← Nat.mul_add]
    exact ⟨Nat.mul_le_mul_left j (bounds i).1, Nat.mul_le_mul_left j (bounds i).2⟩
  suffices ∃ i : Fin C, ∀ j : ℕ, 2 ≤ j → j ≤ C → ¬ midpoint (j * b i) by
    obtain ⟨i, hi⟩ := this
    obtain ⟨t, ht, he⟩ := hpairs i
    exact ⟨b i, ⟨hn.trans (bounds i).1, hodd i, ⟨t, ht, he.trans (hsum i)⟩, hi⟩, hcop i⟩
  by_contra! h
  choose j hjlo hjhi hjmid using h
  have hc : (Icc 2 C).card < (univ : Finset (Fin C)).card := by
    rw [Nat.card_Icc, card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, k, _, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := j) (fun i _ => mem_Icc.mpr ⟨hjlo i, hjhi i⟩)
  have hk := hjmid k
  rw [← he] at hk
  have eq := gap_midpoint_unique (gap (j i) (hjlo i) (hjhi i))
    (scaled i (j i)) (scaled k (j i)) (hjmid i) hk
  exact hne (increasing.injective (Nat.mul_left_cancel (by have := hjlo i; omega) eq))

theorem supply : Isolated → Consecutive → Supply := by
  intro isolated consecutive C M hC hM
  obtain ⟨k, _, hk⟩ := isolated C (by omega)
  let Q := 4 * M
  let D := Q * k.factorial
  let H := (range k).image (fun t => D * t)
  let L := D * k
  have hQ : 0 < Q := Nat.mul_pos (by decide) hM
  obtain ⟨hcard, hadm⟩ := offsets_admissible (k := k) hQ
  have offset (h : ℕ) (hh : h ∈ H) : h ≤ L ∧ Q ∣ h := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
    exact ⟨Nat.mul_le_mul_left D (mem_range.mp ht).le,
      dvd_mul_of_dvd_left (dvd_mul_right Q k.factorial) t⟩
  have cop (h : ℕ) (hh : h ∈ H) : Nat.Coprime (1 + h) Q := by
    obtain ⟨t, rfl⟩ := (offset h hh).2
    exact (Nat.coprime_add_mul_left_left 1 Q t).mpr (Nat.coprime_one_left Q)
  obtain ⟨n, hn, hmod, hcount, hall, hgap⟩ :=
    hk H hcard hadm Q 1 hQ cop 3 C L
  let S := H.filter (fun h => Nat.Prime (n + h))
  have hsize : C + 1 ≤ S.card := hcount
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let u (i : Fin (C + 1)) := e (i.castLE hsize)
  let p (i : Fin (C + 1)) := n + u i
  have hmem (i : Fin (C + 1)) : u i ∈ H ∧ Nat.Prime (p i) :=
    mem_filter.mp (S.orderEmbOfFin_mem rfl (i.castLE hsize))
  have hbound (i : Fin (C + 1)) : n ≤ p i ∧ p i ≤ n + L :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (offset (u i) (hmem i).1).1 n⟩
  have hmono : StrictMono p := by
    intro i j hij
    exact Nat.add_lt_add_left (e.strictMono (show i.castLE hsize < j.castLE hsize from hij)) n
  have hresidue (i : Fin (C + 1)) : p i ≡ 1 [MOD 4 * M] :=
    hmod.add (Nat.modEq_zero_iff_dvd.mpr (offset (u i) (hmem i).1).2)
  apply select_middle hn hgap hC p hmono hbound hresidue
  intro i
  apply consecutive _ _ (hmem i.castSucc).2 (hmem i.succ).2
    (hmono (show i.castSucc < i.succ from Nat.lt_succ_self i.val))
  intro r hlo hhi hr
  have hnr : n ≤ r := (hbound i.castSucc).1.trans hlo.le
  have hrL : r ≤ n + L := hhi.le.trans (hbound i.succ).2
  have hprime : Nat.Prime (n + (r - n)) := by
    rwa [Nat.add_sub_of_le hnr]
  have hrS : r - n ∈ S := mem_filter.mpr ⟨hall _ (by omega) hprime, hprime⟩
  have hrange : Set.range e = ↑S := S.range_orderEmbOfFin rfl
  have hrmem : r - n ∈ Set.range e := by rwa [hrange]
  obtain ⟨t, ht⟩ := hrmem
  have hlt : i.castSucc.castLE hsize < t := by
    apply e.lt_iff_lt.mp
    change u i.castSucc < e t
    change n + u i.castSucc < r at hlo
    omega
  have hgt : t < i.succ.castLE hsize := by
    apply e.lt_iff_lt.mp
    change e t < u i.succ
    change r < n + u i.succ at hhi
    omega
  change i.val < t.val at hlt
  change t.val < i.val + 1 at hgt
  omega

end PrimePair



namespace PrimePair
open Finset

theorem paircrt (s : Supply) : ∀ C k : ℕ, 2 ≤ C → 2 ≤ k →
    ∃ (H : Finset ℕ) (Q v : ℕ), k ≤ H.card ∧ admiss H ∧ 0 < Q ∧
      (∀ h ∈ H, Nat.Coprime (v+h) Q) ∧
      (∀ n : ℕ, n ≡ v [MOD Q] → ∀ x ∈ H, ∀ y ∈ H, x < y →
        ∃ b : ℕ, good C b ∧ b ≤ Q ∧ 2*b ∣ (n+x)+(n+y)) := by
  intro C k hC hk
  let D := 2 * k.factorial
  have hD : 0 < D := Nat.mul_pos (by decide) (Nat.factorial_pos k)
  have twoD : 2 ∣ D := dvd_mul_right _ _
  have build (E : Finset (ℕ × ℕ)) :
      ∃ (Q : ℕ) (h : ℕ → ℕ), 0 < Q ∧ D ∣ Q ∧
        (∀ i, D ∣ h i ∧ Nat.Coprime (1 + h i) Q) ∧
        (∀ e ∈ E, e.1 < e.2 → ∃ b, good C b ∧ 2*b ∣ Q ∧
          2*b ∣ (1 + h e.1) + (1 + h e.2)) := by
    induction E using Finset.induction_on with
    | empty =>
      refine ⟨D, fun _ => 0, hD, dvd_refl _, ?_, ?_⟩
      · intro i
        exact ⟨dvd_zero _, Nat.coprime_one_left _⟩
      · simp
    | @insert e E _ ih =>
      obtain ⟨Q, h, hQ, dQ, units, pairs⟩ := ih
      obtain ⟨b, hb, hcop⟩ := s C Q hC hQ
      have hb2 := hb.1
      let r (i : ℕ) := if i = e.2 then b - 2 else 0
      let g (i : ℕ) := (Nat.chineseRemainder hcop.symm (h i) (r i)).val
      have old (i : ℕ) : g i ≡ h i [MOD Q] :=
        (Nat.chineseRemainder hcop.symm (h i) (r i)).property.1
      have newMod (i : ℕ) : g i ≡ r i [MOD b] :=
        (Nat.chineseRemainder hcop.symm (h i) (r i)).property.2
      have dg (i : ℕ) : D ∣ g i :=
        Nat.modEq_zero_iff_dvd.mp (((old i).of_dvd dQ).trans
          (Nat.modEq_zero_iff_dvd.mpr (units i).1))
      refine ⟨Q*b, g, Nat.mul_pos hQ (by omega), dQ.trans (dvd_mul_right _ _), ?_, ?_⟩
      · intro i
        refine ⟨dg i, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
        · exact ((old i).add_left 1).gcd_eq.trans (units i).2
        · apply ((newMod i).add_left 1).gcd_eq.trans
          change Nat.Coprime (1 + r i) b
          by_cases hi : i = e.2
          · rw [show 1 + r i = b - 1 by simp [r, hi]; omega]
            exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left b)
          · simp [r, hi]
      · intro f hf hlt
        rcases Finset.mem_insert.mp hf with rfl | hmem
        · refine ⟨b, hb, mul_dvd_mul (twoD.trans dQ) (dvd_refl b), ?_⟩
          apply (Nat.coprime_two_left.mpr hb.2.1).mul_dvd_of_dvd_of_dvd
          · have even (i : ℕ) : g i ≡ 0 [MOD 2] :=
              Nat.modEq_zero_iff_dvd.mpr (twoD.trans (dg i))
            apply Nat.modEq_zero_iff_dvd.mp
            exact (((even f.1).add_left 1).add ((even f.2).add_left 1)).trans (by decide)
          · apply Nat.modEq_zero_iff_dvd.mp
            apply (((newMod f.1).add_left 1).add ((newMod f.2).add_left 1)).trans
            rw [show (1 + r f.1) + (1 + r f.2) = b by simp [r, hlt.ne]; omega]
            exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)
        · obtain ⟨a, ha, da, sa⟩ := pairs f hmem hlt
          refine ⟨a, ha, da.trans (dvd_mul_right _ _), ?_⟩
          have eq := ((old f.1).add_left 1).add ((old f.2).add_left 1)
          exact Nat.modEq_zero_iff_dvd.mp
            ((eq.of_dvd da).trans (Nat.modEq_zero_iff_dvd.mpr sa))
  obtain ⟨Q, h, hQ, dQ, units, pairs⟩ := build ((range k ×ˢ range k).filter (fun e => e.1 < e.2))
  let t (i : ℕ) := h i % Q + i * Q
  have eq (i : ℕ) : t i ≡ h i [MOD Q] := by
    unfold t Nat.ModEq
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have mono : StrictMono t := by
    intro i j hij
    have step : (i+1)*Q ≤ j*Q := Nat.mul_le_mul_right Q hij
    rw [Nat.add_mul, one_mul] at step
    have hi := Nat.mod_lt (h i) hQ
    unfold t
    omega
  let H := (range k).image t
  have size : H.card = k := (card_image_of_injective _ mono.injective).trans (card_range k)
  refine ⟨H, Q, 1, size.ge, ?_, hQ, ?_, ?_⟩
  · intro p hp
    by_cases small : p ≤ k
    · have pd : p ∣ D := (Nat.dvd_factorial hp.pos small).trans (dvd_mul_left _ _)
      have sub : H.image (fun x => x % p) ⊆ {0} := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        apply mem_singleton.mpr
        exact ((eq i).of_dvd (pd.trans dQ)).trans
          (Nat.modEq_zero_iff_dvd.mpr (pd.trans (units i).1))
      exact lt_of_le_of_lt (card_le_card sub) (by simpa using hp.one_lt)
    · exact lt_of_le_of_lt card_image_le (by rw [size]; omega)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ((eq i).add_left 1).gcd_eq.trans (units i).2
  · intro n hn x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hij := mono.lt_iff_lt.mp hxy
    obtain ⟨b, hb, db, sb⟩ := pairs (i,j)
      (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩) hij
    refine ⟨b, hb, Nat.le_of_dvd hQ ((dvd_mul_left b 2).trans db), ?_⟩
    have sumEq := (hn.add (eq i)).add (hn.add (eq j))
    exact Nat.modEq_zero_iff_dvd.mp
      ((sumEq.of_dvd db).trans (Nat.modEq_zero_iff_dvd.mpr sb))

end PrimePair



namespace PrimePair
open Finset

theorem consecutive : Consecutive := by
  intro p q hp hq hpq hgap
  have monoP : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let i := Nat.count Nat.Prime p
  have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hij : i < Nat.count Nat.Prime q := by
    apply monoP.lt_iff_lt.mp
    rwa [hi, hj]
  have hnext : Nat.nth Nat.Prime (i + 1) = q := by
    have hle : Nat.nth Nat.Prime (i + 1) ≤ q := by
      exact (monoP.monotone hij).trans_eq hj
    apply hle.eq_of_not_lt
    intro hlt
    have hgt : p < Nat.nth Nat.Prime (i + 1) := by
      rw [← hi]
      exact monoP (Nat.lt_succ_self i)
    exact hgap _ hgt hlt (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
  refine ⟨i + 1, Nat.succ_pos _, ?_⟩
  change Nat.nth Nat.Prime i + Nat.nth Nat.Prime (i + 1) = p + q
  rw [hi, hnext]

theorem second (iso : Isolated) (con : Consecutive)
    (crt : ∀ C k : ℕ, 2 ≤ C → 2 ≤ k → ∃ (H : Finset ℕ) (Q v : ℕ),
      k ≤ H.card ∧ admiss H ∧ 0 < Q ∧ (∀ h ∈ H, Nat.Coprime (v+h) Q) ∧
      (∀ n : ℕ, n ≡ v [MOD Q] → ∀ x ∈ H, ∀ y ∈ H, x < y →
        ∃ b : ℕ, good C b ∧ b ≤ Q ∧ 2*b ∣ (n+x)+(n+y))) : PairExists := by
  intro C hC
  obtain ⟨k, hk, hiso⟩ := iso 1 le_rfl
  obtain ⟨H, Q, v, hcard, hadm, hQ, hcop, hcrt⟩ := crt C k hC hk
  have hH : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨n, hn, hmod, hmany, hinside, _⟩ :=
    hiso H hcard hadm Q v hQ hcop (Q + 1) C (H.max' hH)
  let T := H.filter (fun h => Nat.Prime (n + h))
  have hT : 2 ≤ T.card := hmany
  have hne : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' hne
  have hx : x ∈ T := min'_mem T hne
  have hrest : (T.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]
    omega
  let y := (T.erase x).min' hrest
  obtain ⟨hyx, hy⟩ := mem_erase.mp (min'_mem (T.erase x) hrest)
  have hxy : x < y := lt_of_le_of_ne (min'_le T y hy) (Ne.symm hyx)
  obtain ⟨hxH, hpx⟩ := mem_filter.mp hx
  obtain ⟨hyH, hpy⟩ := mem_filter.mp hy
  have hgap : ∀ r : ℕ, n + x < r → r < n + y → ¬ r.Prime := by
    intro r hrx hry hr
    have hyL : y ≤ H.max' hH := le_max' H y hyH
    have hr' : Nat.Prime (n + (r - n)) := by
      rwa [Nat.add_sub_of_le (show n ≤ r by omega)]
    have hrH := hinside (r - n) (by omega) hr'
    have hrT : r - n ∈ T.erase x :=
      mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨hrH, hr'⟩⟩
    have : y ≤ r - n := min'_le _ _ hrT
    omega
  obtain ⟨i, hi, hsum⟩ := con _ _ hpx hpy (by omega) hgap
  obtain ⟨b, hb, hbQ, d, hd⟩ := hcrt n hmod x hxH y hyH hxy
  have heq : (n + x) + (n + y) = 2 * (b * d) := hd.trans (Nat.mul_assoc 2 b d)
  exact ⟨b, b * d, hb, ⟨i, hi, hsum.trans heq⟩, by omega, dvd_mul_right _ _⟩

theorem finish (result : PairExists) : ¬ (by
  classical
  exact
    let P (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)
    let S (i : ℕ) : ℕ := P i + P (i + 1)
    let a (n : ℕ) : ℕ :=
      if n = 0 then 0
      else sInf { k : ℕ | k > n ∧ S n ∣ S k }
    ∃ C : ℕ, ∀ n : ℕ, n > 0 → S (a n) / S n ≤ C) := by
  intro h
  change ∃ C : ℕ, ∀ n : ℕ, n > 0 →
    sumP (if n = 0 then 0 else sInf {k : ℕ | k > n ∧ sumP n ∣ sumP k}) / sumP n ≤ C at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨b, a, hb, ⟨k, hk, hka⟩, hba, hdiv⟩ := result (max 2 C) (le_max_left _ _)
  obtain ⟨n, hn, hnb⟩ := hb.2.2.1
  have increasing : ∀ i j : ℕ, 0 < i → i < j → sumP i < sumP j := by
    intro i j hi hij
    have monoP : StrictMono (Nat.nth Nat.Prime) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime
    unfold sumP nthP
    exact Nat.add_lt_add (monoP (by omega)) (monoP (by omega))
  have hnk : n < k := by
    rcases lt_trichotomy n k with hlt | heq | hgt
    · exact hlt
    · subst k
      omega
    · have := increasing k n hk hgt
      omega
  let T := {l : ℕ | l > n ∧ sumP n ∣ sumP l}
  have hT : T.Nonempty := by
    refine ⟨k, hnk, ?_⟩
    rw [hnb, hka]
    exact Nat.mul_dvd_mul_left 2 hdiv
  let l := sInf T
  have hl : n < l ∧ sumP n ∣ sumP l := Nat.sInf_mem hT
  let j := sumP l / sumP n
  have hjC : j ≤ C := by
    specialize hC n hn
    rw [ite_eq_right (Nat.ne_of_gt hn)] at hC
    exact hC
  have heq : j * sumP n = sumP l := Nat.div_mul_cancel hl.2
  have hj : 2 ≤ j := by
    by_contra! hsmall
    have hle : j * sumP n ≤ 1 * sumP n := Nat.mul_le_mul_right _ (by omega)
    have := increasing n l hn hl.1
    omega
  apply hb.2.2.2 j hj (hjC.trans (le_max_right _ _))
  refine ⟨l, lt_trans hn hl.1, ?_⟩
  rw [← heq, hnb, Nat.mul_left_comm]

end PrimePair

namespace PrimePair
theorem produce (ap : AP) : PairExists := by
  have hs := isolate ap
  exact second hs consecutive (paircrt (supply hs consecutive))
end PrimePair
