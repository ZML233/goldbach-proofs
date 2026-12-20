import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

variable {Y A B P Q : ℕ}

private lemma gap {u v i j : ℕ} (hy : 10^10 ≤ Y) (hu : u ≤ Y^i)
    (hv : Y^j ≤ v) (hij : i + 1 ≤ j) : 4 * u ≤ v := by
  have h4 : 4 ≤ Y := le_trans (by decide) hy
  calc
    4 * u ≤ Y * Y^i := Nat.mul_le_mul h4 hu
    _ = Y^(i+1) := (pow_succ' Y i).symm
    _ ≤ Y^j := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) h4) hij
    _ ≤ v := hv

private structure EdgeData (A B P Q : ℕ) (e : E) : Prop where
  a : e.1.1 ∈ Ioc A (4*A)
  b : e.1.2 ∈ Ioc B (4*B)
  p : P < e.2.1
  q : Q < e.2.2
  qUpper : e.2.2 ≤ 4*Q
  pPrime : e.2.1.Prime
  qPrime : e.2.2.Prime

private lemma edgeData {e : E} (he : e ∈ edges A B P Q) : EdgeData A B P Q e := by
  simp only [edges, box, pr, mem_filter, mem_product] at he
  obtain ⟨⟨⟨ha, hb, _⟩, ⟨hp, hpp⟩, hq, hqp⟩, _⟩ := he
  exact ⟨ha, hb, (mem_Ioc.mp hp).1, (mem_Ioc.mp hq).1, (mem_Ioc.mp hq).2, hpp, hqp⟩

private lemma largePrime {u v p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hv : 0 < v) (hlt : v < p) (heq : u*p = v*q) : u = v ∧ p = q := by
  have hd : p ∣ v*q := heq ▸ dvd_mul_left p u
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt hv hlt))
  rw [hpq] at heq
  exact ⟨Nat.mul_right_cancel hq.pos heq, hpq⟩

private lemma sameRow (s : Scale Y A B P Q) {e f : E}
    (he : e ∈ edges A B P Q) (hf : f ∈ edges A B P Q)
    (hr : row e = row f) (ha : e.1.1 = f.1.1) : e = f := by
  obtain ⟨ht, hp⟩ := Prod.mk.inj hr
  simp only [total, ha, hp] at ht
  have de := edgeData he
  have df := edgeData hf
  have hb := mem_Ioc.mp df.b
  have hlt := hb.2.trans_lt ((gap s.big s.bh s.ql (by decide)).trans_lt de.q)
  obtain ⟨hbe, hq⟩ := largePrime de.qPrime df.qPrime
    (Nat.zero_le B |>.trans_lt hb.1) hlt (Nat.add_left_cancel ht)
  exact Prod.ext (Prod.ext ha hbe) (Prod.ext hp hq)

private lemma sameCol (s : Scale Y A B P Q) {e f : E}
    (he : e ∈ edges A B P Q) (hf : f ∈ edges A B P Q)
    (hc : col e = col f) (hb : e.1.2 = f.1.2) : e = f := by
  obtain ⟨ht, hq⟩ := Prod.mk.inj hc
  simp only [total, hb, hq] at ht
  have de := edgeData he
  have df := edgeData hf
  have ha := mem_Ioc.mp df.a
  have hlt := ha.2.trans_lt ((gap s.big s.ah s.pl (by decide)).trans_lt de.p)
  obtain ⟨hae, hp⟩ := largePrime de.pPrime df.pPrime
    (Nat.zero_le A |>.trans_lt ha.1) hlt (Nat.add_right_cancel ht)
  exact Prod.ext (Prod.ext hae hb) (Prod.ext hp hq)

private lemma sameEndpoints (s : Scale Y A B P Q) {e f : E}
    (he : e ∈ edges A B P Q) (hf : f ∈ edges A B P Q)
    (hr : row e = row f) (hc : col e = col f) : e = f := by
  apply sameRow s he hf hr
  obtain ⟨ht, hp⟩ := Prod.mk.inj hr
  have hq := (Prod.mk.inj hc).2
  simp only [total, hp, hq] at ht
  have de := edgeData he
  have df := edgeData hf
  have hqp := df.qUpper.trans_lt ((gap s.big s.qh s.pl (by decide)).trans_lt df.p)
  have hcop := (Nat.coprime_primes df.qPrime df.pPrime).mpr hqp.ne
  have hm : e.1.1 * f.2.1 ≡ f.1.1 * f.2.1 [MOD f.2.2] := by
    rw [← Nat.add_mul_modulus_modEq_iff (b := e.1.2), ht, Nat.add_mul_modulus_modEq_iff]
  have hlt := (gap s.big s.ah s.ql (by decide)).trans_lt df.q
  exact (hm.cancel_right_of_coprime hcop).eq_of_lt_of_lt
    ((mem_Ioc.mp de.a).2.trans_lt hlt) ((mem_Ioc.mp df.a).2.trans_lt hlt)

private def pairsAt (F : Finset E) (v : E → V) :=
  (F ×ˢ F).filter fun t => v t.1 = v t.2

private lemma pairsAt_card {F : Finset E} {v : E → V} {S : Finset ℕ}
    (c : E → ℕ) (hc : ∀ {e}, e ∈ F → c e ∈ S)
    (huniq : ∀ {e f}, e ∈ F → f ∈ F → v e = v f → c e = c f → e = f) :
    (pairsAt F v).card ≤ F.card * S.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => (t.1, c t.2))
  · intro t ht
    obtain ⟨ht₁, ht₂⟩ := mem_product.mp (mem_filter.mp ht).1
    exact mem_product.mpr ⟨ht₁, hc ht₂⟩
  · intro t ht u hu h
    obtain ⟨htm, htv⟩ := mem_filter.mp ht
    obtain ⟨hum, huv⟩ := mem_filter.mp hu
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (huniq (mem_product.mp htm).2 (mem_product.mp hum).2
      (htv.symm.trans ((congrArg v h₁).trans huv)) h₂)

private def repeatRow (t : E × E) : Path4 := ((t.1, t.1), (t.2, t.2))

private def repeatCol (t : E × E) : Path4 := ((t.1, t.2), (t.2, t.1))

private lemma walkCover (s : Scale Y A B P Q) :
    let F := edges A B P Q
    walks F ⊆ regulars F ∪
      ((pairsAt F row).image repeatRow ∪ (pairsAt F col).image repeatCol) := by
  intro F z hz
  rcases z with ⟨⟨e, f⟩, g, h⟩
  have hm := hz
  simp only [walks, mem_filter, mem_product, walk] at hm
  obtain ⟨⟨⟨he, hf⟩, hg, hh⟩, hef, hfg, hgh, hhe⟩ := hm
  by_cases hp : e.2.1 = f.2.1
  · have hr : row e = row f := Prod.ext (Prod.mk.inj hef).1 hp
    have ef := sameEndpoints s he hf hr hef
    have gh := sameEndpoints s hg hh (hfg.symm.trans (hr.symm.trans hhe.symm)) hgh
    apply mem_union_right
    apply mem_union_left
    refine mem_image.mpr ⟨(e, g), mem_filter.mpr
      ⟨mem_product.mpr ⟨he, hg⟩, hr.trans hfg⟩, ?_⟩
    rw [← ef, ← gh]
    rfl
  by_cases hq : e.2.2 = g.2.2
  · have hc : col e = col g := Prod.ext
      ((Prod.mk.inj hef).1.trans (Prod.mk.inj hfg).1) hq
    have eh := sameEndpoints s he hh hhe.symm (hc.trans hgh)
    have fg := sameEndpoints s hf hg hfg (hef.symm.trans hc)
    apply mem_union_right
    apply mem_union_right
    refine mem_image.mpr ⟨(e, f), mem_filter.mpr
      ⟨mem_product.mpr ⟨he, hf⟩, hef⟩, ?_⟩
    rw [← eh, ← fg]
    rfl
  exact mem_union_left _ (mem_filter.mpr ⟨hz, hp, hq⟩)

private lemma walks_bound (s : Scale Y A B P Q) :
    let F := edges A B P Q
    (walks F).card ≤ (regulars F).card +
      F.card * ((Ioc A (4*A)).card + (Ioc B (4*B)).card) := by
  intro F
  refine (card_le_card (walkCover s)).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  rw [Nat.mul_add]
  refine (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans ?_) (card_image_le.trans ?_))
  · exact pairsAt_card (fun e => e.1.1) (fun he => (edgeData he).a) (sameRow s)
  · exact pairsAt_card (fun e => e.1.2) (fun he => (edgeData he).b) (sameCol s)

private lemma interval_card (m : ℕ) : (Ioc m (4*m)).card ≤ 4*m := by
  rw [Nat.card_Ioc]
  exact Nat.sub_le _ _

private lemma primes_card (m : ℕ) : (pr m).card ≤ 4*m :=
  (card_filter_le _ _).trans (interval_card m)

private lemma edges_card (s : Scale Y A B P Q) :
    (edges A B P Q).card ≤ 256 * Y^9600 := by
  refine (card_filter_le (box A B P Q) _).trans ?_
  simp only [box, card_product]
  calc
    _ ≤ (4*A * (4*B)) * (4*P * (4*Q)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (interval_card A) (primes_card B))
        (Nat.mul_le_mul (primes_card P) (primes_card Q))
    _ = 256 * ((A*P) * (B*Q)) := by ring
    _ = 256 * Y^9600 := by rw [s.ap, s.bq, ← pow_add]

private lemma raiseBound {m i j : ℕ} (hy : 0 < Y) (hm : m ≤ Y^i) (hij : i ≤ j) :
    m ≤ Y^j := hm.trans (Nat.pow_le_pow_right hy hij)

theorem repeated {Y A B P Q : ℕ} (s : Scale Y A B P Q)  :
 (walks (edges A B P Q)).card ≤ (regulars (edges A B P Q)).card + Y^11210 := by
  refine (walks_bound s).trans (Nat.add_le_add_left ?_ _)
  have hY : 2048 ≤ Y := le_trans (by decide) s.big
  have hy : 0 < Y := lt_of_lt_of_le (by decide) hY
  have hA := raiseBound hy s.ah (by decide : 1597 ≤ 1599)
  have hsum : (Ioc A (4*A)).card + (Ioc B (4*B)).card ≤ 8 * Y^1599 := by
    refine (Nat.add_le_add (interval_card A) (interval_card B)).trans ?_
    calc
      4*A + 4*B ≤ 4 * Y^1599 + 4 * Y^1599 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ s.bh)
      _ = 8 * Y^1599 := by rw [← Nat.add_mul]
  refine raiseBound hy ?_ (by decide : 11200 ≤ 11210)
  calc
    _ ≤ 256 * Y^9600 * (8 * Y^1599) := Nat.mul_le_mul (edges_card s) hsum
    _ = 2048 * Y^11199 := by
      rw [mul_mul_mul_comm, ← pow_add, show (256 : ℕ) * 8 = 2048 by decide,
        show (9600 : ℕ) + 1599 = 11199 by decide]
    _ ≤ Y * Y^11199 := Nat.mul_le_mul_right _ hY
    _ = Y^11200 := by rw [show (11200 : ℕ) = 11199 + 1 by decide, pow_succ' Y 11199]

end Mx
