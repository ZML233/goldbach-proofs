import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ShortHeight
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Search
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Exclusion
import Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorConsecutive
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARDone

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Factoring off all simple primes and testing the two neighbours.
-/
namespace Neighbours.Sieve
open Check OrderTriple OAI.NumberTheory.Beal

def SmoothSimple (b m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ∣ b ∨ p^2 ∣ m

variable {b m n p : ℕ}

lemma SmoothSimple.padded (h : SmoothSimple b n) (hn : 0 < n) (hb : 0 < b) :
    Full 2 (b^2*n) := by
  intro p hp hd
  apply (hp.pow_dvd_iff_le_factorization (by positivity : b^2*n ≠ 0)).mp
  by_cases he : p ∣ b
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd he 2) _
  have hv := (hp.dvd_mul.mp hd).resolve_left (fun ht => he (hp.dvd_of_dvd_pow ht))
  exact dvd_mul_of_dvd_right ((h p hp hv).resolve_left he) _

lemma SmoothSimple.product {a : ℕ} (h : SmoothSimple b a) (g : SmoothSimple b n) :
    SmoothSimple b (a*n) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with he|he
  · exact (h p hp he).imp_right fun h' => dvd_mul_of_dvd_left h' n
  exact (g p hp he).imp_right fun h' => dvd_mul_of_dvd_right h' a

lemma weakPad (h : Weak137 n) : SmoothSimple 6 n := by
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  rcases prime_cases p with h₂|h₃|h₅
  · left; subst p; decide
  · left; subst p; decide
  exact .inr (h p hp h₅ hd)

lemma rapid_ok (h : Triple137 n) (hn : 1000 < n) (hr : rapid n = true) : False := by
  have hl := weakPad h.left
  have hu := weakPad h.right
  have h1 : 0 < n-1 := by omega
  have he : n*n-1 = (n-1)*(n+1) := by
    have hh : (n-1)*(n+1)+1=n*n := by
      have hs (x : ℕ) : x*((x+1)+1)+1=(x+1)*(x+1) := by ring
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hs (n-1)
    omega
  have hZ := (hl.product hu).padded (by positivity) (by decide)
  rw [← he] at hZ
  have hc := first_ok.test (show 0 < 36*(n*n-1) by rw [he]; positivity) hZ
  let z := 36*(n*n-1)
  change cond (Nat.beq (Nat.mod z (Nat.mul (z.gcd first) (z.gcd first))) 0)
    (nearby n) true = true at hr
  change Nat.beq (Nat.mod z (Nat.mul (z.gcd first) (z.gcd first))) 0 = true at hc
  rw [hc,Bool.cond_true] at hr
  simp only [nearby,Bool.or_eq_true] at hr
  rcases hr with (h|h)|h
  · exact (not_le.mpr hn) (Nat.le_of_ble_eq_true h)
  · exact trial_ok (by positivity) (hl.padded h1 (by decide)) h
  exact trial_ok (by positivity) (hu.padded (by omega) (by decide)) h

def simplePart (n : ℕ) := part n (fun _ a => if a=1 then 1 else 0)

lemma simpleVal (n p : ℕ) : (simplePart n).factorization p =
    if n.factorization p=1 then 1 else 0 :=
  part_val _ _ _ (by decide)

lemma simplePos (n : ℕ) : 0 < simplePart n := part_pos _ _

lemma SmoothSimple.dvd (h : SmoothSimple b n) (hn : 0 < n) (hb : 0 < b) :
    simplePart n ∣ b := by
  apply (Nat.factorization_le_iff_dvd (simplePos _).ne' hb.ne').mp
  intro p
  rw [simpleVal]
  split
  · rename_i he
    have hp : Nat.Prime p := by
      by_contra hg
      rw [Nat.factorization_eq_zero_of_not_prime _ hg] at he
      contradiction
    apply (hp.dvd_iff_one_le_factorization hb.ne').mp
    exact (h p hp (Nat.dvd_of_factorization_pos (show n.factorization p ≠ 0 by omega))).resolve_right fun hd => by
      have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
      omega
  exact Nat.zero_le _

lemma simpleFactors (hn : 0 < n) :
    ∃ u x : ℕ, 0 < u ∧ 0 < x ∧ n=simplePart n*u^3*x^2 := by
  let x := part n (fun _ => whole 2)
  let u := part n (fun _ => tailAt 2 1)
  have hx : 0 < x := part_pos _ _
  have hu : 0 < u := part_pos _ _
  have hd := simplePos n
  refine ⟨u,x,hu,hx,by_val hn (by positivity) ?_⟩
  intro p hp
  rw [val_mul (by positivity) (by positivity),val_mul hd (by positivity),val_pow,val_pow,simpleVal]
  unfold u x
  rw [part_val _ _ _ (by decide),part_val _ _ _ (by decide)]
  unfold whole body tailAt
  split_ifs <;> omega

end Neighbours.Sieve

/-
Basic consequences of a hypothetical powerful block.
The elementary square range uses the registered Sylvester-Schur result.
-/
namespace Neighbours.Sieve
open Check OrderTriple OAI.NumberTheory.Beal Finset

def blockProduct (a k : ℕ) := ∏ i ∈ range k, (a+i)

structure Run (a k : ℕ) : Prop where
  pos : 0 < a
  len : 3 ≤ k
  full : Full 2 (blockProduct a k)

variable {a k i j p : ℕ}

lemma blockIoc (n k : ℕ) : blockProduct (n+1) k = ∏ i ∈ Ioc n (n+k), i := by
  have he : Ioc n (n+k) = Ico (n+1) (n+k+1) := by
    ext x
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [he,prod_Ico_eq_prod_range,show n+k+1-(n+1)=k by omega]
  rfl

lemma blockPos (ha : 0 < a) (k : ℕ) : 0 < blockProduct a k :=
  prod_pos fun _ _ => by omega

lemma Run.force (h : Run a k) (hi : i < k) (hp : p.Prime)
    (h₁ : i < p) (h₂ : k ≤ i+p) (hd : p ∣ a+i) : p^2 ∣ a+i := by
  have ha := h.pos
  have hmem : i ∈ range k := mem_range.mpr hi
  have hv := h.full p hp (dvd_trans hd (dvd_prod_of_mem (fun x => a+x) hmem))
  apply (hp.pow_dvd_iff_le_factorization (by omega : a+i ≠ 0)).mpr
  unfold blockProduct at hv
  rw [Nat.factorization_prod_apply (fun z _ => by omega),sum_eq_single i] at hv
  · exact hv
  · intro j hj hji
    rw [mem_range] at hj
    by_contra he
    have hd' := Nat.dvd_of_factorization_pos he
    rcases lt_or_gt_of_ne hji with hl|hl
    · have := Nat.le_of_dvd (by omega : 0 < a+i-(a+j)) (Nat.dvd_sub hd hd')
      omega
    have := Nat.le_of_dvd (by omega : 0 < a+j-(a+i)) (Nat.dvd_sub hd' hd)
    omega
  exact fun he => (he hmem).elim

lemma Run.after (h : Run a k) : k+1 < a := by
  have ha := h.pos
  have hk := h.len
  by_contra! he
  let X := a+(k-1)
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (X/2) (by unfold X; omega)
  unfold X at h₁ h₂
  have ht : a+(p-a)=p := by omega
  have hd := h.force (i:=p-a) (by omega) hp (by omega) (by omega) (by rw [ht])
  rw [ht] at hd
  have hl := Nat.le_of_dvd hp.pos hd
  nlinarith [hp.two_le]

lemma Run.above (h : Run a k) : k^2 < a+(k-1) := by
  have hk := h.len
  have ha := h.after
  obtain ⟨i,hi,p,hp,hpk,hd⟩ :=
    Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorProductConsecutive a k
      (by omega) (by omega)
  have hh := Nat.le_of_dvd (by omega : 0 < a+i) (h.force hi hp (by omega) (by omega) hd)
  exact (Nat.pow_lt_pow_left hpk (by decide : 2 ≠ 0)).trans_le (by omega)

end Neighbours.Sieve

/-
Reduction of the short-interval question to the finite certificates.
-/
namespace Neighbours.Sieve
open Check OrderTriple OAI.NumberTheory.Beal

def Tagged (n : ℕ) : Prop :=
  (2 ∣ n ∧ hit n 154 evenMask = true) ∨ (¬2 ∣ n ∧ hit n 154 oddMask = true)

structure Scans : Prop where
  one : Sweep rapid 1 (2^44) 6 34
  base : Sweep rapid 1 (2^39) 1 1
  two : Sweep rapid 2 (2^38) 1 1
  three : Sweep rapid 3 (2^39) 1 1
  six : Sweep rapid 6 (2^33) 1 1
  ea : Sweep rapid 5 (2^51) 154 evenMask
  eb : Sweep rapid 10 (2^51) 154 evenMask
  ec : Sweep rapid 15 (2^46) 154 evenMask
  ed : Sweep rapid 30 (2^46) 154 evenMask
  oa : Sweep rapid 5 (2^57) 154 oddMask
  ob : Sweep rapid 15 (2^52) 154 oddMask

variable {p n x d m q mask : ℕ}

lemma hit_one (n : ℕ) : hit n 1 1 = true := by
  have hv : Nat.mod n 1 = 0 := Nat.mod_one _
  rw [hit,hv]
  decide

lemma hit_unit (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) : hit n 6 34 = true := by
  have hv : Nat.mod n 6 = 1 ∨ Nat.mod n 6 = 5 := by change n % 6 = 1 ∨ n % 6 = 5; omega
  rcases hv with h|h <;> rw [hit,h] <;> decide

lemma Sweep.elim (s : Sweep rapid d m q mask) (hn : 1000 < n) (h : Triple137 n)
    (he : simplePart n = d) (hm : n < m) (ht : hit n q mask = true) : False := by
  obtain ⟨u,x,hu,hx,hr⟩ := simpleFactors (show 0 < n by omega)
  rw [he] at hr
  apply rapid_ok h hn
  rw [hr] at hm ht ⊢
  exact s _ _ hu hx hm ht

lemma simple_dvd_self (hn : 0 < n) : simplePart n ∣ n := by
  obtain ⟨u,x,_,_,hr⟩ := simpleFactors hn
  exact ⟨u^3*x^2,hr.trans (mul_assoc ..)⟩

lemma sixChoices (h : d ∣ 6) : d=1 ∨ d=2 ∨ d=3 ∨ d=6 := by
  have := Nat.le_of_dvd (by decide : 0 < 6) h
  interval_cases d <;> omega

lemma fiveChoices (h : d ∣ 30) (h₅ : 5 ∣ d) : d=5 ∨ d=10 ∨ d=15 ∨ d=30 := by
  obtain ⟨u,rfl⟩ := h₅
  have hh : u ∣ 6 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp h
  rcases sixChoices hh with h|h|h|h <;> omega

lemma capAt (h : Triple137 n) (hn : 0 < n) {b : ℕ}
    (hh : ∀ a c : ℕ, (a ≠ 0 ↔ 2 ∣ n) → (c ≠ 0 ↔ 3 ∣ n) →
      cutoff137 a c (n.factorization 5) ≤ b) :
    n < 2^b := by
  apply lt_of_lt_of_le h.cap
  apply Nat.pow_le_pow_right (by decide)
  apply hh
  · exact ⟨Nat.dvd_of_factorization_pos, fun he =>
      (Nat.prime_two.factorization_pos_of_dvd hn.ne' he).ne'⟩
  exact ⟨Nat.dvd_of_factorization_pos, fun he =>
    (Nat.prime_three.factorization_pos_of_dvd hn.ne' he).ne'⟩

lemma ordinary137 (s : Scans) (h : Triple137 n) (hn : 1000 < n)
    (h₅ : n.factorization 5 ≠ 1) : False := by
  have hn' : 0 < n := by omega
  have hf : SmoothSimple 6 n := by
    intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    rcases prime_cases p with he|he|he
    · left; subst p; decide
    · left; subst p; decide
    right
    rcases he.eq_or_lt with he|he
    · subst p
      have hv := hp.factorization_pos_of_dvd hn'.ne' hd
      exact (hp.pow_dvd_iff_le_factorization hn'.ne').mpr (by omega)
    exact h.mid _ hp he hd
  have hd := simple_dvd_self hn'
  rcases sixChoices (hf.dvd hn' (by decide)) with he|he|he|he
  · by_cases h₂ : 2 ∣ n
    · exact s.base.elim hn h he (capAt h hn' (by
        intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) (hit_one _)
    by_cases h₃ : 3 ∣ n
    · exact s.base.elim hn h he (capAt h hn' (by
        intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) (hit_one _)
    exact s.one.elim hn h he (capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) (hit_unit h₂ h₃)
  · rw [he] at hd
    exact s.two.elim hn h he (capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) (hit_one _)
  · rw [he] at hd
    exact s.three.elim hn h he (capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) (hit_one _)
  rw [he] at hd
  exact s.six.elim hn h he (capAt h hn' (by
    intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) (hit_one _)

lemma extra137 (s : Scans) (h : Triple137 n) (hn : 1000 < n)
    (h₅ : n.factorization 5 = 1) (ht : Tagged n) : False := by
  have hn' : 0 < n := by omega
  have hf : SmoothSimple 30 n := by
    intro p hp hd
    rcases lt_or_ge 5 p with he|he
    · exact .inr (h.mid _ hp he hd)
    left
    interval_cases p <;> first | decide | contradiction
  have hp : 5 ∣ simplePart n := Nat.dvd_of_factorization_pos (by rw [simpleVal,h₅]; decide)
  have hd := simple_dvd_self hn'
  have hc := fiveChoices (hf.dvd hn' (by decide)) hp
  rcases ht with ⟨h₂,ht⟩|⟨h₂,ht⟩
  · have hm : n < 2^51 := capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)
    have hg (h₃ : 3 ∣ n) : n < 2^46 := capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)
    rcases hc with he|he|he|he
    · exact s.ea.elim hn h he hm ht
    · exact s.eb.elim hn h he hm ht
    · rw [he] at hd
      exact s.ec.elim hn h he (hg (by omega)) ht
    rw [he] at hd
    exact s.ed.elim hn h he (hg (by omega)) ht
  rcases hc with he|he|he|he
  · exact s.oa.elim hn h he (capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) ht
  · rw [he] at hd; omega
  · rw [he] at hd
    exact s.ob.elim hn h he (capAt h hn' (by
      intro a c ha hc; unfold cutoff137; split_ifs <;> omega)) ht
  rw [he] at hd
  omega

end Neighbours.Sieve

/-
Transferring a short-interval check from a residue to a genuine block.
-/
namespace Neighbours.Sieve
open Check

variable {a i j r d k K p n : ℕ}

lemma translated_dvd (h : p ∣ 60060) : p ∣ a % 60060 + i ↔ p ∣ a+i := by
  have ha := Nat.mod_add_div a 60060
  have hv := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h (a/60060))
    (m:=a % 60060+i))
  rwa [add_right_comm,ha] at hv

lemma freeAt_far (h : freeAt (a % 60060) K i p = true) (hp : p ∣ 60060)
    (hd : p ∣ a+i) : i < p ∧ K ≤ i+p := by
  have he := Nat.dvd_iff_mod_eq_zero.mp ((translated_dvd hp).mpr hd)
  change Nat.mod (Nat.add (a % 60060) i) p = 0 at he
  simp only [freeAt,he,far,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_refl,
    Bool.not_true,Bool.false_eq_true,or_false] at h
  exact ⟨Nat.le_of_ble_eq_true h.1,Nat.le_of_ble_eq_true h.2⟩

lemma inner_far (h : inner (a % 60060) K i = true) (hp : p.Prime) (hl : 5 < p)
    (hd : p ∣ a+i) : i < p ∧ K ≤ i+p := by
  simp only [inner,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h7,h11⟩,h13⟩,h17⟩ := h
  by_cases hg : 17 ≤ p
  · simp only [far,Bool.and_eq_true] at h17
    have : i < 17 := Nat.le_of_ble_eq_true h17.1
    have : K ≤ i+17 := Nat.le_of_ble_eq_true h17.2
    omega
  have : p=7 ∨ p=11 ∨ p=13 := by interval_cases p <;> first | omega | contradiction
  rcases this with rfl|rfl|rfl
  · exact freeAt_far h7 (by decide) hd
  · exact freeAt_far h11 (by decide) hd
  exact freeAt_far h13 (by decide) hd

lemma primeScale (hp : p.Prime) (hl : 5 ≤ p) (hd : d ∣ 12) : (p^2).Coprime d := by
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hv := h.trans hd
  have := Nat.le_of_dvd (by decide : 0 < 12) hv
  interval_cases p <;> contradiction

lemma Run.scale (h : Run a k) (hk : k ≤ K) (hi : i < k) (hd : d ∣ 12)
    (he : a+i=d*n) (hp : p.Prime) (hl : 5 ≤ p) (hf : p ∣ n)
    (hs : p ∣ a+i → i < p ∧ K ≤ i+p) : p^2 ∣ n := by
  have ht : p ∣ a+i := he ▸ dvd_mul_of_dvd_right hf d
  obtain ⟨h₁,h₂⟩ := hs ht
  have hv := h.force hi hp h₁ (hk.trans h₂) ht
  rw [he] at hv
  exact (primeScale hp hl hd).dvd_of_dvd_mul_left hv

lemma Run.weak (h : Run a k) (hk : k ≤ K) (hi : i < k) (hd : d ∣ 12)
    (he : a+i=d*n) (hv : inner (a % 60060) K i = true)
    (h₅ : freeAt (a % 60060) K i 5 = true) : Weak137 n := by
  intro p hp hl hf
  apply h.scale hk hi hd he hp hl hf
  rcases hl.eq_or_lt with h|h
  · subst p; exact freeAt_far h₅ (by decide)
  exact inner_far hv hp h

lemma tag_lift (h : taggedAt (a % 60060) i d = true) (hd : 0 < d)
    (he : a+i=d*n) : Tagged n := by
  let u := (a % 60060+i)/d
  change (Nat.beq (Nat.mod 60060 (Nat.mul d 154)) 0 &&
    cond (Nat.beq (Nat.mod u 2) 0) (hit u 154 evenMask) (hit u 154 oddMask)) = true at h
  obtain ⟨hv,hh⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hv)
  have hf : a+i=a % 60060+i+d*(154*(z*(a/60060))) := by
    calc
      _ = a % 60060+i+60060*(a/60060) := by rw [add_right_comm,Nat.mod_add_div]
      _ = _ := by
        rw [show d*(154*(z*(a/60060))) = 60060*(a/60060) by
          rw [← mul_assoc,← mul_assoc,show d*154*z=60060 from hz.symm]]
  have hn : n=u+154*(z*(a/60060)) := by
    rw [← Nat.mul_div_cancel_left n hd,← he,hf,Nat.add_mul_div_left _ _ hd]
  have hm : Nat.mod u 2 = n % 2 := by rw [hn]; change u % 2 = _; omega
  have ht (M : ℕ) : hit u 154 M = hit n 154 M := by
    have hu : Nat.mod n 154 = Nat.mod u 154 := by
      rw [hn]; exact Nat.add_mul_mod_self_left _ _ _
    rw [hit,hit,hu]
  rw [hm,ht,ht] at hh
  by_cases ha : 2 ∣ n
  · rw [Nat.dvd_iff_mod_eq_zero.mp ha] at hh
    exact .inl ⟨ha,hh⟩
  have hb : Nat.beq (n % 2) 0 = false := by
    apply Bool.eq_false_iff.mpr
    exact fun hh => ha (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))
  rw [hb,Bool.cond_false] at hh
  exact .inr ⟨ha,hh⟩

end Neighbours.Sieve

/-
The restricted-triple idea for short blocks follows Xiru An's treatment
of Erdős 137. Here we include progressions with difference dividing 12
and permit a specified extra factor of five at the centre, reaching
blocks of length eighteen.
-/
namespace Neighbours.Sieve
open Check

variable {a k i j K d n : ℕ}

lemma noTriple (s : Scans) (h : Triple137 n) (hn : 1000 < n)
    (hs : Weak137 n ∨ Tagged n) : False := by
  by_cases he : n.factorization 5 = 1
  · apply extra137 s h hn he
    apply hs.resolve_left
    intro hw
    have hp : Nat.Prime 5 := by decide
    have hd : 5 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; decide)
    have := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (hw 5 hp le_rfl hd)
    omega
  exact ordinary137 s h hn he

lemma Run.short (h : Run a k) (s : Scans) (ha : 12000 < a) (hk : k ≤ 18) : False := by
  obtain ⟨K,j,d,hk',_,hj,ht⟩ := slotsAll (a % 60060) (Nat.zero_le _)
    (Nat.mod_lt _ (by decide)) k h.len hk
  simp only [slot,Bool.and_eq_true,Nat.beq_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,h12⟩,h₂⟩,_⟩,hm⟩,hh⟩,hh'⟩,hl⟩,hl'⟩,hc⟩,hf⟩ := ht
  let i := j-d
  have hd' : 0 < d := Nat.le_of_ble_eq_true hd
  have he : d ∣ 12 := Nat.dvd_of_mod_eq_zero h12
  have hs : d ≤ 12 := Nat.le_of_dvd (by decide) he
  have hi : 2*d ≤ j := Nat.le_of_ble_eq_true h₂
  have hdiv : d ∣ a+i := (translated_dvd (he.trans (by decide : 12 ∣ 60060))).mp
    (Nat.dvd_of_mod_eq_zero hm)
  obtain ⟨n,hn⟩ := hdiv
  have hn' : 1000 < n := by
    by_contra! hv
    have := Nat.mul_le_mul hs hv
    omega
  have hi₁ : i < k := by unfold i; omega
  have hu : a+j = d*(n+1) := by rw [mul_add,mul_one]; unfold i at hn; omega
  have hv : a+(i-d) = d*(n-1) := by rw [Nat.mul_sub,mul_one]; unfold i at *; omega
  have ht : Triple137 n := by
    refine ⟨h.weak hk' (by omega) he hv hl hl',h.weak hk' hj he hu hh hh',?_⟩
    intro p hp hp' hpn
    exact h.scale hk' hi₁ he hn hp hp'.le hpn (inner_far hc hp hp')
  apply noTriple s ht hn'
  rcases (Bool.or_eq_true ..).mp hf with h₅|h₅
  · exact .inl (h.weak hk' hi₁ he hn hc h₅)
  exact .inr (tag_lift h₅ hd' hn)

end Neighbours.Sieve
