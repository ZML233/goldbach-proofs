import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Obstruction

/-!
Templates for the GN06 obstruction. Use Y = 2^(4k), so Y^(1/4) = 2^k.
All scale comparisons below are on natural numbers. Residues are given
prime by prime, before CRT. Only the finite list of included primes matters.
-/

namespace GN06.Segments

open GN06.Obstruction

def copies (k : ℕ) : ℕ := 2 ^ k
def scale (k : ℕ) : ℕ := 2 ^ (4 * k)
def cost (k : ℕ) : ℕ := k * copies k
def cut (b k : ℕ) : ℕ := cost k / b
def advance (k : ℕ) : ℕ := cost k / 10

def pair (a c : ℕ) : Finset ℕ := {a-1, a+1, c-1, c+1}

structure Segment where
  length : ℕ
  block : Block length
  input₁ : ℕ
  input₂ : ℕ
  output₁ : ℕ
  output₂ : ℕ
  value : ℕ → ℕ

namespace Segment

def high (S : Segment) (z : ℕ) := S.block.edges.filter (fun e => z < e.2)
def labels (S : Segment) (z : ℕ) := (S.high z).image Prod.snd
def protect (S : Segment) (z : ℕ) := (S.high z).image Prod.fst ∪ S.block.last
def used (S : Segment) (z : ℕ) : Finset ℕ :=
  ((Finset.range (z+1)).filter Nat.Prime) ∪ S.labels z

def unitAt (S : Segment) (z a : ℕ) : Prop :=
  ∀ q ∈ S.used z, ¬ q ∣ S.value q + a

def source (S : Segment) (b k a p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ p ∧ p ∣ S.value p + a ∧
  (p ≤ cut b k ∨ (scale k < 2*p ∧ p ≤ 2 * scale k)) ∧
  ∀ q ∈ Finset.range p, q ∈ S.used (cut b k) → ¬ q ∣ S.value q + a

def Fits (S : Segment) (b k : ℕ) : Prop :=
  1 ≤ S.length ∧
  1 < S.input₁ ∧ S.input₁ + 2 < S.input₂ ∧ S.input₂ + 3 < S.output₁ ∧
  S.output₁ + 2 < S.output₂ ∧
  (∀ c ∈ ({S.input₁,S.input₂,S.output₁,S.output₂} : Finset ℕ), 15 ∣ c ∧ c % 2 = 1) ∧
  S.block.first = pair S.input₁ S.input₂ ∧ S.block.last = pair S.output₁ S.output₂ ∧
  S.block.Closed ∧
  (∀ j : Fin (S.length+1), ∀ a ∈ S.block.layers j,
      0 < a ∧ a % 2 = 0 ∧ a ≤ 100 * (scale k)^2) ∧
  S.block.Fits (S.source b k) ∧
  (∀ e ∈ S.block.edges, 0 < e.1 ∧ e.1 % 2 = 0 ∧ e.1 ≤ 100 * (scale k)^2) ∧
  (∀ a ∈ S.block.last, S.unitAt (cut b k) a) ∧
  S.value 2 % 2 = 1 ∧ S.value 3 % 3 = 0 ∧ S.value 5 % 5 = 0 ∧
  b * (S.labels (cut b k)).card ≤ 100 * copies k ∧
  (S.protect (cut b k)).card ≤ 100 * copies k

variable {S : Segment} {b k z q : ℕ}

theorem mem_used (h : q ∈ S.used z) :
    q.Prime ∧ q ≤ z ∨ q ∈ S.labels z := by
  simp only [used, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at h
  exact h.imp_left (fun h => ⟨h.2, by omega⟩)

theorem Fits.primes (h : S.Fits b k) : ∀ q ∈ S.used (cut b k), q.Prime := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hedges,_⟩ := h
  intro q hq
  rcases mem_used hq with h | h
  · exact h.1
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact (hedges e (Finset.mem_filter.mp he).1).1

theorem Fits.crt (h : S.Fits b k) :
    ∃ r < Centers.modulus (S.used (cut b k)),
       ∀ q ∈ S.used (cut b k), r % q = S.value q % q :=
  Centers.crt_residue h.primes S.value

end Segment

/-- Four sources, four different prime labels, and two output centers. -/
def seeds : Finset (ℕ × ℕ) := {(14,181),(46,149),(16,239),(44,211)}

def seedValue (q : ℕ) : ℕ :=
  if q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 23 ∨ q = 97 ∨ q = 127 then 1
  else if q = 149 then 103
  else if q = 181 ∨ q = 211 then 167
  else if q = 239 then 223
  else 0

def seed : Segment where
  length := 1
  block := Block.step seeds
  input₁ := 15
  input₂ := 45
  output₁ := 195
  output₂ := 255
  value := seedValue

private def special : Finset ℕ := {2,7,11,23,97,127,149,181,211,239}
private def offsets : Finset ℕ := {14,16,44,46,194,196,254,256}

/-- Outside ten explicit primes all residues are zero and each offset
divides a power of the product of the first six exceptions. -/
private theorem seed_support {q a : ℕ} (ha : a ∈ offsets) (hq : q.Prime)
    (hd : q ∣ seedValue q + a) : q ∈ special := by
  by_contra h
  simp only [special, Finset.mem_insert, Finset.mem_singleton] at h
  have hz : seedValue q = 0 := by
    unfold seedValue
    split_ifs <;> omega
  rw [hz,zero_add] at hd
  have hm : ∀ t ∈ offsets, t ∣ (2*7*11*23*97*127)^8 := by decide
  have ht := hq.dvd_of_dvd_pow (hd.trans (hm a ha))
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 97),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 127)] at ht
  omega

set_option maxRecDepth 8192 in
private theorem seed_small :
    ∀ e ∈ seeds, e.2.Prime ∧ 3 ≤ e.2 ∧ e.2 ≤ 239 ∧ e.2 ∣ seedValue e.2 + e.1 ∧
      ∀ q ∈ Finset.range e.2, q.Prime → ¬ q ∣ seedValue q + e.1 := by
  have checked : ∀ e ∈ seeds, e.2.Prime ∧ 3 ≤ e.2 ∧ e.2 ≤ 239 ∧ e.2 ∣ seedValue e.2 + e.1 ∧
      e.1 ∈ offsets ∧ ∀ q ∈ special, q < e.2 → ¬ q ∣ seedValue q + e.1 := by decide
  intro e he
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := checked e he
  exact ⟨h1,h2,h3,h4,fun q hq hp hd =>
    h6 q (seed_support h5 hp hd) (Finset.mem_range.mp hq) hd⟩

private theorem seed_end {a q : ℕ} (ha : a ∈ pair 195 255) (hq : q.Prime) :
    ¬ q ∣ seedValue q + a := by
  have checked : ∀ t ∈ pair 195 255,
      t ∈ offsets ∧ ∀ p ∈ special, ¬ p ∣ seedValue p + t := by decide
  exact fun hd => (checked a ha).2 q (seed_support (checked a ha).1 hq hd) hd

private theorem seed_high {z : ℕ} (hz : 239 ≤ z) : seed.high z = ∅ := by
  ext e
  simp only [Segment.high, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨he, ht⟩
  exact (Nat.not_le.mpr ht) (le_trans (seed_small e he).2.2.1 hz)

private theorem seed_used {q z : ℕ} (hz : 239 ≤ z) (h : q ∈ seed.used z) : q.Prime := by
  rcases Segment.mem_used h with h | h
  · exact h.1
  · simp [Segment.labels, seed_high hz] at h

theorem seed_fits {k b : ℕ} (hk : 1 ≤ k) (hz : 239 ≤ cut b k) : seed.Fits b k := by
  have hbound : 256 ≤ 100 * (scale k)^2 := by
    have ht : 2 ^ 4 ≤ scale k :=
      Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ 4 * k)
    exact le_trans (show 256 ≤ 100 * (2^4)^2 by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  have hshape : ∀ j : Fin (seed.length+1), ∀ a ∈ seed.block.layers j,
      0 < a ∧ a % 2 = 0 ∧ a ≤ 256 := by decide
  have hend : seed.block.last = pair 195 255 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hend, Block.closed_step seeds, ?_, ?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · intro j a ha
    have h := hshape j a ha
    exact ⟨h.1,h.2.1,le_trans h.2.2 hbound⟩
  · intro e he
    obtain ⟨hp,h3,hl,hd,ht⟩ := seed_small e he
    exact ⟨hp,h3,hd,Or.inl (le_trans hl hz),fun q hq hs => ht q hq (seed_used hz hs)⟩
  · have hsize : ∀ e ∈ seeds, 0 < e.1 ∧ e.1 % 2 = 0 ∧ e.1 ≤ 256 := by decide
    intro e he
    have h := hsize e he
    exact ⟨h.1,h.2.1,le_trans h.2.2 hbound⟩
  · rw [hend]
    intro a ha q hq
    exact seed_end ha (seed_used hz hq)
  · simp [Segment.labels, seed_high hz]
  · rw [Segment.protect, seed_high hz, Finset.image_empty, Finset.empty_union, hend]
    have hc : (pair 195 255).card = 4 := by decide
    have hm : 1 ≤ copies k := Nat.one_le_pow k 2 (by decide)
    omega

end GN06.Segments
