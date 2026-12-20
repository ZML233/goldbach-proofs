import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Amplification
import Mathlib.Data.Finset.Card

/-!
A deterministic implementation of one template extension.
A layout lists the new primes and their residues. Old copies need only
the old congruences and the sparse exclusions on their protected sets.
The inductive assembly counts links separately from copied templates.
-/

namespace GN06.Segments

open GN06.Obstruction

structure Layout where
  value : ℕ → ℕ
  primes : Finset ℕ
  start₁ : ℕ
  start₂ : ℕ
  stop₁ : ℕ
  stop₂ : ℕ

namespace Layout

def bound (k : ℕ) := 100 * (scale k)^2
def position (k a : ℕ) : Prop := 0 < a ∧ a % 2 = 0 ∧ a ≤ bound k

def included (P : Layout) (b K q : ℕ) : Prop := q.Prime ∧ (q ≤ cut b K ∨ q ∈ P.primes)

def Valid (P : Layout) (b k K : ℕ) : Prop :=
  cut b k ≤ 2 * scale k ∧ 2 * scale k ≤ cut b K ∧
  1 < P.start₁ ∧ P.start₁ + 2 < P.start₂ ∧ P.start₂ + 3 < P.stop₁ ∧
  P.stop₁ + 2 < P.stop₂ ∧
  (∀ c ∈ ({P.start₁,P.start₂,P.stop₁,P.stop₂} : Finset ℕ), 15 ∣ c ∧ c % 2 = 1) ∧
  P.value 2 % 2 = 1 ∧ P.value 3 % 3 = 0 ∧ P.value 5 % 5 = 0 ∧
  b * P.primes.card ≤ 100 * copies K ∧
  (∀ p ∈ P.primes, p.Prime ∧ 3 ≤ p ∧ cut b K < p ∧ scale K < 2*p ∧ p ≤ 2 * scale K) ∧
  (∀ a ∈ pair P.stop₁ P.stop₂, ∀ q, P.included b K q → ¬ q ∣ P.value q + a)

def Aligned (P : Layout) (S : Segment) (b k K t : ℕ) : Prop :=
  t % 2 = 0 ∧ t + bound k ≤ bound K ∧
  (∀ q ∈ S.used (cut b k), (P.value q + t) % q = S.value q % q) ∧
  (∀ a ∈ S.protect (cut b k), ∀ q, q.Prime → q ≤ 2 * scale k →
    q ∉ S.used (cut b k) → ¬ q ∣ P.value q + (t+a))

def GoodEdge (P : Layout) (b K a p : ℕ) : Prop :=
  position K a ∧ p.Prime ∧ 3 ≤ p ∧ p ∣ P.value p + a ∧
  (p ≤ cut b K ∨ p ∈ P.primes) ∧
  ∀ q < p, P.included b K q → ¬ q ∣ P.value q + a

def Link (P : Layout) (b K a p : ℕ) : Prop :=
  position K a ∧ p ∈ P.primes ∧ p ∣ P.value p + a ∧
  (∀ q ≤ cut b K, q.Prime → ¬ q ∣ P.value q + a) ∧
  (∀ q ∈ P.primes, q ≠ p → ¬ q ∣ P.value q + a) ∧
  position K (a+(p-1)) ∧ position K (a+(p+1))

variable {S : Segment} {P : Layout} {b k K t a p q n m j : ℕ}
variable {B : Block n} {C : Block m}

theorem Aligned.position (h : P.Aligned S b k K t) (ha : position k a) :
    position K (t+a) := by
  obtain ⟨ht,hb,_⟩ := h
  unfold Layout.position at ha ⊢
  omega

theorem Aligned.edge (h : P.Aligned S b k K t) (hv : P.Valid b k K)
    (hs : S.Fits b k) (he : (a,p) ∈ S.block.edges) :
    P.GoodEdge b K (t+a) p ∧ p ≤ cut b K := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hedges,hsize,_⟩ := hs
  obtain ⟨hp,h3,hpa,hl,hmin⟩ : S.source b k a p := hedges (a,p) he
  have hcap : p ≤ 2 * scale k := hl.elim (fun hle => le_trans hle hv.1) (fun hle => hle.2)
  have hlow := le_trans hcap hv.2.1
  have hmem : p ∈ S.used (cut b k) := by
    by_cases hle : p ≤ cut b k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a,p), Finset.mem_filter.mpr ⟨he,Nat.lt_of_not_ge hle⟩, rfl⟩)
  have tr (q : ℕ) (hq : q ∈ S.used (cut b k)) :
      q ∣ P.value q + (t+a) ↔ q ∣ S.value q + a := by
    rw [← Nat.add_assoc]
    exact Centers.dvd_of_residue (Nat.add_mod_eq_add_mod_right a (h.2.2.1 q hq)) (dvd_refl q)
  refine ⟨⟨h.position (hsize (a,p) he),hp,h3,(tr p hmem).mpr hpa,Or.inl hlow,?_⟩,hlow⟩
  intro q hq hi
  by_cases hm : q ∈ S.used (cut b k)
  · exact fun hd => hmin q (Finset.mem_range.mpr hq) hm ((tr q hm).mp hd)
  have hbig : cut b k < p := by
    by_contra hle
    exact hm (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hi.1⟩))
  have ha : a ∈ S.protect (cut b k) :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,p),Finset.mem_filter.mpr ⟨he,hbig⟩,rfl⟩)
  exact h.2.2.2 a ha q hi.1 (le_trans hq.le hcap) hm

theorem Link.good (h : P.Link b K a p) (hv : P.Valid b k K) :
    P.GoodEdge b K a p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hv
  obtain ⟨ha,hp,hd,hsmall,hlarge,_⟩ := h
  obtain ⟨hprime,h3,_⟩ := hh p hp
  refine ⟨ha,hprime,h3,hd,Or.inr hp,?_⟩
  intro q hq hi
  exact hi.2.elim (fun hl => hsmall q hl hi.1) (fun hl => hlarge q hl hq.ne)

/-- One copy-stage contains the two translated copies. One link-stage
contains at most eight outgoing labels. Composition only needs all
outputs to be included in the following inputs. -/
inductive Built (P : Layout) (S : Segment) (b k K : ℕ) :
    {n : ℕ} → Block n → ℕ → ℕ → Prop where
  | row {t u : ℕ} (ht : P.Aligned S b k K t) (hu : P.Aligned S b k K u) :
      Built P S b k K ((S.block.shift t).parallel (S.block.shift u)) 1 0
  | link {E : Finset (ℕ × ℕ)} (hcard : E.card ≤ 8)
      (he : ∀ e ∈ E, P.Link b K e.1 e.2) :
      Built P S b k K (Block.step E) 0 1
  | join {d n i j r s : ℕ} {A : Block d} {B : Block n}
      (hx : Built P S b k K A i j) (hy : Built P S b k K B r s)
      (hjoin : A.last ⊆ B.first) :
      Built P S b k K (A.chain B) (i+r) (j+s)

def top (b K : ℕ) (B : Block n) := B.edges.filter (fun e => cut b K < e.2)

def Sound (P : Layout) (S : Segment) (b K : ℕ) (B : Block n) (i j : ℕ) : Prop :=
  n = i * S.length + j ∧ B.Closed ∧
  (∀ d a, a ∈ B.layer d → position K a) ∧
  B.Fits (P.GoodEdge b K) ∧ (top b K B).card ≤ 8 * j

theorem Aligned.sound (h : P.Aligned S b k K t) (hv : P.Valid b k K)
    (hs : S.Fits b k) : P.Sound S b K (S.block.shift t) 1 0 := by
  have hs' := hs
  obtain ⟨_,_,_,_,_,_,_,_,hc,hlayers,_⟩ := hs'
  refine ⟨by simp, hc.shift _, ?_, Block.fits_shift.mpr ?_, ?_⟩
  · intro d a ha
    rw [Block.layer_shift] at ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    apply h.position
    unfold Block.layer at hx
    split at hx
    · exact hlayers _ _ hx
    · simp at hx
  · rintro ⟨a,p⟩ he
    exact (h.edge hv hs he).1
  · have hnone : top b K (S.block.shift t) = ∅ := by
      ext e
      simp only [top, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he,hbig⟩
      obtain ⟨⟨a,p⟩,ha,rfl⟩ := Finset.mem_image.mp he
      exact Nat.not_le.mpr hbig (h.edge hv hs ha).2
    simp [hnone]

private theorem split_union {u v : Finset (ℕ × ℕ)} (B : Block n)
    (h : B.edges = u ∪ v) (b K : ℕ) :
    top b K B = (u.filter (fun e => cut b K < e.2)) ∪
      (v.filter (fun e => cut b K < e.2)) := by
  rw [top, h, Finset.filter_union]

theorem Sound.parallel (ha : P.Sound S b K B 1 0) (hc : P.Sound S b K C 1 0)
    (heq : m = n) :
    P.Sound S b K (B.parallel (heq ▸ C)) 1 0 := by
  subst m
  refine ⟨ha.1, ha.2.1.parallel hc.2.1, ?_, Block.fits_parallel.mpr
    ⟨ha.2.2.2.1,hc.2.2.2.1⟩, ?_⟩
  · intro d a hm
    rw [Block.layer_parallel,Finset.mem_union] at hm
    exact hm.elim (ha.2.2.1 d a) (hc.2.2.1 d a)
  · have hud : top b K (B.parallel C) = top b K B ∪ top b K C :=
      split_union _ (show (B.parallel C).edges = B.edges ∪ C.edges from rfl) _ _
    rw [hud]
    exact le_trans (Finset.card_union_le ..) (by
      have := ha.2.2.2.2
      have := hc.2.2.2.2
      omega)

theorem Sound.chain {i j r s : ℕ}
    (ha : P.Sound S b K B i j) (hc : P.Sound S b K C r s)
    (hj : B.last ⊆ C.first) : P.Sound S b K (B.chain C) (i+r) (j+s) := by
  refine ⟨?_, ha.2.1.chain hc.2.1 hj, ?_, Block.fits_chain.mpr
    ⟨ha.2.2.2.1,hc.2.2.2.1⟩, ?_⟩
  · rw [Nat.add_mul]
    have := ha.1
    have := hc.1
    omega
  · intro d a hm
    by_cases hd : d < n
    · rw [Block.layer_chain_left hd] at hm
      exact ha.2.2.1 d a hm
    by_cases he : d ≤ n+m
    · rw [Block.layer_chain_right (le_of_not_gt hd) he] at hm
      exact hc.2.2.1 _ a hm
    simp [Block.layer, he] at hm
  · have hud : top b K (B.chain C) = top b K B ∪ top b K C :=
      split_union _ (show (B.chain C).edges = B.edges ∪ C.edges from rfl) _ _
    rw [hud]
    exact le_trans (Finset.card_union_le ..) (by
      have := ha.2.2.2.2
      have := hc.2.2.2.2
      omega)

theorem Sound.link {E : Finset (ℕ × ℕ)} (hv : P.Valid b k K) (hcard : E.card ≤ 8)
    (he : ∀ e ∈ E, P.Link b K e.1 e.2) : P.Sound S b K (Block.step E) 0 1 := by
  refine ⟨by simp, Block.closed_step _, ?_, fun e h => (he e h).good hv, ?_⟩
  · intro d a hm
    by_cases hd : d = 0
    · subst d
      change a ∈ (Block.step E).first at hm
      rw [Block.first_step] at hm
      obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp hm
      exact (he e h).1
    by_cases h1 : d = 1
    · subst d
      change a ∈ (Block.step E).last at hm
      rw [Block.last_step, Finset.mem_union] at hm
      rcases hm with h | h
      · obtain ⟨e,hh,rfl⟩ := Finset.mem_image.mp h
        exact (he e hh).2.2.2.2.2.1
      · obtain ⟨e,hh,rfl⟩ := Finset.mem_image.mp h
        exact (he e hh).2.2.2.2.2.2
    simp [Block.layer, show ¬d ≤ 1 by omega] at hm
  · exact le_trans (Finset.card_filter_le _ _) hcard

theorem Built.sound {i j : ℕ} (hg : P.Built S b k K B i j)
    (hv : P.Valid b k K) (hs : S.Fits b k) : P.Sound S b K B i j := by
  induction hg with
  | row ht hu => exact (ht.sound hv hs).parallel (hu.sound hv hs) rfl
  | link hcard he => exact Sound.link hv hcard he
  | join _ _ hj ih1 ih2 => exact ih1.chain ih2 hj

def result (P : Layout) (B : Block n) : Segment where
  length := n
  block := B
  input₁ := P.start₁
  input₂ := P.start₂
  output₁ := P.stop₁
  output₂ := P.stop₂
  value := P.value

theorem Sound.labels {i j : ℕ} (h : P.Sound S b K B i j) :
    (P.result B).labels (cut b K) ⊆ P.primes := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hx,ht⟩ := Finset.mem_filter.mp he
  exact ((h.2.2.2.1 e hx).2.2.2.2.1).resolve_left (Nat.not_le.mpr ht)

theorem Sound.used {i j : ℕ} (h : P.Sound S b K B i j) (hv : P.Valid b k K)
    (hq : q ∈ (P.result B).used (cut b K)) : P.included b K q := by
  rcases Segment.mem_used hq with hq | hq
  · exact ⟨hq.1,Or.inl hq.2⟩
  have hmem := h.labels hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hv
  exact ⟨(hh q hmem).1, Or.inr hmem⟩

theorem Sound.source {i j : ℕ} (h : P.Sound S b K B i j) (hv : P.Valid b k K) :
    B.Fits ((P.result B).source b K) := by
  have hu {q : ℕ} (hq : q ∈ (P.result B).used (cut b K)) := h.used hv hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hv
  rintro ⟨a,p⟩ he
  obtain ⟨_,hpp,h3,hd,hc,hq⟩ : P.GoodEdge b K a p := h.2.2.2.1 (a,p) he
  refine ⟨hpp,h3,hd,?_,fun q ht hu' => hq q (Finset.mem_range.mp ht) (hu hu')⟩
  exact hc.imp_right fun hm => (hh p hm).2.2.2

theorem Sound.protect {i j : ℕ} (h : P.Sound S b K B i j)
    (hz : B.last = pair P.stop₁ P.stop₂) :
    ((P.result B).protect (cut b K)).card ≤ 8*j+4 := by
  have hc : B.last.card ≤ 4 := by
    rw [hz, pair]
    exact le_trans (Finset.card_insert_le ..) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le ..) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le ..) (Nat.succ_le_succ
          (Finset.card_singleton _).le)))))
  exact le_trans (Finset.card_union_le ..)
    (Nat.add_le_add (le_trans Finset.card_image_le h.2.2.2.2) hc)

theorem Built.result_fits {i : ℕ} (h : P.Built S b k K B i (2 * copies K))
    (hv : P.Valid b k K) (hs : S.Fits b k)
    (hf : B.first = pair P.start₁ P.start₂) (hz : B.last = pair P.stop₁ P.stop₂) :
    (P.result B).Fits b K := by
  have hm := h.sound hv hs
  have he := hm.source hv
  have hinc {q : ℕ} (hq : q ∈ (P.result B).used (cut b K)) := hm.used hv hq
  obtain ⟨_,_,h1,h2,h3,h4,h5,hv2,hv3,hv5,hp,_,hend⟩ := hv
  have hpos : 1 ≤ copies K := Nat.one_le_pow K 2 (by decide)
  refine ⟨?_,h1,h2,h3,h4,h5,hf,hz,hm.2.1,?_,he,?_,?_,hv2,hv3,hv5,?_,?_⟩
  · change 1 ≤ n
    have := hm.1
    omega
  · intro d a ha
    apply hm.2.2.1 d.val a
    simp only [Block.layer, show d.val ≤ n from Nat.le_of_lt_succ d.isLt, dite_true]
    exact ha
  · intro e hx
    exact (hm.2.2.2.1 e hx).1
  · intro a ha q hq
    change a ∈ B.last at ha
    rw [hz] at ha
    exact hend a ha q (hinc hq)
  · exact le_trans (Nat.mul_le_mul_left b (Finset.card_le_card hm.labels)) hp
  · exact le_trans (hm.protect hz) (by omega)

/-- Only the finite layout and its row count remain to produce a Packed step. -/
theorem Built.packed {G : ℕ}
    (h : P.Built S b k (advance k) B ((b+1)*G) (2 * copies (advance k)))
    (hv : P.Valid b k (advance k)) (hs : S.Fits b k)
    (hf : B.first = pair P.start₁ P.start₂) (hz : B.last = pair P.stop₁ P.stop₂)
    (hcount : copies (advance k) ≤ 2 * ((b+1)*G)) :
    Packed b k G S (P.result B) :=
  ⟨hcount, (h.sound hv hs).1, h.result_fits hv hs hf hz⟩

/-- This is a one-scale packing and prime selection obligation. No paths
or shortest-distance tests appear in its statement. -/
def Assemble (b k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (P : Layout) (G n : ℕ) (B : Block n),
      P.Valid b k (advance k) ∧
      P.Built S b k (advance k) B ((b+1)*G) (2 * copies (advance k)) ∧
      B.first = pair P.start₁ P.start₂ ∧ B.last = pair P.stop₁ P.stop₂ ∧
      copies (advance k) ≤ 2 * ((b+1)*G)

theorem Assemble.extension {k₀ : ℕ} (h : Assemble b k₀) : Extension b k₀ := by
  intro k hk S hs
  obtain ⟨P,G,n,B,hv,ha,hf,hz,hcount⟩ := h k hk S hs
  exact ⟨G, P.result B, ha.packed hv hs hf hz hcount⟩

theorem refute_of_assembly {k₀ D : ℕ} (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (ha : Assemble b k₀) (ht : Terminal b k₀ D) : ¬ Frozen :=
  refute_of_extension_terminal hk hz ha.extension ht

end Layout
end GN06.Segments
