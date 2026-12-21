import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDetectorDyadicCover

/- A finite-scale transfer for the residue supports of Section 2 of OpenAI,
   The additive indecomposability of the primes (2026). We use the public
   OAI.Ostmann definitions of the two tails, support and density mask. -/

namespace E432
open OAI.Ostmann

private lemma rn_bound {A B : Set ℕ} (h : Candidate A B) (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧ ∀ p ≤ m, Nat.Prime p →
      ∀ s ∈ sums A B, p ∣ s → s ≤ M := by
  let F (p : ℕ) := {s | s ∈ sums A B ∧ p ∣ s}
  have hs (p : ℕ) (hp : p ∈ Nat.primesLE m) : (F p).Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    by_contra hne
    have hc := h.cop s hs.1 t ht.1 hne
    have hd := Nat.dvd_gcd hs.2 ht.2
    rw [hc.gcd_eq_one] at hd
    exact (Nat.mem_primesLE.mp hp).2.not_dvd_one hd
  obtain ⟨k,hk⟩ := ((Nat.primesLE m).finite_toSet.biUnion hs).bddAbove
  refine ⟨max m k, le_max_left _ _, ?_⟩
  intro p hpm hp s hmem hd
  apply le_trans _ (le_max_right _ _)
  apply hk
  exact Set.mem_iUnion₂.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hpm,hp⟩, hmem,hd⟩

private lemma rn_thin {A B : Set ℕ} (h : Candidate A B) (M : ℕ) :
    ∃ U V : Set ℕ, U.Infinite ∧ V.Infinite ∧ U ⊆ A ∧ V ⊆ B ∧
      (∀ a ∈ A, a ≤ M → a ∈ U) ∧ (∀ b ∈ V, M < b) ∧
      ∀ a ∈ U, ∀ b ∈ V, ∀ p : ℕ, p.Prime → p ≤ a → p ≤ b → ¬ p ∣ a+b := by
  choose z hz bad using rn_bound h
  choose f hf hfz using fun n => h.left.exists_gt (z n)
  choose g hg hgz using fun n => h.right.exists_gt (z n)
  have fl (n : ℕ) : n < f n := (hz n).trans_lt (hfz n)
  have gl (n : ℕ) : n < g n := (hz n).trans_lt (hgz n)
  let x : ℕ → ℕ := Nat.rec M (fun _ r => g (f r))
  have xzero : x 0 = M := rfl
  have xstep (n : ℕ) : x (n+1) = g (f (x n)) := rfl
  have fx (n : ℕ) : f (x n) < x (n+1) := gl (f (x n))
  have hmono : StrictMono x := strictMono_nat_of_lt_succ (fun n => (fl (x n)).trans (fx n))
  have hfm : StrictMono (fun k => f (x k)) := by
    intro i j hij
    exact ((fx i).trans_le (hmono.monotone (Nat.succ_le_of_lt hij))).trans (fl (x j))
  let U := (A ∩ Set.Iic M) ∪ Set.range (fun k => f (x k))
  let V := Set.range (fun k => x (k+1))
  refine ⟨U,V, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.infinite_range_of_injective hfm.injective).mono Set.subset_union_right
  · exact Set.infinite_range_of_injective (fun i j hij =>
      Nat.succ.inj (hmono.injective hij))
  · rintro a (⟨ha,_⟩ | ⟨i,rfl⟩)
    · exact ha
    · exact hf _
  · rintro b ⟨j,rfl⟩
    change x (j+1) ∈ B
    rw [xstep]
    exact hg _
  · intro a ha ham
    exact Or.inl ⟨ha,ham⟩
  · rintro b ⟨j,rfl⟩
    exact xzero ▸ hmono (Nat.succ_pos j)
  · rintro a ha b ⟨j,rfl⟩ p hp hpa hpb hd
    have haA : a ∈ A := by
      rcases ha with ha | ⟨i,rfl⟩
      · exact ha.1
      · exact hf _
    have hbB : x (j+1) ∈ B := hg _
    have hsum : a + x (j+1) ∈ sums A B := ⟨a, haA, x (j+1), hbB, rfl⟩
    have split : a ≤ f (x j) ∨ ∃ i, a = f (x i) ∧ x (j+1) ≤ x i := by
      rcases ha with ha | ⟨i,rfl⟩
      · have hM : M ≤ x j := xzero ▸ hmono.monotone (Nat.zero_le j)
        exact Or.inl ((show a ≤ M from ha.2).trans (hM.trans (fl _).le))
      · rcases le_or_gt i j with hij | hij
        · exact Or.inl (hfm.monotone hij)
        · exact Or.inr ⟨i, rfl, hmono.monotone hij⟩
    rcases split with hsmall | ⟨i,hai,hprev⟩
    · have hbad := bad _ p (hpa.trans hsmall) hp _ hsum hd
      have hbig : z (f (x j)) < x (j+1) := hgz _
      omega
    · have hbad := bad _ p (hpb.trans hprev) hp _ hsum hd
      have hbig := hfz (x i)
      omega

private lemma rn_representatives (A : Set ℕ) (P : Finset ℕ) :
    ∃ M : ℕ, ∀ p ∈ P, ∀ r ∈ tailSupport A 0 p,
      ∃ a ∈ A, p < a ∧ a ≤ M ∧ (a : ZMod p) = r := by
  classical
  let I := Σ p : P, ↥(tailSupport A 0 p.val)
  have hh (i : I) : ∃ a ∈ A, i.1.val < a ∧ (a : ZMod i.1.val) = i.2.val := by
    obtain ⟨a, ha, hr⟩ := (Finset.mem_filter.mp i.2.property).2
    exact ⟨a, ha.1, by simpa using ha.2, hr⟩
  choose f hf hf₁ hf₂ using hh
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨M, ?_⟩
  intro p hp r hr
  let i : I := ⟨⟨p,hp⟩,⟨r,hr⟩⟩
  exact ⟨f i,hf i,hf₁ i,hM (Set.mem_range_self i),hf₂ i⟩

private lemma rn_support {A U : Set ℕ} {hi M Δ p : ℕ} (hh : hi < Δ) (hd : p ∣ Δ)
    (hUA : U ⊆ A) (hiU : ∀ a ∈ A, a ≤ M → a ∈ U)
    (hrep : ∀ r ∈ tailSupport A 0 p, ∃ a ∈ A, p < a ∧ a ≤ M ∧ (a : ZMod p) = r) :
    tailSupport A 0 p = tailSupport ((A ∩ Set.Iic hi) ∪ (fun a => a+Δ) '' U) Δ p := by
  classical
  have hzero : (Δ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  ext r
  constructor
  · intro hr
    obtain ⟨a,ha,hpa,ham,har⟩ := hrep r hr
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, ?_⟩
    exact ⟨a+Δ, ⟨Or.inr ⟨a, hiU a ha ham, rfl⟩, by omega⟩,
      by simpa only [Nat.cast_add, hzero, add_zero] using har⟩
  · intro hr
    obtain ⟨hr, b, ⟨hb,hpb⟩, hbr⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    rcases hb with hb | ⟨a,ha,rfl⟩
    · have : b ≤ hi := hb.2
      omega
    · change Δ + p < a + Δ at hpb
      refine ⟨a, ⟨hUA ha, by omega⟩, ?_⟩
      change ((a + Δ : ℕ) : ZMod p) = r at hbr
      simpa only [Nat.cast_add, hzero, add_zero] using hbr

private lemma rn_disjoint {A B U V : Set ℕ} {hi Δ p : ℕ}
    (hh : hi < Δ) (hp : Nat.Prime p)
    (hUV : ∀ a ∈ U, ∀ b ∈ V, ∀ q : ℕ, q.Prime → q ≤ a → q ≤ b → ¬ q ∣ a+b) :
    Disjoint (tailResidues ((A ∩ Set.Iic hi) ∪ (fun a => a+Δ) '' U) Δ p)
      (negTailResidues ((B ∩ Set.Iic hi) ∪ (fun b => b-Δ) '' V) Δ p) := by
  apply Set.disjoint_left.mpr
  rintro r ⟨a,⟨ha,hpa⟩,har⟩ ⟨b,⟨hb,hpb⟩,hbr⟩
  rcases ha with ha | ⟨x,hx,rfl⟩
  · have : a ≤ hi := ha.2
    omega
  rcases hb with hb | ⟨y,hy,rfl⟩
  · have : b ≤ hi := hb.2
    omega
  change Δ+p < x+Δ at hpa
  change Δ+p < y-Δ at hpb
  change ((x+Δ : ℕ) : ZMod p) = r at har
  change -((y-Δ : ℕ) : ZMod p) = r at hbr
  apply hUV x hx y hy p hp (by omega) (by omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [show x+y=x+Δ+(y-Δ) by omega, Nat.cast_add, har, ← hbr, neg_add_cancel]

theorem finite_surrogate {A B : Set ℕ} (h : Candidate A B) (hi : ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∃ (A' B' : Set ℕ) (N' : ℕ), A'.Infinite ∧ B'.Infinite ∧
      (∀ p : ℕ, p.Prime → Disjoint (tailResidues A' N' p) (negTailResidues B' N' p)) ∧
      (∀ p ∈ P, tailDensityMask A 0 p = tailDensityMask A' N' p) ∧
      (∀ p ∈ P, tailSupport A 0 p = tailSupport A' N' p) ∧
      (∀ n ≤ hi, n ∈ A ↔ n ∈ A') ∧ (∀ n ≤ hi, n ∈ B ↔ n ∈ B') := by
  let Δ := (hi+1) * ∏ p ∈ P, p
  have hh : hi < Δ :=
    Nat.le_mul_of_pos_right (hi+1) (Finset.prod_pos (fun p hmem => (hp p hmem).pos))
  have hd (p : ℕ) (hmem : p ∈ P) : p ∣ Δ :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => r) hmem) _
  obtain ⟨M,hM⟩ := rn_representatives A P
  obtain ⟨U,V,hU,hV,hUA,_,hiU,hiV,hUV⟩ := rn_thin h (max M (2*Δ))
  let A' := (A ∩ Set.Iic hi) ∪ (fun a => a+Δ) '' U
  let B' := (B ∩ Set.Iic hi) ∪ (fun b => b-Δ) '' V
  have hsup (p : ℕ) (hmem : p ∈ P) : tailSupport A 0 p = tailSupport A' Δ p :=
    rn_support hh (hd p hmem) hUA (fun a ha ham => hiU a ha (le_max_of_le_left ham)) (hM p hmem)
  refine ⟨A',B',Δ,?_,?_,fun _ hp' => rn_disjoint hh hp' hUV,?_,hsup,?_,?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨a,ha,hn⟩ := hU.exists_gt n
    exact ⟨a+Δ,Or.inr ⟨a,ha,rfl⟩, by omega⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨b,hb,hn⟩ := hV.exists_gt (n+Δ)
    exact ⟨b-Δ,Or.inr ⟨b,hb,rfl⟩, by omega⟩
  · intro p hmem
    unfold tailDensityMask
    rw [hsup p hmem]
  · intro n hn
    refine ⟨fun ha => Or.inl ⟨ha,hn⟩, ?_⟩
    rintro (ha | ⟨a,_,he⟩)
    · exact ha.1
    · change a + Δ = n at he
      omega
  · intro n hn
    refine ⟨fun hb => Or.inl ⟨hb,hn⟩, ?_⟩
    rintro (hb | ⟨b,hb,he⟩)
    · exact hb.1
    · change b - Δ = n at he
      have := hiV b hb
      omega

end E432
