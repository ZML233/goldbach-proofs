import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridScale
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.RenderStep

/-!
Select a separated batch from a common fine box and a simultaneous
choice of all low residues. Optional restrictions on the same vector
can be imposed before the grid choice. Supplying ordinary joints for
the resulting columns suffices for the full one-scale input.
-/

namespace GN06.Translate.Grid
open Finset GN06.Segments GN06.GridBatch GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.GridClash GN06.Intersections GN06.Translate.Bounds GN06.Translate.Supply
open GN06.GridStep GN06.GridBounds
open scoped Classical
noncomputable section

variable {S : Segment} {s j k M δ i v : ℕ} {B : AnchorBox s}
  {C : B.ChainFor S} {T : B.Cell C} {base x : Anchor s}

section
/-- A fixed multiple of M immediately to the left of the desired offset.
Integer division here is Euclidean, including for negative offsets. -/
def snap (M : ℕ) (c : ℤ) (i : ℕ) : ℤ := (M:ℤ) * (((i:ℤ)-c) / M)

theorem shift_dvd (M : ℕ) (c : ℤ) (i v : ℕ) :
    (M:ℤ) ∣ shift M (snap M c i) v :=
  dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem shifted_near {N W : ℕ} (hm : 0 < M) (hn : M*N ≤ W)
    (c : ℤ) (i : ℕ) (hv : v < N) :
    (shift M (snap M c i) v + c - i).natAbs ≤ W := by
  have he := Int.emod_add_mul_ediv ((i:ℤ)-c) M
  have hpos : (0:ℤ) < M := by exact_mod_cast hm
  have hl := Int.emod_nonneg ((i:ℤ)-c) hpos.ne'
  have hu := Int.emod_lt_of_pos ((i:ℤ)-c) hpos
  have h1 : M ≤ W := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < N)) hn
  have h2 : (M:ℤ)*v ≤ W := by exact_mod_cast (Nat.mul_le_mul_left M hv.le).trans hn
  have h3 : (0:ℤ) ≤ (M:ℤ)*v := by positivity
  unfold shift snap
  omega

theorem positions_card {G : GridStep.Grid S s} (hg : G.Good k) :
    (G.positions k).card ≤ copies k := by
  have h := hg.spaced (Subset.refl _)
  have hn : (words (bits s)).Nonempty := by
    apply card_pos.mp
    rw [card_words]
    positivity
  obtain ⟨ω,hω⟩ := hn
  rw [← card_range (copies k)]
  apply card_le_card_of_injOn (fun i => G.t k i ω)
  · intro i hi
    exact mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (h.inside i hi ω hω).2)
  · intro i hi j hj he
    by_contra hn
    have ha := h.apart i hi ω hω j hj ω hω (Or.inl hn)
    change G.t k i ω = G.t k j ω at he
    rw [he] at ha
    exact (Nat.not_lt.mpr (Nat.le_add_right _ _)) (or_self_iff.mp ha)

/-- Each position starts with precisely the same fine-cell point set,
and its translation runs through 2^(3*k) successive multiples of M. -/
def stock (T : B.Cell C) (base : Anchor s) (k : ℕ) : Stock ℕ s where
  pool := fun _ => T.points
  base := snap B.M (extendZero base 0)
  count := fun _ => 2^(3*k)

def Dense (B : AnchorBox s) (k : ℕ) :=
  2^(dimension s) * (4*B.R)^(2^bits s) ≤ 4 * 2^(k/8)

structure Room (B : AnchorBox s) (k : ℕ) : Prop where
  wide : 2^(3*k) ≤ B.fine
  narrow : GridBounds.Narrow B k
  dense : Dense B k

theorem Room.cell_card (h : Room B k) (T : B.Cell C) :
    B.fine^(dimension s) ≤ 2^(k/8) * T.points.card := by
  have hd := T.dense.trans (Nat.mul_le_mul_right T.points.card h.dense)
  rw [Nat.mul_assoc] at hd
  exact Nat.le_of_mul_le_mul_left hd (by decide)

theorem Room.near (h : Room B k) (C : B.ChainFor S) (hB : B.Ready S k)
    (base : Anchor s) (i : ℕ) (hv : v < 2^(3*k)) :
    (shift B.M (snap B.M (extendZero base 0) i) v + extendZero base 0 - i).natAbs ≤ scale k/2 :=
  shifted_near hB.m ((Nat.mul_le_mul_left B.M h.wide).trans (h.narrow.radius C)) _ _ hv

theorem Room.fixed (h : Room B (advance j)) (hs : S.Fits (2^s) j)
    (hj : 5 ≤ j) (hsj : s ≤ j) (hB : B.Ready S (advance j)) (hy : base ∈ T.points) :
    (stock T base (advance j)).Fixed ((B.grid C base).positions (advance j))
      C B.fine (4 * copies (advance j)) (scale (advance j)/2+1) j := by
  refine ⟨fun _ _ => le_rfl, fun _ _ => ⟨T.base,T.inside⟩,fun _ _ => T.subset, ?_⟩
  intro i hi v hv x hx a ha u hu
  exact GridBounds.range_at_advance a hs hj hsj hB h.narrow hy hx hi le_rfl
    (h.near C hB base i (mem_range.mp hv)) ha hu

theorem Room.of_stride (hB : B.Ready S k) (hf : B.fine = 2^(3*k))
    (hl : strideMax B.Q B.M B.R (bits s) ≤ 2^(k/16)) : Room B k := by
  obtain ⟨hw,hn,hd⟩ := (GridScale.Control.of_ready hB hl).room hf
  exact ⟨hw,hn,hd⟩
end

section
/-- The selection retains a fixed proportion of available packing origins.
Every selected shift is realized by an explicit index in the same progression. -/
structure Picked (T : B.Cell C) (base : Anchor s) (j δ : ℕ) (U : Finset ℕ)
    (value : ℕ → ℕ) (I : Finset ℕ) (X : ℕ → Anchor s) (Y : ℕ → ℤ) : Prop where
  subset : I ⊆ (B.grid C base).positions (advance j)
  keep : (100*2^s-1)*((B.grid C base).positions (advance j)).card ≤ 100*2^s*I.card
  chosen : Chosen S s C.weights (4*copies (advance j)) (scale (advance j)/2+1)
    δ U I X Y
  member : ∀ i ∈ I, X i ∈ T.points
  step : ∀ i ∈ I, ∃ v < 2^(3*advance j),
    Y i = shift B.M (snap B.M (extendZero base 0) i) v
  near : ∀ i ∈ I, (Y i + extendZero base 0 - i).natAbs ≤ scale (advance j)/2
  screened : (B.grid C base).Screened j value I X Y

theorem index_size (hk : firstIndex (2^s) s ≤ j) : s ≤ j := by
  have h := (index_parts hk).2.1
  unfold beginAt Bounds.start at h
  have : s < 2^s := Nat.lt_two_pow_self
  omega

theorem Room.choose (h : Room B (advance j)) (hs : S.Fits (2^s) j)
    (hk : firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hm : ∀ p ≤ cut (2^s) j, p.Prime → p ∣ B.M) (prior : ℕ → ℕ)
    (reserve : Finset ℤ) (event : (ℕ → ℕ) → Prop)
    (hevent : Required (2^s) j B.M (charge s) prior reserve event)
    (U : Finset ℕ) (hu : ∀ u ∈ U, u ≤ (4*copies (advance j))*(scale (advance j)/2+1))
    (hU : U.card ≤ 4) (hd : δ ≤ 1000*(scale j)^2) :
    ∃ value, Protected (2^s) j B.M prior value reserve ∧ event value ∧
      ∃ I X Y, Picked T base j δ U value I X Y := by
  obtain ⟨h8,hk₀,ht₀,_⟩ := index_parts hk
  have hm₂ : 1 < B.M := Nat.le_of_dvd hB.m (hm 2
    ((by decide : 2 ≤ 239).trans (GridStep.Grid.cutoff_at_start hk₀).1) (by decide))
  have hg := hB.good (T := T) hy
  have hf := h.fixed hs (by omega) (index_size hk) hB hy
  have ht : (stock T base (advance j)).Thick ((B.grid C base).positions (advance j))
      B.fine (4*copies (advance j)) δ U.card j 8 :=
    thick_standard hk (positions_card hg) hU le_rfl hd h.wide (fun _ _ => h.cell_card T)
  have hh (e : GN06.Reuse.Edge) (_ : e ∈ (diagram S s).edges) (p : ℤ)
      (hp : High (2^s) (advance j) p.toNat) :
      p.toNat.Prime ∧ scale (advance j)/2+1 ≤ p.toNat :=
    ⟨hp.1, by have := hp.2.2.1; omega⟩
  obtain ⟨value,hv,hev,I,hi,hkeep,X,Y,hc,hlive⟩ :=
    choose_common hs (Nat.pow_pos (by decide)) (by decide : 0<8) hk₀ ht₀ hm prior
      reserve event hevent (Nat.succ_pos _) hB.primes hh (h.narrow.frame C hB hm₂) U hu hf ht
  have step (i : ℕ) (hx : i ∈ I) :
      ∃ v < 2^(3*advance j), Y i = shift B.M (snap B.M (extendZero base 0) i) v := by
    obtain ⟨v,hv',hs'⟩ := (hlive i hx).2.2.1
    exact ⟨v,mem_range.mp hv',hs'⟩
  refine ⟨value,hv,hev,I,X,Y,hi,hkeep,hc,fun i hx => (hlive i hx).1,step,?_,
    fun i hx => (hlive i hx).2.1,?_,fun i hx => (hlive i hx).2.2.2,?_⟩
  · intro i hx
    obtain ⟨v,hv',hs'⟩ := step i hx
    rw [hs']
    exact h.near C hB base i hv'
  · intro i hx
    obtain ⟨v,_,hs'⟩ := step i hx
    rw [hs']
    exact shift_dvd _ _ _ _
  · intro i hx ω hω u hu'
    obtain ⟨v,hv',hs'⟩ := step i hx
    rw [hs']
    exact hf.size i (hi hx) v (mem_range.mpr hv') (X i) (hlive i hx).1 ω hω u hu'
end

section
variable {prior value : ℕ → ℕ} {reserve : Finset ℤ} {ρ : ℤ}
  {U I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}

/-- The outstanding ordinary joints, with the same residues as the
selected grids. No internal placement or collision conditions occur here. -/
def Join (G : GridStep.Grid S s) (j : ℕ) (value : ℕ → ℕ)
    (I : Finset ℕ) (X : ℕ → Anchor s) (Y : ℕ → ℤ) : Prop :=
  ∃ P : Layout, P.value = value ∧ P.Low (2^s) (advance j) ∧
    ∃ (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ),
      (u 0 = P.start₁ ∧ v 0 = P.start₂) ∧
      (u (copies (advance j)) = P.stop₁ ∧ v (copies (advance j)) = P.stop₂) ∧
      GridStep.Grid.Seams P (2^s) (advance j) ((diagram S s).batch G.C.weights I X Y)
        (Row.collected S (renderRows S G.C.weights I (G.t (advance j)) X Y u v)
          C₀ (G.ordinary (advance j) I))
        (fresh I (G.t (advance j)) s (copies (advance j)) u v C₀)

theorem Picked.finish (h : Picked T base j δ U value I X Y) (hs : S.Fits (2^s) j)
    (hk : firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hr : GridStep.Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hp : Protected (2^s) j B.M prior value reserve)
    (hj : Join (B.grid C base) j value I X Y) :
    ∃ P r c, (B.grid C base).Filled j (advance j) P r c I X Y := by
  obtain ⟨P,rfl,hL,u,v,C₀,h0,hm,hseam⟩ := hj
  exact ⟨P,_,_,(hB.good (T := T) hy).render_screened hs (index_parts hk).2.1
    hB.subset hr hp h.subset h.keep h.chosen h.screened hL u v C₀ h0 hm hseam⟩

/-- A joint event may depend on the extracted chain, cell and base. It
is tested on the common residue vector before selecting the grid. -/
def CanJoin (T : B.Cell C) (base : Anchor s) (j δ : ℕ) (U : Finset ℕ)
    (value : ℕ → ℕ) : Prop :=
  ∀ I X Y, Picked T base j δ U value I X Y → Join (B.grid C base) j value I X Y

theorem Room.complete (h : Room B (advance j)) (hs : S.Fits (2^s) j)
    (hk : firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j))
    (hr : GridStep.Grid.ColumnResidues S s j B.M prior ρ B.c)
    (supply : ∀ (C : B.ChainFor S) (T : B.Cell C),
      ∃ base ∈ T.points, ∃ (δ : ℕ) (U : Finset ℕ) (reserve : Finset ℤ)
        (event : (ℕ → ℕ) → Prop),
        δ ≤ 1000*(scale j)^2 ∧ U.card ≤ 4 ∧
        (∀ u ∈ U, u ≤ (4*copies (advance j))*(scale (advance j)/2+1)) ∧
        Required (2^s) j B.M (charge s) prior reserve event ∧
        ∀ value, Protected (2^s) j B.M prior value reserve → event value →
          CanJoin T base j δ U value) :
    B.Complete S j (advance j) := by
  intro C T
  obtain ⟨base,hy,δ,U,reserve,event,hd,hU,hu,hevent,hjoin⟩ := supply C T
  obtain ⟨value,hp,he,I,X,Y,hpick⟩ :=
    h.choose hs hk hB hy hr.small_dvd prior reserve event hevent U hu hU hd
  obtain ⟨P,r,c,hf⟩ := hpick.finish hs hk hB hy hr hp (hjoin value hp he I X Y hpick)
  exact ⟨base,hy,P,r,c,I,X,Y,hpick.member,hf⟩
end

section
/-- A conditional estimate after reserving the endpoints also suffices.
One may lose half the already admissible vectors without any independence
assumption between the two conditions. -/
theorem required_conditional {b g : ℕ} (hb : 0 < b) (hg : 2 ≤ g)
    (hk : beginAt b g ≤ j) (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M)
    (prior : ℕ → ℕ) (reserve : Finset ℤ) (hr : reserve.card ≤ 4)
    (event : (ℕ → ℕ) → Prop)
    (hkeep : (allowed (tested b j M) (banned reserve)).card ≤
      2 * (eligible b j M prior reserve event).card) :
    Required b j M g prior reserve event := by
  have hs := of_modulus hb (by omega : 0 < g) (A := 128*g+2) hk hm
  have ha := (reserve_density hs reserve hr).trans (Nat.mul_le_mul_right _ hkeep)
  have he : 64*j+1 ≤ 128*g*copies j := by
    have hm' : j < copies j := Nat.lt_two_pow_self
    have hv := Nat.mul_le_mul_right (copies j) (Nat.mul_le_mul_left 128 hg)
    omega
  rw [Nat.mul_comm 2, Nat.mul_assoc, ← pow_succ'] at ha
  exact ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))

/-- The exceptional set may be measured on all vectors, independently of
the endpoint restriction. The event is uniform over all eligible choices
of the anchors and all packings produced by the selection theorem. -/
theorem Room.complete_of_few_bad {prior : ℕ → ℕ} {ρ : ℤ}
    (h : Room B (advance j)) (hs : S.Fits (2^s) j)
    (hk : firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j))
    (hr : GridStep.Grid.ColumnResidues S s j B.M prior ρ B.c)
    (supply : ∀ (C : B.ChainFor S) (T : B.Cell C),
      ∃ base ∈ T.points, ∃ (δ : ℕ) (U : Finset ℕ) (reserve : Finset ℤ)
        (event : (ℕ → ℕ) → Prop),
        δ ≤ 1000*(scale j)^2 ∧ U.card ≤ 4 ∧
        (∀ u ∈ U, u ≤ (4*copies (advance j))*(scale (advance j)/2+1)) ∧
        reserve.card ≤ 4 ∧
        (failures (2^s) j B.M prior event).card * 2^(64*j+1) ≤
          (space (tested (2^s) j B.M)).card ∧
        ∀ value, Protected (2^s) j B.M prior value reserve → event value →
          CanJoin T base j δ U value) :
    B.Complete S j (advance j) := by
  apply h.complete hs hk hB hr
  intro C T
  obtain ⟨base,hy,δ,U,reserve,event,hd,hU,hu,hn,hf,hjoin⟩ := supply C T
  exact ⟨base,hy,δ,U,reserve,event,hd,hU,hu,required_of_few_bad (Nat.pow_pos (by decide))
    (charge_min s) (index_parts hk).2.1 hr.small_dvd prior reserve hn event hf,hjoin⟩
end

end
end GN06.Translate.Grid
