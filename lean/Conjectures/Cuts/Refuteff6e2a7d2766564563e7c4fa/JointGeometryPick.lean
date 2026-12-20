import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryFree
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFixedInput

-- JointGeometryBand.lean
section
/-! Labels which are still variable remain in the band and coprime to
the modulus for every point of the adjacent free progression. -/

namespace GN06.JointGeometry

open Finset GN06.Segments GN06.GridStep GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.ColumnCRT
open GN06.Intersections GN06.Reuse GN06.ReuseBridge GN06.GridBounds
open GN06.Translate.Supply

noncomputable section
open scoped Classical

variable {S : Segment} {s j i k : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}
  {G : GridStep.Grid S s} {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ} {value : ℕ → ℕ}
  {B : AnchorBox s} {D : B.ChainFor S} {T : B.Cell D} {base : Anchor s}


open GN06.Obstruction GN06.Translate.Bounded

theorem reindex {M N x y : ℕ} (hm : 0 < M)
    (hl : InLine M N x y) :
    ∃ d : ℤ, 0 ≤ d ∧ d ≤ N ∧ x ≤ y ∧ (y:ℤ) = x + (M:ℤ)*d := by
  obtain ⟨d,hd,he⟩ := hl
  rw [mem_Icc] at hd
  have hp : 0 ≤ (M:ℤ)*d := mul_nonneg (by omega) hd.1
  exact ⟨d,hd.1,by omega,by omega,he⟩

theorem protected_of {M U : ℕ} {x y d : ℤ}
    (hx : x.natAbs.Coprime M) (hy : inBand U (x+(M:ℤ)*d))
    (he : y = x + (M:ℤ)*d) : Joint.Protected M U y := by
  rw [he]
  exact ⟨copy_unit hx (Int.add_mul_emod_self_left _ _ _),hy⟩

namespace Frame

variable (h : Frame G j ρ C I X Y z p W)
include h

theorem protect_after (st : Stage S s j) (hC : Classes S (2^s) j ρ C)
    {t : Row.Slot} {w : ℕ} (hw : 10*((w:ℤ)-z i-(scale (advance j))).natAbs ≤ (scale (advance j)))
    (hc : (w:ℤ) ≡ C (slot t) [ZMOD ((baseModulus S (2^s) j):ℤ)]) :
    ∀ l y, InLine (baseModulus S (2^s) j) (SizeBudget.length S s j) (coord (p (i+1)) l : ℤ) y →
      Joint.Protected (baseModulus S (2^s) j) (scale (advance j)) ((y:ℤ) - neighbor w l) := by
  intro l y hy
  obtain ⟨d,hd,hN,_,he⟩ := reindex (SizeBudget.base_pos st.fits) hy
  refine protected_of (h.units st hC (t := t) l hw hc).2
    (h.range_at st (t := t) l hw (d := d) (by omega)).2 ?_
  unfold JointFree.outgoing
  omega

theorem protect_before (st : Stage S s j) (hC : Classes S (2^s) j ρ C)
    {t : Row.Slot} {w : ℕ} (hw : 10*((w:ℤ)-z i-(scale (advance j))).natAbs ≤ (scale (advance j)))
    (hc : (w:ℤ) ≡ C (slot t) [ZMOD ((baseModulus S (2^s) j):ℤ)]) :
    ∀ y, InLine (baseModulus S (2^s) j) (SizeBudget.length S s j) (coord (p i) t.1 : ℤ) y →
      Joint.Protected (baseModulus S (2^s) j) (scale (advance j)) ((w:ℤ) - neighbor y t.2) := by
  intro y hy
  obtain ⟨d,hd,hN,hpos,he⟩ := reindex (SizeBudget.base_pos st.fits) hy
  refine protected_of (h.units st hC (t := t) true hw hc).1
    (h.range_at st (t := t) true hw (d := -d) (by omega)).1 ?_
  have hx := h.positive i t.1
  rw [JointFree.incoming,mul_neg]
  unfold neighbor
  split <;> omega

end Frame

end
end GN06.JointGeometry

end

-- JointGeometryPick.lean
section
/-! Convert the retained early-prime index list into an actual set
of natural centers. A reversed list has its lower endpoint displaced
by precisely M times (N-1). -/

namespace GN06.JointGeometry

open Finset GN06.Segments GN06.GridStep GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.ColumnCRT
open GN06.Intersections GN06.Reuse GN06.ReuseBridge GN06.GridBounds
open GN06.Translate.Supply

noncomputable section
open scoped Classical

variable {S : Segment} {s j i k : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}
  {G : GridStep.Grid S s} {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ} {value : ℕ → ℕ}
  {B : AnchorBox s} {D : B.ChainFor S} {T : B.Cell D} {base : Anchor s}


open GN06.EdgeCorrelation GN06.Obstruction GN06.Translate GN06.Translate.Bounds
open GN06.Translate.Bounded


variable {u v a x Δ : ℤ} {rev : Bool} {q : ℕ}

structure Report (M U : ℕ) (u Δ x : ℤ) : Prop where
  lower : (U:ℤ) < x
  upper : 10000 * (x-U) ≤ (U:ℤ)
  band : inBand U (x+Δ)
  first : x.toNat.Prime
  second : (x+Δ).toNat.Prime
  residue : (M:ℤ) ∣ x-u

theorem Report.prime {M U p : ℕ} (h : Report M U u Δ x) (he : p = x.toNat) :
    Joint.PrimeAt U p := by
  subst p
  have := h.lower
  have := h.upper
  exact ⟨h.first,by omega,by omega⟩

theorem Report.prime' {M U p : ℕ} (h : Report M U u Δ x) (he : p = (x+Δ).toNat) :
    Joint.PrimeAt U p := by
  subst p
  have hb := h.band
  unfold inBand at hb
  exact ⟨h.second,by omega,by omega⟩

theorem retain {Z : Bounded.Pool ℤ} {P : Finset ℕ} {k N : ℕ}
    (hk : 2*2^(48*9) ≤ k) (hn : N ≤ Z.items.card * k^5)
    (h : Z.target 9 ≤ ((Z.kept P value).card:ℝ)) :
    N ≤ (Z.kept P value).card * k^6 := by
  unfold Bounded.Pool.target at h
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 2*2^(48*9))).mp h
  have hi : Z.items.card ≤ (Z.kept P value).card * (2*2^(48*9)) := by exact_mod_cast hh
  apply hn.trans
  have hj := hi.trans (Nat.mul_le_mul_left _ hk)
  apply (Nat.mul_le_mul_right _ hj).trans_eq
  rw [Nat.mul_assoc,←Nat.pow_succ']

set_option maxRecDepth 16384 in
theorem sift_lifted (st : Stage S s j) (hd : Distribution S s j)
    (hC : Classes S (2^s) j ρ C)
    (hg : (low S s j (ColumnCRT.ports S ρ C)).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) value)
    (hv : ∀ q ∈ (early (tested (2^s) j (baseModulus S (2^s) j)) j), value q < q)
    (he : (u,v) ∈ (ColumnCRT.ports S ρ C)) (hΔ : 8*Δ.natAbs ≤ (scale (advance j))) (hdiv : ((baseModulus S (2^s) j):ℤ) ∣ Δ + u - v)
    (hout : Δ ∉ exclusions S s j (ColumnCRT.ports S ρ C) 0) (ha : a ∈ spanSet (advance j)) (rev : Bool) :
    ∃ A : Finset ℤ, (SizeBudget.length S s j) ≤ A.card * (advance j)^6 ∧ ∀ x ∈ A,
      x ∈ Icc (0:ℤ) (((SizeBudget.length S s j):ℤ)-1) ∧ Report (baseModulus S (2^s) j) (scale (advance j)) u Δ (Pair.lift (baseModulus S (2^s) j) (scale (advance j)) u+((baseModulus S (2^s) j):ℤ)*x) ∧
      ∀ q ∈ (early (tested (2^s) j (baseModulus S (2^s) j)) j), ∀ t ∈ ({centerAt (baseModulus S (2^s) j) a rev x - 1, centerAt (baseModulus S (2^s) j) a rev x + 1} : Finset ℤ),
        ¬ (q:ℤ) ∣ (value q:ℤ)+t := by
  let T := (Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v
  let J := T.choices (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (T.offset (baseModulus S (2^s) j) Δ)
  let Z := bridge J (baseModulus S (2^s) j) a rev
  have hs := st.survives hg he hΔ hdiv hout ha rev
  obtain ⟨hu,hw⟩ := hC.ports_unit st.fits ((by decide : 5 ≤ 239).trans st.small_primes) _ he
  have hr := st.regular (a := Prod.fst) (b := Prod.snd) he hΔ hdiv hout
  have hf := hr.adequate st.large.pos (st.pair_good hd hu hw)
  obtain ⟨hn,hgood⟩ := st.pair_primes hd hu hw hΔ hdiv hf
  rw [Pair.labels_card (SizeBudget.base_pos st.fits)] at hn
  refine ⟨Z.kept (early (tested (2^s) j (baseModulus S (2^s) j)) j) value,retain ?_ hn hs,?_⟩
  · exact (Nat.mul_le_mul (by decide : 2 ≤ 4*1568)
      (Nat.pow_le_pow_right (by decide) (by decide : 48*9 ≤ 1450))).trans st.large.leaf
  · intro x hx
    obtain ⟨hx,hsift⟩ := (Bounded.Pool.mem_kept
      (fun _ h => (mem_tested.mp (mem_filter.mp h).1).1) hv).mp hx
    have hx' : x ∈ J := hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hgood _ (mem_image_of_mem _ hx')
    exact ⟨(mem_filter.mp hx').1,⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,hsift⟩

def lowerAt (M N : ℕ) (a : ℤ) (rev : Bool) : ℤ :=
  if rev then a-(M:ℤ)*((N:ℤ)-1) else a

theorem lowerAt_line {M N : ℕ} (hx : x ∈ Icc (0:ℤ) ((N:ℤ)-1))
    (hp : 0 < centerAt M a rev x) :
    InLine M N (lowerAt M N a rev) (centerAt M a rev x).toNat := by
  cases rev
  · exact ⟨x,hx,Int.toNat_of_nonneg hp.le⟩
  · refine ⟨(N:ℤ)-1-x,?_,?_⟩
    · rw [mem_Icc] at hx ⊢
      omega
    rw [Int.toNat_of_nonneg hp.le]
    simp only [centerAt,lowerAt,↓reduceIte,mul_sub]
    omega

theorem sift_natural {x : ℤ} (hp : 0 < x)
    (hs : ∀ q ∈ (early (tested (2^s) j (baseModulus S (2^s) j)) j), ∀ t ∈ ({x - 1,x + 1} : Finset ℤ), ¬ (q:ℤ) ∣ (value q:ℤ)+t) :
    ∀ l, Joint.Sift S s j value (neighbor x.toNat l) := by
  intro l q hq
  rw [← Int.natCast_dvd_natCast,Int.natCast_add,signed_neighbor x hp l]
  exact hs q hq _ (by cases l <;> simp [sub_eq_add_neg])

theorem actual_centers (st : Stage S s j) (hd : Distribution S s j)
    (hC : Classes S (2^s) j ρ C)
    (hg : (low S s j (ColumnCRT.ports S ρ C)).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) value) (hv : ∀ q ∈ (early (tested (2^s) j (baseModulus S (2^s) j)) j), value q < q)
    (he : (u,v) ∈ (ColumnCRT.ports S ρ C)) (hΔ : 8*Δ.natAbs ≤ (scale (advance j))) (hdiv : ((baseModulus S (2^s) j):ℤ) ∣ Δ + u - v)
    (hout : Δ ∉ exclusions S s j (ColumnCRT.ports S ρ C) 0) (ha : a ∈ spanSet (advance j)) (rev : Bool)
    (t : Row.Slot) (Q : ℕ → Prop)
    (hcenter : ∀ x : ℤ, Report (baseModulus S (2^s) j) (scale (advance j)) u Δ (Pair.lift (baseModulus S (2^s) j) (scale (advance j)) u+((baseModulus S (2^s) j):ℤ)*x) →
      let w := centerAt (baseModulus S (2^s) j) a rev x
      0 < w ∧ w ≡ C (slot t) [ZMOD ((baseModulus S (2^s) j):ℤ)] ∧ Q w.toNat) :
    ∃ (c : ℤ) (A : Finset ℕ), (SizeBudget.length S s j) ≤ A.card * (advance j)^6 ∧
      ∀ w ∈ A, Joint.Middle S s j C value t c w ∧ Q w := by
  obtain ⟨A,hA,hs⟩ := sift_lifted st hd hC hg hv he hΔ hdiv hout ha rev
  let f := fun x => (centerAt (baseModulus S (2^s) j) a rev x).toNat
  have hp (x : ℤ) (hx : x ∈ A) : 0 < centerAt (baseModulus S (2^s) j) a rev x :=
    (hcenter x (hs x hx).2.1).1
  refine ⟨lowerAt (baseModulus S (2^s) j) (SizeBudget.length S s j) a rev, A.image f,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact hA
    intro x hx y hy hxy
    have h' := congrArg (fun n : ℕ => (n:ℤ)) hxy
    dsimp only [f] at h'
    rw [Int.toNat_of_nonneg (hp x hx).le,Int.toNat_of_nonneg (hp y hy).le] at h'
    apply Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr (SizeBudget.base_pos st.fits).ne')
    unfold centerAt at h'
    split at h' <;> omega
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hr,hmark⟩ := hs x hx
    obtain ⟨hpos,hclass,hQ⟩ := hcenter x hr
    dsimp only [Joint.Middle,f]
    exact ⟨⟨lowerAt_line hi hpos, by omega, by rwa [Int.toNat_of_nonneg hpos.le],
      sift_natural hpos hmark⟩,hQ⟩

end
end GN06.JointGeometry

end
