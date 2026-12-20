import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
open PackedNat
namespace Outer186OrderTwo.Trim
noncomputable section

def prof (f : Family) (k first len : ℕ) : Row :=
  let a := Swift.profileFast len 226 72 (Swift.between first len (f.raw k))
    (Swift.between first len FiberTable.directGUp)
  ⟨a, digitSum lanes a, len⟩

set_option maxHeartbeats 0 in
theorem prof_eq {f : Family} (hf : f.Bounded) {k first len : ℕ}
    (hk : k ≤ f.channels) (hl : 0 < len) (hn : first + len ≤ N) :
    prof f k first len = leanProfile first len (f.raw k) := by
  have hx (i : ℕ) (hi : i < len) :
      get lanes (Swift.between first len (f.raw k)) i < 2 ^ 226 := by
    rw [Swift.between_get first len _ hi]
    exact ((hf k hk).1 _ (by omega)).trans_lt (by decide)
  have hq (i : ℕ) (hi : i < len) :
      get lanes (Swift.between first len FiberTable.directGUp) i < 2 ^ 69 := by
    rw [Swift.between_get first len _ hi, show lanes = 480 by decide, FiberTable.directGUp_get (by omega)]
    exact (Nat.add_le_add_right (FiberTable.G_le (by omega : first + i < N)) 1).trans_lt (by decide)
  have hlen : len ≤ 2 ^ 17 := by
    have : N ≤ 2 ^ 17 := by decide
    omega
  have key : Swift.profileFast len 226 72 (Swift.between first len (f.raw k))
      (Swift.between first len FiberTable.directGUp) =
      zipFields lanes lanes (fun _ x g => leanEntry x g) 17 len first
        (f.raw k >>> (lanes * first)) (FiberTable.directGUp >>> (lanes * first)) := by
    rw [Swift.profileFast_eq (by decide) (by decide) hx hq, zipFields_eq hl hlen]
    unfold pack
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only
    rw [Swift.between_get first len _ hi', Swift.between_get first len _ hi',
        get_shiftRight, get_shiftRight]
    rfl
  unfold prof leanProfile
  rw [key]

def orders (f : Family) (k first stop e : ℕ) :=
  if k ≤ f.channels ∧ first < stop ∧ stop ≤ N then
    leanPowers stop e (shifted lanes first (prof f k first (stop - first)))
  else leanOrders f k first stop e

theorem orders_eq {f : Family} (hf : f.Bounded) (k first stop e : ℕ) :
    orders f k first stop e = leanOrders f k first stop e := by
  unfold orders
  split
  · next h =>
    rw [prof_eq hf h.1 (by omega) (by omega)]
    rfl
  · rfl

def fastList (f : Family) (as : List RankAtom) : List Stored :=
  let (l₀, r₀, k₀) := layout 0 as
  let (l₁, r₁, k₁) := layout 1 as
  let (l₂, r₂, k₂) := layout 2 as
  let (l₃, r₃, k₃) := layout 3 as
  let x₀ := orders f 0 l₀ r₀ k₀
  let x₁ := orders f 1 l₁ r₁ k₁
  let x₂ := orders f 2 l₂ r₂ k₂
  let x₃ := orders f 3 l₃ r₃ k₃
  as.map fun a =>
    let x := if a.channel = 0 then x₀ else if a.channel = 1 then x₁ else if a.channel = 2 then x₂ else x₃
    restrict a.offset a.length (x.getD a.power zero)

def atoms (f : Family) (b : Block) (i : ℕ) := (fastList f b.atoms).getD i Stored.empty

theorem atoms_eq {f : Family} (hf : f.Bounded) (b : Block) :
    atoms f b = f.storage b.atoms := by
  rw [← leanAtom_eq f b]
  funext i
  simp only [atoms, leanAtom, fastList, leanList, orders_eq hf]

def fromTwo (a0 a1 : List Row) (as : List RankAtom) : List Stored :=
  as.map fun a =>
    let x := if a.channel = 0 then a0 else a1
    restrict a.offset a.length (x.getD a.power zero)

def fromFour (a0 a1 a2 a3 : List Row) (as : List RankAtom) : List Stored :=
  as.map fun a =>
    let x := if a.channel = 0 then a0 else if a.channel = 1 then a1 else if a.channel = 2 then a2 else a3
    restrict a.offset a.length (x.getD a.power zero)

theorem fromTwo_eq {f : Family} {as : List RankAtom} {a0 a1 : List Row}
    {l₀ r₀ k₀ l₁ r₁ k₁ : ℕ}
    (h0 : layout 0 as = (l₀, r₀, k₀)) (h1 : layout 1 as = (l₁, r₁, k₁))
    (hx0 : orders f 0 l₀ r₀ k₀ = a0) (hx1 : orders f 1 l₁ r₁ k₁ = a1)
    (hch : ∀ a ∈ as, a.channel = 0 ∨ a.channel = 1) :
    fromTwo a0 a1 as = fastList f as := by
  unfold fromTwo fastList
  rw [h0, h1]
  dsimp only
  rw [hx0, hx1]
  apply List.map_congr_left
  intro a ha
  rcases hch a ha with hc | hc <;> simp [hc]

theorem fromFour_eq {f : Family} {as : List RankAtom} {a0 a1 a2 a3 : List Row}
    {l₀ r₀ k₀ l₁ r₁ k₁ l₂ r₂ k₂ l₃ r₃ k₃ : ℕ}
    (h0 : layout 0 as = (l₀, r₀, k₀)) (h1 : layout 1 as = (l₁, r₁, k₁))
    (h2 : layout 2 as = (l₂, r₂, k₂)) (h3 : layout 3 as = (l₃, r₃, k₃))
    (hx0 : orders f 0 l₀ r₀ k₀ = a0) (hx1 : orders f 1 l₁ r₁ k₁ = a1)
    (hx2 : orders f 2 l₂ r₂ k₂ = a2) (hx3 : orders f 3 l₃ r₃ k₃ = a3) :
    fromFour a0 a1 a2 a3 as = fastList f as := by
  unfold fromFour fastList
  rw [h0, h1, h2, h3]
  dsimp only
  rw [hx0, hx1, hx2, hx3]

theorem orders_short {f : Family} (k first stop e : ℕ)
    (hk : k ≤ f.channels) (hlt : first < stop) (hn : stop ≤ N) :
    orders f k first stop e = Swift.shortPowers first stop e (prof f k first (stop - first)) := by
  unfold orders
  rw [ite_eq_left ⟨hk, hlt, hn⟩, leanPowers_eq, Swift.shortPowers_eq (le_of_lt hlt) hn]

def viaTwo {m : ℕ} {f : ℕ → Cell}
    (z0 : Store.freezeSet m f (List.range 24))
    (z1 : Store.freezeSet m f ((List.range 24).map (· + 24))) (i : ℕ) : Cell :=
  if i < 24 then Store.via z0 i else Store.via z1 i

theorem viaTwo_eq {m : ℕ} {f : ℕ → Cell}
    (z0 : Store.freezeSet m f (List.range 24))
    (z1 : Store.freezeSet m f ((List.range 24).map (· + 24))) (i : ℕ) :
    viaTwo z0 z1 i = f i := by
  unfold viaTwo
  split <;> exact Store.via_eq _ i

def cacheFromThree {m : ℕ} {s : Bank} {outs : List Use} (n1 n2 : ℕ)
    (r0 : {x : ℕ // x = Store.valueBundle m (Store.listOf s (outs.take n1))})
    (r1 : {x : ℕ // x = Store.valueBundle m (Store.listOf s ((outs.drop n1).take n2))})
    (r2 : {x : ℕ // x = Store.valueBundle m (Store.listOf s (outs.drop (n1 + n2)))}) :
    Cache m s outs :=
  let c0 : Saved m s (outs.take n1) := ⟨r0.val, r0.property⟩
  let c1 : Saved m s ((outs.drop n1).take n2) := ⟨r1.val, r1.property⟩
  let c2 : Saved m s (outs.drop (n1 + n2)) := ⟨r2.val, r2.property⟩
  ⟨fun i => if i < n1 then c0.get i else if i < n1 + n2 then c1.get (i - n1) else c2.get (i - (n1 + n2)), by
    intro i hi
    split
    · rename_i h1
      rw [c0.get_spec i (by simp [hi, h1]), List.getElem_take]
    · split
      · rename_i h1 h2
        rw [c1.get_spec (i - n1) (by simp only [List.length_take, List.length_drop]; omega),
          List.getElem_take, List.getElem_drop]
        simp only [Nat.add_sub_of_le (Nat.le_of_not_gt h1)]
      · rename_i h1 h2
        rw [c2.get_spec (i - (n1 + n2)) (by rw [List.length_drop]; omega), List.getElem_drop]
        simp only [Nat.add_sub_of_le (Nat.le_of_not_gt h2)]⟩

end
end Outer186OrderTwo.Trim
