import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Sum
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Geometry
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Final

private lemma Hat.same_if {p q : Prop} {d : Decidable p} {e : Decidable q} {x y : ℝ}
    (h : p ↔ q) : @ite ℝ p d x y = @ite ℝ q e x y := by
  cases propext h
  rw [Subsingleton.elim d e]

private lemma Hat.left_if {p : Prop} {d : Decidable p} {x y : ℝ}
    (h : p) : x = @ite ℝ p d x y := by
  exact (ite_eq_left h).symm

private lemma Hat.right_if {p : Prop} {d : Decidable p} {x y : ℝ}
    (h : ¬p) : y = @ite ℝ p d x y := by
  exact (ite_eq_right h).symm

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem Conjectures.TwinPrimes.OddtwinHatSquareTransfer : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ m : ℕ, 0 < m → ∀ ξ : ℝ, 0 < ξ → ξ < (A:ℝ)/7200 →
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let joint := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let pair := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : ℝ → ℝ) =>
      D κ n s h (Z n (box i) f) (Z n (box j) g)
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let P := fun (n : ℕ) (Y : Multiset ℕ) (U : Finset ↥(labels Y)) (r : Fin m) =>
      ∑ V : Finset ↥(labels Y), if Disjoint V U then
        (-1:ℝ)^V.card * min 1 (max (height r - mass n Y V) 0 / gap) else 0
    let major := fun (n : ℕ) (X Y : Multiset ℕ) =>
      PX n X * ∑ U : Finset ↥(labels Y), if (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
        then hat j b (mass n Y U) * (∑ r : Fin m, gate n X r * P n Y U r)^2 else 0
    let avg := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      (joint κ n s h (major n) + joint κ n s h (fun X Y => major n Y X))/2
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |pair κ n s h (hat i a) (hat j b)| ≤ avg κ n s h + ε) := by
  classical
  intro F _ _ h2 i j hj hji hi h6 h3 h4 a b _ _ A B m hm ξ hξ hA hAB
  intro q sing enc good labels wt Z y typ emp model dir D box joint hat pair
  intro cutX cutY H gap height d alpha mass gate PX P major avg
  obtain ⟨hx, hy, hg, hxl, hxe, hyl, hye, hh, _, ha, hd⟩ :=
    Hat.geometry i j hj hji hi h6 h3 h4 m hm ξ hξ hA hAB
  have hheight (r : Fin m) : gap ≤ height r ∧ height r < cutY :=
    ⟨Hat.height_ge hg r, (hh r).2⟩
  have hv := Hat.sum_steps F h2 i j a b cutX cutY gap height d alpha
    hx hy hg hxl hxe hyl hye hheight ha hd
  have hbound := Hat.final F h2 i j a b hj hji hi
    (Hat.signed i j a b cutX cutY gap height d alpha)
    (Hat.major i j a b cutX cutY gap height d alpha)
    (Hat.signed_bound i j a b cutX cutY gap height d alpha) hv
  have hp (n k v : ℕ) (hk : k < 3420) :
      Z n (box k) (hat k v) = Hat.plain k v 0 n := by
    funext X
    dsimp only [Z, Hat.plain]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hlo : ∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n := fun _ _ => by positivity
    by_cases ht : mass n X S ∈ box k
    · have hu : ((k:ℝ)+1)/7200 < 1/2 := by
        have hk' : (k:ℝ) < 3420 := by exact_mod_cast hk
        linarith only [hk']
      have he : mass n X S ≠ 1/2 := ne_of_lt (ht.2.trans hu)
      have ht' : (∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n) ∧ Hat.mass n X S ∈ Hat.box k := ⟨hlo, ht⟩
      dsimp only [mass] at ht he
      rw [ite_eq_left ht, ite_eq_right he, one_mul]
      exact Hat.left_if ht'
    · have ht' : ¬ ((∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n) ∧ Hat.mass n X S ∈ Hat.box k) :=
        fun ha => ht ha.2
      dsimp only [mass] at ht
      rw [ite_eq_right ht]
      exact Hat.right_if ht'
  have hpx : PX = Hat.PX i a cutX := by
    funext n X
    dsimp only [PX, Hat.PX]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact Hat.same_if Iff.rfl
  have hmajor : major = Hat.major i j a b cutX cutY gap height d alpha := by
    funext n X Y
    dsimp only [major, Hat.major]
    rw [hpx]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    exact Hat.same_if Iff.rfl
  intro ε hε
  obtain ⟨k, hk, hκ⟩ := hbound ε hε
  refine ⟨k, hk, fun κ hk0 hkk => ?_⟩
  filter_upwards [hκ κ hk0 hkk] with n hn s h hgood
  dsimp only [pair, avg]
  rw [hp n i a hi, hp n j b (hji.trans_lt hi), hmajor]
  exact hn s h hgood
