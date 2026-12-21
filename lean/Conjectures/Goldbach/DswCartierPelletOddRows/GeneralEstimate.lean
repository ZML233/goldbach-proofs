import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.Bridge

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswCartierPellet

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick
open SuperPolyChar2.Part52JointBinBound

theorem vectors_add {d : ℕ} {f g : Poly} (hf : f ∈ vectors d) (hg : g ∈ vectors d) :
    f + g ∈ vectors d := by
  rw [mem_vectors] at hf hg ⊢
  exact (degree_add_le f g).trans_lt (max_lt hf hg)

theorem monicAt_mem_vectors_succ {d : ℕ} {P : Poly} (hP : monicAt d P) :
    P ∈ vectors (d + 1) := by
  rw [mem_vectors, degree_eq_natDegree hP.1.ne_zero, hP.2]
  exact_mod_cast Nat.lt_succ_self d

theorem mul_mem_vectors_succ {u m : ℕ} {J x : Poly}
    (hJ : monicAt u J) (hx : x ∈ vectors m) :
    J * x ∈ vectors (u + m + 1) := by
  by_cases hx0 : x = 0
  · rw [hx0, mul_zero]
    exact zero_mem_vectors (u + m + 1)
  · have hxm := mem_vectors.mp hx
    rw [degree_eq_natDegree hx0] at hxm
    have hlt : x.natDegree < m := by exact_mod_cast hxm
    have hmul_ne : J * x ≠ 0 := mul_ne_zero hJ.1.ne_zero hx0
    rw [mem_vectors, degree_eq_natDegree hmul_ne, natDegree_mul hJ.1.ne_zero hx0, hJ.2]
    exact_mod_cast (by omega : u + x.natDegree < u + m + 1)

theorem scaled_monic_mem_vectors_succ {d : ℕ} (c : 𝓚) {A₀ : Poly} (hA : monicAt d A₀) :
    C c * A₀ ∈ vectors (d + 1) :=
  scale_mem_vectors c (monicAt_mem_vectors_succ hA)

structure GenBundle (S : Finset Poly) (A C : Poly → Poly) (J F : Poly)
    (u v m h y : ℕ) : Prop where
  fixed : monicAt u J
  unit : IsCoprime J F
  roughJ : OddGoldbach.rough y J
  squareJ : Squarefree J
  nonzero : F ≠ 0
  right : v + m ≤ h
  varying : ∀ E ∈ S, monicAt v E
  roughE : ∀ E ∈ S, OddGoldbach.rough y E
  squareE : ∀ E ∈ S, Squarefree E
  solve : ∀ E ∈ S, E * A E + J * C E = F
  first : ∀ E ∈ S, A E ∈ vectors (u + m + 1)
  second : ∀ E ∈ S, monicAt h (C E)

section GenBundleProofs

variable {S : Finset Poly} {A C : Poly → Poly} {J F P R X : Poly}
    {u v m h y s r a T b t l c d n K Δ k : ℕ}

theorem GenBundle.moved (p : GenBundle S A C J F u v m h y)
    {i : Poly × Poly} (hi : i ∈ S ×ˢ vectors m) :
    leftAt J A i ∈ vectors (u + m + 1) ∧ monicAt h (rightAt C i) ∧
      i.1 * leftAt J A i + J * rightAt C i = F := by
  obtain ⟨he, hx⟩ := mem_product.mp hi
  refine ⟨vectors_add (p.first _ he) (mul_mem_vectors_succ p.fixed hx), ?_, ?_⟩
  · rw [rightAt, sub_eq_add_neg, ← mul_neg]
    exact mono_move (p.varying _ he) (p.second _ he) p.right
      (mem_vectors.mpr (by rw [degree_neg]; exact mem_vectors.mp hx))
  · unfold leftAt rightAt
    linear_combination p.solve i.1 he

theorem GenBundle.inj (p : GenBundle S A C J F u v m h y)
    {Y : Finset (Poly × Poly)} (hg : ∀ i ∈ Y, leftAt J A i = X) :
    Set.InjOn Prod.fst (↑Y : Set (Poly × Poly)) := by
  rintro ⟨E, x⟩ hx ⟨D, x'⟩ hy he
  change E = D at he
  subst D
  have h_eq : A E + J * x = A E + J * x' := (hg _ hx).trans (hg _ hy).symm
  rw [mul_left_cancel₀ p.fixed.1.ne_zero (add_left_cancel h_eq)]

theorem GenBundle.cell_bound (p : GenBundle S A C J F u v m h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3 + 4 * (k + 2) * y))
    (q : Step P R s r y) (hv : u + Δ = v) (hy : 1 ≤ y)
    {W : Poly → ℂ} {w : Poly × Poly → ℂ}
    (hW : ∀ X, ‖W X‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (f : Poly × Poly → Frequency)
    {Y : Finset (Poly × Poly)} (hs : Y ⊆ kept S m F J P R A C a T b t)
    (hx : ∀ i ∈ Y, leftAt J A i = X) :
    ‖∑ i ∈ Y, ∑ z ∈ vectors c, oneCell F J P R A C y k W w f i z‖ ≤
      (𝓺 : ℝ) ^ c * (𝓺 : ℝ) ^ Δ * packetRate (screenCost y) b n := by
  have hv' (i) (hi : i ∈ Y) := (mem_filter.mp (hs hi)).1
  have he (i) (hi : i ∈ Y) := (mem_product.mp (hv' i hi)).1
  have hm (i) (hi : i ∈ Y) := p.moved (hv' i hi)
  have ho (i) (hi : i ∈ Y) : i.1 * X + J * rightAt C i = F := by
    rw [← hx i hi]
    exact (hm i hi).2.2
  have hg (i) (hi : i ∈ Y) : good F i.1 J P R a T b t X (rightAt C i) := by
    rw [← hx i hi]
    exact (mem_filter.mp (hs hi)).2
  have hh := group_estimate g hv p.fixed p.unit p.nonzero q.prime q.mult q.sp q.sr q.unit
    hy p.roughJ q.rp q.rr (fun i hi => p.varying _ (he i hi)) (p.inj hx)
    ho (fun i hi => (hm i hi).2.1) (fun i hi => p.squareE _ (he i hi))
    (fun i hi => p.roughE _ (he i hi)) hg (fun i _ => hw i) f
    (W := fun z => W (X + J * P * R ^ (𝓹 - 1) * z ^ 𝓹)) (fun _ _ => hW _) (Trunc.abs_coeff y k)
    (fun _ => True) (fun _ => True)
  rw [sum_comm]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_)) hh
  refine sum_congr rfl fun z _ => ?_
  rw [packet, mul_sum]
  exact sum_congr rfl fun i hi => by rw [oneCell, hx i hi]

theorem GenBundle.total_bound (p : GenBundle S A C J F u v m h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3 + 4 * (k + 2) * y))
    (q : Step P R s r y) (hv : u + Δ = v) (hy : 1 ≤ y)
    {W : Poly → ℂ} {w : Poly × Poly → ℂ}
    (hW : ∀ X, ‖W X‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (f : Poly × Poly → Frequency) :
    ‖∑ i ∈ kept S m F J P R A C a T b t, ∑ z ∈ vectors c,
        oneCell F J P R A C y k W w f i z‖ ≤
      (𝓺 : ℝ) ^ c * ((𝓺 : ℝ) ^ (m + v) * ((𝓺 : ℝ) * packetRate (screenCost y) b n)) := by
  let Y := kept S m F J P R A C a T b t
  have hm : ∀ i ∈ Y, leftAt J A i ∈ vectors (u + m + 1) := fun i hi =>
    (p.moved (mem_filter.mp hi).1).1
  rw [← sum_fiberwise_of_maps_to (g := leftAt J A) hm]
  refine (norm_sum_le _ _).trans ?_
  have hsum := sum_le_sum (s := vectors (u + m + 1)) (fun X _ =>
    p.cell_bound g q hv hy hW hw f (X := X)
      (Y := Y.filter (fun i => leftAt J A i = X))
      (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2))
  refine hsum.trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_vectors, Nat.cast_pow]
  have hh : (u + m + 1) + Δ = m + v + 1 := by omega
  calc
    _ = (𝓺 : ℝ) ^ ((u + m + 1) + Δ) * ((𝓺 : ℝ) ^ c * packetRate (screenCost y) b n) := by
      rw [pow_add]; ring
    _ = (𝓺 : ℝ) ^ c * ((𝓺 : ℝ) ^ (m + v) * ((𝓺 : ℝ) * packetRate (screenCost y) b n)) := by
      rw [hh, pow_succ]; ring

theorem GenBundle.single_estimate (p : GenBundle S A C J F u v m h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3 + 4 * (k + 2) * y))
    (q : Step P R s r y) (hv : u + Δ = v) (hy : 1 ≤ y)
    (hm : s + (𝓹 - 1) * r + 𝓹 * c ≤ m + (𝓹 - 1))
    {W : Poly → ℂ} (hW : ∀ X, ‖W X‖ ≤ 1) (f : Poly → Frequency) :
    ∑ E ∈ S, ‖correlation m
        (term F E J (A E) (C E) y k W (gate F E J P R (A E) (C E) a T b t)) (f E)‖ ≤
      (𝓺 : ℝ) ^ (m + v) * ((𝓺 : ℝ) * packetRate (screenCost y) b n) := by
  let H := fun E => ∑ x ∈ vectors m, sample F J P R A C a T b t y k W f E x
  let w := fun E => turn (H E)
  have hw (i : Poly × Poly) : ‖modulate w f i‖ ≤ 1 := by
    rw [modulate, norm_mul, phase_norm, mul_one]
    exact turn_norm _
  have h_tot := p.total_bound g q hv hy hW hw (waveLine P R f)
  rw [average_sample _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hm, norm_mul, norm_pow,
    Complex.norm_natCast] at h_tot
  change ∑ E ∈ S, ‖H E‖ ≤ _
  rw [turn_sum]
  exact le_of_mul_le_mul_left h_tot (by positivity)

theorem GenBundle.direction_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {j i H U : ℕ} (p : GenBundle S A C J F u v m h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3 + 4 * (k + 2) * y))
    (q : Panel D u v s r h j i H U y)
    (hv : u + Δ = v) (hy : 1 ≤ y) (hm : s + (𝓹 - 1) * r + 𝓹 * c ≤ m + (𝓹 - 1))
    {W : Poly → ℂ} (hW : ∀ X, ‖W X‖ ≤ 1) (f : Poly → Frequency) :
    ∑ E ∈ S, ‖correlation m (selectedTerm E J F (A E) (C E) W y k a T b t s D) (f E)‖ ≤
      (directions s D).card * ((𝓺 : ℝ) ^ (m + v) * ((𝓺 : ℝ) * packetRate (screenCost y) b n)) := by
  simp_rw [corr_sum]
  refine le_trans (sum_le_sum fun _ _ => norm_sum_le _ _) ?_
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hz => p.single_estimate g (q.step hz) hv hy hm hW f

theorem GenBundle.all_good {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {j i H U o : ℕ} {I : Poly} {ε : ℝ}
    (p : GenBundle S A C J F u v m h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3 + 4 * (k + 2) * y))
    (q : Panel D u v s r h j i H U y) (ctrl : Control m y s r T b t l)
    (hv : u + Δ = v) (hy : 1 ≤ y) (hm : s + (𝓹 - 1) * r + 𝓹 * c ≤ m + (𝓹 - 1))
    (hs : 3 + 4 * (k + 2) * y ≤ m) (hF : F.natDegree ≤ l ^ 4) (ho : o ≤ m)
    {L : ℝ} (hl : 0 ≤ L)
    (ht : ∀ E ∈ S, thick E J (C E) I a m o s D L)
    (hd : ∀ E ∈ S, deviation E J (C E) I a m o s D (sifted m y F (E * A E) (E * J)) ≤
      (𝓺 : ℝ) ^ m * avoid y F * (directions s D).card * ε)
    {W : Poly → ℂ} (hW : ∀ X, ‖W X‖ ≤ 1) (f : Poly → Frequency) :
    ∑ E ∈ S, realRow E J F (A E) (C E) m y W (f E) ≤
      S.card * ((𝓺 : ℝ) ^ m * avoid y F * (L * (ε + rate 2 k))) +
      (𝓺 : ℝ) ^ (m + v) * residueCost F.natDegree v s r h m T t b y n L (keptModes m I o).card := by
  choose ξ hξ using fun E => maximize m (selectedTerm E J F (A E) (C E) W y k a T b t s D)
  have hh : (S.card : ℝ) ≤ (𝓺 : ℝ) ^ v := by
    have hc : S ⊆ monics v := fun E he => mem_monics.mpr (p.varying E he)
    exact_mod_cast (card_le_card hc).trans_eq (card_monics v)
  let M := omitCost F.natDegree v s r h m T t
  refine le_trans (collect_cost q.pos hl (Nat.cast_nonneg (keptModes m I o).card)
    (Q := (𝓺 : ℝ) ^ m * M / (𝓺 : ℝ) ^ b)
    (div_nonneg (mul_nonneg (by positivity) (omitCost_nonneg _ _ _ _ _ _ _ _)) (by positivity)) hh
    (A := (𝓺 : ℝ) ^ m * avoid y F) (B := rate 2 k) (ε := ε)
    (Z := (𝓺 : ℝ) ^ m * ((𝓺 : ℝ) * packetRate (screenCost y) b n))
    (O := fun E => omission E J (C E) a m s D (tested F E J (A E) (C E) a T b t s D))
    (R := fun E => ‖correlation m (selectedTerm E J F (A E) (C E) W y k a T b t s D) (ξ E)‖)
    ?_ ?_ ?_) ?_
  · intro E he
    have hh' := row_transfer (ht E he) hl ho (fun x _ => sign_bound hW E J (A E) (C E) x)
      (fun x _ => tested_bound F E J (A E) (C E) a T b t s D x)
      hy hs ((p.roughE _ he).mul p.roughJ) F (E * A E) (hξ E) (f E)
    have hstep := mul_le_mul_of_nonneg_left (le_trans (le_of_eq rfl)
      (by linarith [hd E he] :
        deviation E J (C E) I a m o s D (sifted m y F (E * A E) (E * J)) +
          omission E J (C E) a m s D (tested F E J (A E) (C E) a T b t s D) +
          (directions s D).card * ((𝓺 : ℝ) ^ m * avoid y F * rate 2 k) ≤
        (𝓺 : ℝ) ^ m * avoid y F * (directions s D).card * ε +
          omission E J (C E) a m s D (tested F E J (A E) (C E) a T b t s D) +
          (directions s D).card * ((𝓺 : ℝ) ^ m * avoid y F * rate 2 k))) hl
    change (directions s D).card * realRow E J F (A E) (C E) m y W (f E) ≤ _ at hh'
    linarith [hh', hstep]
  · intro E he
    have hh' := omitted q ctrl p.nonzero hF (p.varying _ he) p.fixed.1 p.squareJ p.unit
      (p.solve _ he) (p.second _ he).2 a
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact hh'
  · rw [← mul_assoc ((𝓺 : ℝ) ^ v), ← pow_add, add_comm v m]
    exact p.direction_bound g q hv hy hm hW ξ
  · unfold residueCost M
    rw [pow_add]
    exact le_of_eq (by ring)

end GenBundleProofs

structure GenValid (E J F X Y : Poly) (u v m h y : ℕ) : Prop where
  left : monicAt v E
  right : monicAt u J
  first : X ∈ vectors (u + m + 1)
  second : monicAt h Y
  eqn : E * X + J * Y = F
  sqE : Squarefree E
  sqJ : Squarefree J
  re : OddGoldbach.rough y E
  rj : OddGoldbach.rough y J
  invE : IsCoprime E F
  invJ : IsCoprime J F
  sep : IsCoprime E J

def GenEstimate (u v m h y f : ℕ) (η τ : ℝ) : Prop :=
  ∀ {F : Poly}, F ≠ 0 → F.natDegree = f →
  ∀ {B : Finset (Poly × Poly)} {Y Z : Poly × Poly → Poly},
    (∀ i ∈ B, GenValid i.1 i.2 F (Y i) (Z i) u v m h y) →
    ∀ {w : Poly → Poly → ℂ}, (∀ J X, ‖w J X‖ ≤ 1) → ∀ ξ,
    ∑ i ∈ B, onPair F Y Z m y w ξ i ≤
      B.card * ((𝓺 : ℝ) ^ m * avoid y F * η) + (𝓺 : ℝ) ^ (m + v + u) * τ

theorem genValid_grid {u v m h y : ℕ} {F : Poly} {B : Finset (Poly × Poly)}
    {Y Z : Poly × Poly → Poly}
    (hb : ∀ i ∈ B, GenValid i.1 i.2 F (Y i) (Z i) u v m h y) :
    B ⊆ monics v ×ˢ monics u := by
  intro i hi
  exact mem_product.mpr ⟨mem_monics.mpr (hb i hi).left, mem_monics.mpr (hb i hi).right⟩

theorem genValid_bundle {u v m h y : ℕ} {F J : Poly} {S : Finset Poly}
    {A C : Poly → Poly} (hn : F ≠ 0) (h₂ : v + m ≤ h)
    (hb : ∀ E ∈ S, GenValid E J F (A E) (C E) u v m h y) (hs : S.Nonempty) :
    GenBundle S A C J F u v m h y := by
  obtain ⟨o, ho⟩ := hs
  have h₀ := hb o ho
  exact ⟨h₀.right, h₀.invJ, h₀.rj, h₀.sqJ, hn, h₂,
    fun i hi => (hb i hi).left, fun i hi => (hb i hi).re, fun i hi => (hb i hi).sqE,
    fun i hi => (hb i hi).eqn, fun i hi => (hb i hi).first, fun i hi => (hb i hi).second⟩

theorem gen_regular_column {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v m h y f : ℕ} (p : RowParameters D u v m h y f)
    {F J : Poly} {S : Finset Poly} {A C : Poly → Poly} {W : Poly → ℂ}
    (hn : F ≠ 0) (hf : F.natDegree = f) (h₂ : v + m ≤ h)
    (hb : ∀ E ∈ S, GenValid E J F (A E) (C E) u v m h y) (hs : S.Nonempty)
    (hg : ∀ E ∈ S, J ∉ p.exceptionsFor E F)
    (hW : ∀ X, ‖W X‖ ≤ 1) (ξ : Poly → Frequency) :
    ∑ E ∈ S, realRow E J F (A E) (C E) m y W (ξ E) ≤
      S.card * ((𝓺 : ℝ) ^ m * avoid y F * p.scale) + (𝓺 : ℝ) ^ (m + v) * p.leakage := by
  have q := genValid_bundle hn h₂ hb hs
  have hthick (E) (he : E ∈ S) :
      thick E J (C E) (p.M ^ 𝓹) p.a m p.o p.s D p.multiplier := by
    have he' := hb E he
    exact p.panel.thick he'.left he'.re he'.right he'.rj he'.sep ⟨p.monic.pow _, rfl⟩
      he'.second h₂ p.free p.leading he'.invE he'.eqn (hg E he)
  have hh := q.all_good p.price p.panel p.ctrl p.offset p.lower p.step p.room
    (hf.trans_le p.top) p.free p.multiplier_nonneg hthick
    (fun E he => p.bound E J F (A E) (C E) ((q.roughE E he).mul q.roughJ)) hW ξ
  rw [hf] at hh
  exact hh

theorem gen_retained {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v m h y f : ℕ} (p : RowParameters D u v m h y f)
    {F : Poly} {B : Finset (Poly × Poly)} {Y Z : Poly × Poly → Poly}
    {w : Poly → Poly → ℂ} (hn : F ≠ 0) (hf : F.natDegree = f) (h₂ : v + m ≤ h)
    (hb : ∀ i ∈ B, GenValid i.1 i.2 F (Y i) (Z i) u v m h y)
    (hg : ∀ i ∈ B, i.2 ∉ p.exceptionsFor i.1 F)
    (hw : ∀ J X, ‖w J X‖ ≤ 1) (ξ : Poly × Poly → Frequency) :
    ∑ i ∈ B, onPair F Y Z m y w ξ i ≤
      B.card * ((𝓺 : ℝ) ^ m * avoid y F * p.scale) + (𝓺 : ℝ) ^ (m + v + u) * p.leakage := by
  rw [pow_add (𝓺 : ℝ) (m + v), mul_comm ((𝓺 : ℝ) ^ (m + v)), mul_assoc ((𝓺 : ℝ) ^ u)]
  refine column_estimate (genValid_grid hb) _ (mul_nonneg (by positivity) p.leakage_nonneg) ?_
  intro J _ hs
  exact gen_regular_column p (A := fun E => Y (E, J)) (C := fun E => Z (E, J))
    hn hf h₂ (fun E he => hb (E, J) (mem_filter.mp he).2)
    hs (fun E he => hg (E, J) (mem_filter.mp he).2) (hw J) (fun E => ξ (E, J))

theorem gen_discarded {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v m h y f : ℕ} (p : RowParameters D u v m h y f)
    {F : Poly} {B : Finset (Poly × Poly)} {Y Z : Poly × Poly → Poly}
    {w : Poly → Poly → ℂ}
    (hb : ∀ i ∈ B, GenValid i.1 i.2 F (Y i) (Z i) u v m h y)
    (hg : ∀ i ∈ B, i.2 ∈ p.exceptionsFor i.1 F)
    (hw : ∀ J X, ‖w J X‖ ≤ 1) (ξ : Poly × Poly → Frequency) :
    ∑ i ∈ B, onPair F Y Z m y w ξ i ≤
      (𝓺 : ℝ) ^ (m + v + u) * (1 / (𝓺 : ℝ) ^ (14 * p.U)) := by
  let S := (monics v).filter fun E => Squarefree E ∧ OddGoldbach.rough y E
  let R := fun E => (p.exceptionsFor E F).image fun J => (E, J)
  have hs : B ⊆ S.biUnion R := by
    rintro ⟨E, J⟩ hi
    have he := hb (E, J) hi
    exact mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨mem_monics.mpr he.left, he.sqE, he.re⟩,
      mem_image.mpr ⟨J, hg (E, J) hi, rfl⟩⟩
  have hc : B.card * 𝓺 ^ (14 * p.U) ≤ 𝓺 ^ (v + u) :=
    (Nat.mul_le_mul_right _ ((card_le_card hs).trans
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))).trans (p.supply F)
  have hc' : (B.card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u) / (𝓺 : ℝ) ^ (14 * p.U) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hc
  refine (sum_le_sum (fun i _ => realRow_le _ _ _ _ _ _ _ (hw i.2) (ξ i))).trans ?_
  rw [sum_const, nsmul_eq_mul, add_assoc m, pow_add]
  refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (𝓺 : ℝ) ^ m)).trans_eq ?_
  ring

theorem gen_estimate {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v m h y f : ℕ} (p : RowParameters D u v m h y f)
    {η τ : ℝ} (h₂ : v + m ≤ h)
    (hη : p.scale ≤ η) (hτ : p.leakage + 1 / (𝓺 : ℝ) ^ (14 * p.U) ≤ τ) :
    GenEstimate u v m h y f η τ := by
  intro F hn hf B Y Z hb w hw ξ
  let P := fun i : Poly × Poly => i.2 ∈ p.exceptionsFor i.1 F
  let S := B.filter (fun i => ¬ P i)
  have hs (i) (hi : i ∈ S) := hb i (mem_filter.mp hi).1
  have ht (i) (hi : i ∈ B.filter P) := hb i (mem_filter.mp hi).1
  have hx := gen_retained p hn hf h₂ hs (fun _ hi => (mem_filter.mp hi).2) hw ξ
  have hy := gen_discarded p ht (fun _ hi => (mem_filter.mp hi).2) hw ξ
  rw [← sum_filter_add_sum_filter_not B P, add_comm]
  have hsum_le : ∑ x ∈ S, onPair F Y Z m y w ξ x +
      ∑ x ∈ B.filter P, onPair F Y Z m y w ξ x ≤
      (S.card * ((𝓺 : ℝ) ^ m * avoid y F * p.scale) + (𝓺 : ℝ) ^ (m + v + u) * p.leakage) +
      (𝓺 : ℝ) ^ (m + v + u) * (1 / (𝓺 : ℝ) ^ (14 * p.U)) := by
    linarith [hx, hy]
  refine hsum_le.trans ?_
  rw [add_assoc, ← mul_add]
  have hv := mul_nonneg (by positivity : 0 ≤ (𝓺 : ℝ) ^ m) (avoid_positive y F).le
  have h1 := mul_le_mul (by exact_mod_cast card_filter_le _ _ : (S.card : ℝ) ≤ B.card)
    (mul_le_mul_of_nonneg_left hη hv) (mul_nonneg hv p.scale_nonneg) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ (𝓺 : ℝ) ^ (m + v + u))
  linarith [h1, h2]

end
end DswCartierPellet

end
