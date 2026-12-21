import Conjectures.Erdos.Oai14OrderTriple.Earnings

/-
SPDX-License-Identifier: Apache-2.0
Subtract the affine prediction and the common base price, in per-packet units.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}

def balance (f : (J → ℝ) → ℝ) (b : J → ℝ) (u : J → ℝ) := f u - 𝔼 j, u j * b j

structure Estimate (f : (J → ℝ) → ℝ) (a b : J → ℝ) (H d ε : ℝ) : Prop where
  mono : Monotone f
  convex {x y z : J → ℝ} {t : ℝ} : t ∈ Set.Icc (0:ℝ) 1 →
    (∀ j, z j = (1-t)*x j + t*y j) →
    balance f b z ≤ (1-t)*balance f b x + t*balance f b y
  uniform (t : ℝ) : 0 ≤ t → t ≤ H → |balance f b (fun _ => t)| ≤ ε
  up (x y : J → ℝ) : Respects a y → (∀ j, 0 ≤ x j) → (∀ j, x j ≤ y j) →
    (∀ j, y j ≤ H) → balance f b y ≤ balance f b x + (𝔼 j, (y j - x j)) * d

def measure (C : PriceSystem K) (P : J → Panel K q I) (m : ℕ) (H : ℝ)
    (B : Matrix J J (𝓞 K)) (c : ℝ) (x : J → ℝ) :=
  (C.C.cost (survey P m H B x)-c) / ((q:ℝ)*I.mass*Fintype.card J)

variable [NeZero q] [Nonempty J]
lemma volume_pos (I : Sector) (q : ℕ) [NeZero q] (J : Type) [Fintype J] [Nonempty J] :
    0 < (q:ℝ)*I.mass*Fintype.card J :=
  mul_pos (mul_pos (by exact_mod_cast NeZero.pos q) I.mass_pos) (by exact_mod_cast Fintype.card_pos)

lemma measured_convex (C : PriceSystem K) {x y z : J → ℝ} {c : ℝ}
    (hs : t ∈ Set.Icc (0:ℝ) 1) (he : ∀ j, z j = (1-t)*x j + t*y j) :
    balance (measure C P m H B c) u z ≤
      (1-t)*balance (measure C P m H B c) u x + t*balance (measure C P m H B c) u y := by
  have hi := interpolate (P:=P) (B:=B) (m:=m) (H:=H) C hs (fun j => (he j).le)
  simp only [balance,measure,he,add_mul,mul_assoc (1-t),mul_assoc t,
    Finset.expect_add_distrib,← Finset.mul_expect]
  have hg := div_le_div_of_nonneg_right hi (volume_pos I q J).le
  simp only [div_eq_mul_inv] at hg ⊢
  linarith only [hg]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Convert the total price bound to the common per-packet normalization.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

variable [Nonempty J] [NeZero q]

lemma normalize {s : ℝ} (hs : 0 < s)
    (hh : f y ≤ f x + s * ∑ j, (y j-x j) * (b j + d)) :
    balance (fun w => (f w-c)/(s*Fintype.card J)) b y ≤
    balance (fun w => (f w-c)/(s*Fintype.card J)) b x + (𝔼 j, (y j - x j))*d := by
  have hj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := div_le_div_of_nonneg_right hh (mul_pos hs hj).le
  rw [add_div,mul_div_mul_left _ _ hs.ne',← Fintype.expect_eq_sum_div_card] at hp
  simp only [mul_add,sub_mul,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.expect_mul] at hp
  simp only [balance,sub_div,Finset.expect_sub_distrib]
  linarith only [hp]

lemma Equipped.estimate [DecidableEq J] (eq : Equipped X L P v n m H t d)
    (pr : Profiles) (C : PriceSystem K)
    (hu : ∀ z, 0 ≤ z → z ≤ H →
      |balance (measure C P m H X.mat c) (width X L n m t) (fun _ => z)| ≤ ε) :
    Estimate (measure C P m H X.mat c) X.depth (width X L n m t) H (toll K d) ε where
  mono := fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub (cost_mono C h) le_rfl) (volume_pos I q J).le
  convex := fun ht he => measured_convex C ht he
  uniform := hu
  up := fun x y hd hs hi hy => normalize (f:=fun z => C.C.cost (Hall.survey P m H X.mat z))
    (mul_pos (by exact_mod_cast NeZero.pos q) I.mass_pos) (eq.bound pr C hd hs hi hy)

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Control discrepancy by sweeping from a common lower clipping point.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

variable [Nonempty J]

lemma Estimate.clipped (he : Estimate f a b H d ε) (hx : Respects a x)
    (ht : 0 ≤ t) (hT : t ≤ H) (hh : ∀ j, x j ≤ H) (hb : ∀ j, b j ≤ D) :
    balance f b x ≤ ε + ((𝔼 j, x j)-t)*d +
      (𝔼 j, max (t-x j) 0)*(d+D) := by
  let v j := max (t-x j) 0
  let w j := max (x j) t
  have hw : Respects a w := fun h => max_le_max (hx h) le_rfl
  have hu := he.up (fun _ => t) w hw (fun _ => ht) (fun _ => le_max_right ..)
    (fun j => max_le (hh j) hT)
  have hv (j : J) : w j = x j + v j := by
    unfold w v
    rw [add_max,add_sub_cancel,max_comm,add_zero]
  have hi : (𝔼 j, v j * b j) ≤ (𝔼 j, v j)*D := by
    rw [Finset.expect_mul]
    exact expect_le_expect fun j _ => mul_le_mul_of_nonneg_left (hb j) (le_max_right _ _)
  have hm : f x ≤ f w := he.mono (fun _ => le_max_left ..)
  have hg := (abs_le.mp (he.uniform t ht hT)).2
  simp only [balance,hv,add_mul,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Fintype.expect_const] at hu
  change balance f b x ≤ ε + ((𝔼 j, x j)-t)*d + (𝔼 j, v j)*(d+D)
  unfold balance at hg ⊢
  linarith only [hu,hg,hi,hm]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The exponential moment controls the lower clipping error for every tensor depth.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

open OAI.NumberTheory.Beal.Calibration.Tree
variable [Nonempty J] {g : Rate} {l : ℕ}

lemma Estimate.concentrated (he : Estimate f a b H d ε) (hx : Respects a x)
    (hl : (l:ℝ) ≤ g.r 10000)
    (hc : mgf g x ≤ exp (l * g.r (-10100)))
    (ht : ∀ j, g.r 6000 ≤ x j) (hh : ∀ j, x j ≤ H)
    (hb : ∀ j, b j ≤ D) (hp : 0 ≤ d+D) :
    balance f b x ≤ ε + g.r 6000*d + g.r (-9000000)*(d+D) := by
  have hlo : 0 ≤ (𝔼 j, x j)-g.r 6000 :=
    sub_nonneg.mpr (le_expect univ_nonempty fun j _ => ht j)
  have hhi : (𝔼 j, x j)-g.r 6000 ≤ H :=
    (sub_le_self _ (g.r_pos _).le).trans (expect_le univ_nonempty fun j _ => hh j)
  have h := he.clipped hx hlo hhi hh hb
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (mgf_tail hl hc) hp) _)

def Narrow (g : Rate) (l : ℕ) (u : J → ℝ) :=
  mgf g u ≤ exp (l * g.r (-10100))

lemma narrow_zero (g : Rate) (t : ℝ) : Narrow g 0 (fun _ : J => t) := by
  simp [Narrow,mgf]

lemma Narrow.step [Nonempty A] {u : J → ℝ} {w : A → ℝ}
    (hu : Narrow g l u) (hw : ∀ i, |w i| ≤ g.r 1) : Narrow g (l+1) (paired u w) := by
  unfold Narrow paired
  rw [mgf_product,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
  exact mul_le_mul hu (mgf_small w hw) (expect_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le

lemma Narrow.raised {u : J → ℝ} (hu : Narrow g l u) (d : ℝ) :
    Narrow g l (Tensor.raised d u) := by
  unfold Narrow Tensor.raised
  rw [mgf_shift]
  exact hu

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A coarse two-sided discrepancy bound, uniform under a common shift.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

variable [Nonempty J]

lemma Estimate.coarse (he : Estimate f a b H d ε)
    (ht : 0 ≤ t) (hz : t+z ≤ H)
    (hd : 0 ≤ d) (ha : ∀ j, a j ∈ Set.Icc 0 z) :
    |balance f b (raised t a)| ≤ ε+z*d := by
  have hz' : 0 ≤ z := let ⟨i⟩ := ‹Nonempty J›; (ha i).1.trans (ha i).2
  have hi (j) : t ≤ raised t a j := le_add_of_nonneg_right (ha j).1
  have hj (j) : raised t a j ≤ t+z := add_le_add_right (ha j).2 _
  have h₀ := he.up (fun _ => t) (raised t a) (respects_raised t a) (fun _ => ht) hi
    (fun j => (hj j).trans hz)
  have h₁ := he.up (raised t a) (fun _ => t+z) (fun _ => le_rfl)
    (fun j => ht.trans (hi j)) hj (fun _ => hz)
  have h₂ : (𝔼 j, (raised t a j-t)) ≤ z :=
    expect_le univ_nonempty fun j _ => sub_le_iff_le_add'.mpr (hj j)
  have h₃ : (𝔼 j, (t+z-raised t a j)) ≤ z :=
    expect_le univ_nonempty fun j _ => sub_le_iff_le_add'.mpr (add_le_add_left (hi j) z)
  rw [abs_le]
  constructor
  · linarith only [h₁,(abs_le.mp (he.uniform _ (add_nonneg ht hz') hz)).1,
      mul_le_mul_of_nonneg_right h₃ hd]
  · linarith only [h₀,(abs_le.mp (he.uniform t ht ((le_add_of_nonneg_right hz').trans hz))).2,
      mul_le_mul_of_nonneg_right h₂ hd]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Use convex interpolation toward either endpoint to control the cost of a short common shift.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

variable [Nonempty J]

lemma Estimate.slide (he : Estimate f a b H d ε) {R : ℝ}
    (hR : 0 < R) (h₀ : R ≤ t) (h₁ : t+R+z ≤ H)
    (hd : 0 ≤ d) (ha : ∀ j, a j ∈ Set.Icc 0 z) (hh : h ∈ Set.Icc 0 R) :
    |f (raised (t+h) a) - f (raised t a) - h*(𝔼 i, b i)| ≤
      (h/R)*(2*(ε+z*d)) := by
  let g (s : ℝ) := balance f b (raised s a)
  have hg (s : ℝ) (hs : t-R ≤ s) (hs' : s ≤ t+R) :
      |g s| ≤ ε+z*d := he.coarse (by linarith) (by linarith) hd ha
  have hi := abs_le.mp (hg t (by linarith) (by linarith))
  have hj := abs_le.mp (hg (t+h) (by linarith [hh.1]) (by linarith [hh.2]))
  have hp : h/R ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hh.1 hR.le,(div_le_one hR).mpr hh.2⟩
  have hc (s w : ℝ) : g ((1-h/R)*s + h/R*w) ≤ (1-h/R)*g s + h/R*g w := by
    exact he.convex hp fun j => by unfold raised; ring
  have hf := hc t (t+R)
  have hb := hc (t+h) (t+h-R)
  rw [show (1-h/R)*t+h/R*(t+R) = t+h by field_simp; ring] at hf
  rw [show (1-h/R)*(t+h)+h/R*(t+h-R) = t by field_simp; ring] at hb
  have hl := (abs_le.mp (hg (t+h-R) (by linarith [hh.1]) (by linarith [hh.2]))).2
  have hr := (abs_le.mp (hg (t+R) (by linarith) le_rfl)).2
  have eq : f (raised (t+h) a) - f (raised t a) - h*(𝔼 i, b i) = g (t+h)-g t := by
    simp only [g,balance,raised,add_mul,Finset.expect_add_distrib,← Finset.mul_expect]
    ring
  rw [eq,abs_le]
  constructor
  · linarith only [hb,mul_le_mul_of_nonneg_left hl hp.1,mul_le_mul_of_nonneg_left hj.1 hp.1]
  · linarith only [hf,mul_le_mul_of_nonneg_left hr hp.1,mul_le_mul_of_nonneg_left hi.1 hp.1]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The same cost after a simultaneous permutation of the packet array and test rows.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}

variable {D : TestPrice K}

omit [NumberField K] in
lemma permute_form (e : A ≃ J) (r : J → 𝓞 K) (y : J → Fin q → 𝓞 K) :
    form (fun i => r (e i)) (fun i => y (e i)) = form r y :=
  Fintype.sum_equiv e _ _ fun _ => rfl

lemma permute_price (hc : D.At v κ) (P : J → Panel K q I)
    (B : Matrix J J (𝓞 K)) (u : J → ℝ) (e : A ≃ J) :
    D.cost (survey (P ∘ e) m H (B.submatrix e e) (u ∘ e)) =
      D.cost (survey P m H B u) := by
  have hf : (floorEnv P).IsIso (floorEnv (P ∘ e))
      (Equiv.piCongrLeft (fun j => (P j).X) e).symm := order_iso _ e
  rw [← TestPrice.At.cost_iso hc hf]
  refine TestPrice.At.cost_congr hc fun Z => Read.ext fun W x hx => ?_
  rw [Test.read_pull,World.sees_comap (.of_forall fun _ => hf.local),and_iff_right hx,
    survey_iff,survey_iff]
  refine and_congr ?_ ?_
  · symm
    exact e.surjective.forall
  unfold Sampled
  conv_rhs => rw [e.surjective.forall]
  exact forall_congr' fun i => by
    change W.At (up (u (e i))) (fun a b => form (fun k => B (e i) (e k))
      (fun k => sample P (x a b) (e k))) ↔ _
    simp only [permute_form e]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Additivity of cost over untouched tensor coordinates, including the common prior.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}

variable [DecidableEq A]

lemma slice_price (pr : Profiles) {D : TestPrice K} (hc : D.At v κ)
    (P₀ : J × A → Panel K q I) (u : J × A → ℝ) :
    D.cost (survey P₀ m H (B ⊗ₖ (1 : Matrix A A (𝓞 K))) u) =
      ∑ i, D.cost (survey (slice P₀ i) m H B (fun j => u (j,i))) := by
  refine TestPrice.transferEq hc
    (fun D => D.cost (survey P₀ m H (B ⊗ₖ (1 : Matrix A A (𝓞 K))) u))
    (fun D => ∑ i, D.cost (survey (slice P₀ i) m H B (fun j => u (j,i))))
    (.cost _) (.sum _ fun _ _ => .cost _) ?_
  intro Z
  let _ := pr.laws Z
  rw [← Asymptotic.const_inj (u:=Z.U),Z.const_testPrice,slice_read,map_sum]
  simp only [Z.const_testPrice]
  rw [Read.cost_comap (.of_forall fun _ => cursor_iso P₀),cost_gather]

lemma measure_split (pr : Profiles) (C : PriceSystem K)
    (P₀ : J × A → Panel K q I) (u : J × A → ℝ) (rent : J × A → ℝ) :
    measure C P₀ m H (B ⊗ₖ (1 : Matrix A A (𝓞 K))) (∑ j, rent j) u =
    𝔼 i, measure C (slice P₀ i) m H B (∑ j, rent (j,i)) (fun j => u (j,i)) := by
  simp only [measure,Fintype.expect_eq_sum_div_card,← Finset.sum_div,Finset.sum_sub_distrib,
    slice_price pr C.C_transfer,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  rw [sum_comm (f:=fun j i => rent (j,i)),← div_mul_eq_div_div]
  simp only [mul_assoc]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Invariance of the normalized discrepancy under reindexing, with a separate base term per column.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}

def gap (C : PriceSystem K) (P : J → Panel K q I) (m : ℕ) (H : ℝ) (B : Matrix J J (𝓞 K))
    (rent b u : J → ℝ) := balance (measure C P m H B (∑ j, rent j)) b u

lemma gap_reindex (C : PriceSystem K) (P : J → Panel K q I) (B : Matrix J J (𝓞 K))
    (rent b u : J → ℝ) (e : A ≃ J) :
    gap C (P ∘ e) m H (B.submatrix e e) (rent ∘ e) (b ∘ e) (u ∘ e) =
    gap C P m H B rent b u := by
  rw [gap,gap,balance,balance,measure,measure,permute_price C.C_transfer P B u e,
    Fintype.card_congr e,Fintype.sum_equiv e (rent ∘ e) rent (fun _ => rfl)]
  congr 1
  exact Fintype.expect_equiv e _ _ fun _ => rfl

lemma gap_congr (C : PriceSystem K) {Q : A → Panel K q I} {N : Matrix A A (𝓞 K)}
    {p b : J → ℝ} {p' b' : A → ℝ} {u' : A → ℝ} (e : A ≃ J)
    (hp : ∀ x, Q x = P (e x)) (hb : ∀ x y, N x y = B (e x) (e y))
    (hr : ∀ x, p' x = p (e x)) (hl : ∀ x, b' x = b (e x)) (hu : ∀ x, u' x = u (e x)) :
    gap C Q m H N p' b' u' = gap C P m H B p b u := by
  rw [← gap_reindex C P B p b u e,show Q = P ∘ e from funext hp,
    show N = B.submatrix e e from Matrix.ext hb,show p' = p ∘ e from funext hr,
    show b' = b ∘ e from funext hl,show u' = u ∘ e from funext hu]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Discrepancy is averaged over the independent groups of a basal extension.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

lemma gap_split [DecidableEq A] (pr : Profiles) (C : PriceSystem K)
    (P₀ : J × A → Panel K q I) (r b u : J × A → ℝ) :
    gap C P₀ m H (B ⊗ₖ (1 : Matrix A A (𝓞 K))) r b u =
      𝔼 i, gap C (slice P₀ i) m H B (fun j => r (j,i))
        (fun j => b (j,i)) (fun j => u (j,i)) := by
  simp only [gap,balance,measure_split pr C,Finset.expect_sub_distrib]
  rw [← univ_product_univ,expect_product,expect_comm]

lemma gap_move [Nonempty J] [NeZero q] {r s : J → ℝ} {Q : J → Panel K q I}
    (C : PriceSystem K)
    (h : C.C.cost (survey P m H B u) - ∑ j, r j ≤
      C.C.cost (survey Q m H B u) - ∑ j, s j + ∑ _ : J, q*I.mass*ε) :
    gap C P m H B r b u ≤ gap C Q m H B s b u + ε := by
  apply sub_le_iff_le_add'.mp
  unfold gap balance measure
  rw [sub_sub_sub_cancel_right,← sub_div,div_le_iff₀ (volume_pos I q J)]
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h]

lemma gap_const (C : PriceSystem K) (P : J → Panel K q I)
    (m : ℕ) (H : ℝ) (B : Matrix J J (𝓞 K)) (r b : J → ℝ) (t : ℝ) :
    gap C P m H B r b (fun _ => t) =
      measure C P m H B (∑ j, r j) (fun _ => t) - t*(𝔼 j, b j) := by
  simp only [gap,balance,← Finset.mul_expect]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Derive the uniform comparison from independent packet prices and a mean-width identity.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}
variable {L : Register K J α} {M : Register K A β}
  {start : J → ℝ} {E : Bill Z.series (floorEnv P)}
variable {f : (J → ℝ) → ℝ} {a b x y : J → ℝ} {ε c D z : ℝ}

structure Quoted (C : PriceSystem K) (P : J → Panel K q I) (m : ℕ) (H : ℝ)
    (p b : J → ℝ) (ε : ℝ) : Prop where
  individual (j : J) (s : ℝ) : 0 ≤ s → s ≤ H →
    |C.C.cost ((P j).inspect m s H) - p j - q*I.mass*(s*b j)| ≤ q*I.mass*ε

lemma uniform_total (pr : Profiles) (O : PriceSystem K) (P : J → Panel K q I)
    (h : Function.Injective B.mulVec) :
    O.C.cost (survey P m H B (fun _ => t)) = ∑ j, O.C.cost ((P j).inspect m t H) := by
  rw [← split_price (m:=m) (H:=H) pr O.C_transfer P (fun _ => t)]
  exact TestPrice.At.cost_congr O.C_transfer (uniform_read P h)

variable {p : J → ℝ} {O : PriceSystem K} [NeZero q] [Nonempty J] [DecidableEq J]

lemma Quoted.uniform (hq : Quoted O P m H p b ε) (pr : Profiles) (hu : IsUnit B)
    (he : (𝔼 j, a j) = 𝔼 j, b j) (ht : 0 ≤ t) (hh : t ≤ H) :
    |gap O P m H B p a (fun _ => t)| ≤ ε := by
  have hd : 0 < (q:ℝ)*I.mass := mul_pos (by exact_mod_cast NeZero.pos q) I.mass_pos
  have hx (j : J) :
      |(O.C.cost ((P j).inspect m t H)-p j)/(q*I.mass) - t*b j| ≤ ε := by
    rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm ε]
    exact hq.individual j t ht hh
  have hy := (abs_expect_le univ
    (fun j => (O.C.cost ((P j).inspect m t H)-p j)/(q*I.mass) - t*b j)).trans
    (expect_le univ_nonempty (fun j _ => hx j))
  rw [gap_const,he,measure,uniform_total pr O P (Matrix.mulVec_injective_of_isUnit hu)]
  rw [expect_sub_distrib,← Finset.mul_expect,Fintype.expect_eq_sum_div_card,← sum_div,
    sum_sub_distrib,← div_mul_eq_div_div] at hy
  exact hy

lemma Equipped.ready (eq : Equipped X L P v n m H t d) (pr : Profiles)
    (hq : Quoted O P m H p b ε)
    (he : (𝔼 j, width X L n m t j) = 𝔼 j, b j) :
    Estimate (measure O P m H X.mat (∑ j, p j)) X.depth
      (width X L n m t) H (toll K d) ε :=
  eq.estimate pr O (fun _ => hq.uniform pr eq.valid.unit he)

end OrderTriple.Tensor
end
