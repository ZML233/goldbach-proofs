import Conjectures.Erdos.Oai14OrderTriple.ClosePrime
import Conjectures.Erdos.Oai14OrderTriple.Closing
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice

/-
SPDX-License-Identifier: Apache-2.0
Reduce the scalar and pair sums of a short profile to four unit bands.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
lemma reduce_four (hN : 4 ≤ N) (f : ℕ → ℝ) (hf : ∀ i, 4 ≤ i → f i = 0) :
    ∑ i : Fin N, f i.val = ∑ i : Fin 4, f i.val := by
  rw [← sum_first hN f]
  exact sum_congr rfl fun i _ => by
    split
    · rfl
    exact hf _ (by omega)

def bandVec (v : ℕ → ℕ) (N : ℕ) (i : Fin N) : ℝ := v i.val

lemma straight_four {v : ℕ → ℕ} (hN : 4 ≤ N) (hv : ∀ i, 4 ≤ i → v i = 0) :
    straight (bandVec v N) = straight (bandVec v 4) := by
  refine reduce_four hN (fun i => (v i:ℝ)*v i *
    (Torus.start (anchor i) - Torus.start (anchor (i+1)))) ?_
  intro i hi
  simp [hv i hi]

lemma bend_four {v : ℕ → ℕ} (hN : 4 ≤ N) (hv : ∀ i, 4 ≤ i → v i = 0) (k : Bool) :
    bend (bandVec v N) k = bend (bandVec v 4) k := by
  refine (reduce_four hN (fun i => ∑ j : Fin N, (v i:ℝ)*v j.val * inc k i j.val)
    (fun i hi => by simp [hv i hi])).trans ?_
  exact sum_congr rfl fun i _ =>
    reduce_four hN (fun j => (v i.val:ℝ)*v j*inc k i.val j)
      fun j hj => by simp [hv j hj]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Exact diagonal-minus-reflected energy for the two-stage order.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
set_option maxHeartbeats 1800000 in
lemma arch_four_D :
    solo (bandVec (shape .D) 4) - duet (bandVec (shape .D) 4) = 2 * arch .D := by
  norm_num [solo,duet,straight,bend,Fin.sum_univ_four,bandVec,shape,inc,rateEnd,endValue,
    anchor,edge,hook,Torus.start,Kummer.offset,Energy.arch,Energy.same,Energy.cross,Energy.reflection,Energy.F,DL,DH,Γ]
  simp (disch := norm_num) only [log_div,log_one]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Exact diagonal-minus-reflected energy for the constant order on three bands.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
set_option maxHeartbeats 1800000 in
lemma arch_four_X :
    solo (bandVec (shape .X) 4) - duet (bandVec (shape .X) 4) = 2 * arch .X := by
  norm_num [solo,duet,straight,bend,Fin.sum_univ_four,bandVec,shape,inc,rateEnd,endValue,
    anchor,edge,hook,Torus.start,Kummer.offset,Energy.arch,Energy.same,Energy.cross,Energy.reflection,Energy.F,X,Γ]
  simp (disch := norm_num) only [log_div,log_one]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The coefficient of the main term is exactly twice the specified archimedean energy.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def diagonal (c : Cover) := solo (bandVec (shape c) 4)
def reflected (c : Cover) := duet (bandVec (shape c) 4)

lemma diagonal_sub : diagonal c - reflected c = 2*arch c := by
  cases c
  · exact arch_four_D
  exact arch_four_X

lemma solo_value (hN : 4 ≤ N) : solo (bandVec (shape c) N) = diagonal c := by
  unfold diagonal solo
  rw [straight_four hN (fun _ h => shape_short c h),bend_four hN (fun _ h => shape_short c h)]

lemma duet_value (hN : 4 ≤ N) : duet (bandVec (shape c) N) = reflected c := by
  unfold reflected duet
  rw [bend_four hN (fun _ h => shape_short c h)]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
One scalar, chosen without the prime or the field, describes the total central energy.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
def beamStream (K : Type) [Field K] [NumberField K] (B : ℕ) : Stream K :=
  fun i _ => beam B i

omit [IsGalois ℚ K] in
lemma beam_support : OnCore B (beamStream K B) := by
  intro i hi
  funext σ
  simp [beamStream,beam,hi.not_gt]

omit [IsGalois ℚ K] in
lemma beam_cut : cut B (beamStream K B) = cut B (totalStream K) := by
  funext i σ
  simp [cut,beamStream,beam,totalStream,i.isLt]

lemma beam_value [IsTotallyComplex K] (hB : 0 < B) (hn : B ≤ N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ (beamStream K B) (beamStream K B) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * traceLimit B := by
  filter_upwards [total_energy hζ hB (fun v => smaller hn (V v))] with Q hQ
  rw [cut_energy hζ hn beam_support]
  change augmented _ _ _ _ (cut B (beamStream K B)) (cut B (beamStream K B)) = _
  rw [beam_cut]
  exact hQ

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The complete central term is the ordinary archimedean form of the Exchange.midpoint.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable (a : Recipe B l Z) (x : UnitsM M)
omit [IsGalois ℚ K] in
lemma mid_plate :
    Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N) = plate (a.central N) univ := by
  funext i σ
  simp only [Exchange.midpoint,Recipe.orders,Recipe.shifts,plate,mem_univ,ite_true,
    Recipe.central,Recipe.atLevel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma mid_real [IsTotallyComplex K] :
    realForm (units N) (Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N))
      (Exchange.midpoint (2*l) (a.orders N) (a.shifts N)) =
      Fintype.card Gal(K/ℚ) * (solo (a.central N) + duet (a.central N)) := by
  rw [mid_plate,full_form]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Exact price of the family midpoint relative to its ordinary archimedean price.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
def centerOrder (K : Type) [Field K] [NumberField K] (a : Recipe B l Z) (N : ℕ) :=
  Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N)

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma center_target : centerOrder K (targetRecipe c hB hZ) N =
    cut N (((2*l : ℕ):ℝ) • beamStream K B) := by
  rw [centerOrder,mid_plate]
  funext i σ
  simp only [plate,mem_univ,ite_true,Recipe.central,target_mid,Nat.cast_mul,cut,
    Pi.smul_apply,smul_eq_mul,beamStream]

include hn in
lemma center_cost (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop,
      blockCost (units N) (augmented V ground hζ Q) (centerOrder K (targetRecipe c hB hZ) N) =
        Fintype.card Gal(K/ℚ) * (((2*l:ℕ):ℝ)^2 * traceLimit B -
          (solo ((targetRecipe c hB hZ).central N) + duet ((targetRecipe c hB hZ).central N))) := by
  filter_upwards [beam_value hζ (show 0 < B by omega) hn V] with Q hQ
  rw [blockCost,centerOrder,mid_real]
  rw [← centerOrder]
  rw [center_target]
  change energy hζ _ _ ⟨N,V,Q⟩ - _ = _
  rw [energy_square,hQ]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Convert the common packet budget and field degree into the scalar count parameters.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : Endowment K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
omit [NeZero B] [IsTotallyComplex K] [IsGalois ℚ K] in
lemma leaf_price (T : LeafMap Z (Portions B Z)) :
    leafBudget K T.tree = Fintype.card Gal(K/ℚ) * ((Z:ℝ)+2*B*(2*Z)) := by
  rw [leafBudget,leaf_count]
  simp [Portions,Index]

omit [IsTotallyComplex K] in
lemma int_degree :
    Module.finrank ℚ K = Fintype.card Gal(K/ℚ) := by
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

lemma cast_le_exp (n : ℕ) : (n:ℝ) ≤ exp n :=
  le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The realized program yields the scalar pressure estimate with all constants displayed.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : Endowment K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
def priced (E : Endowment K) (r : FinPlace K → ℝ)
    (B Z l d₀ j : ℕ) (w : ℝ) (s : Rates) :=
  let e := Fintype.card Gal(K/ℚ)
  e * Sym.index (2*l) * (2*pressure E r - arch E.cover) ≤
    costMain e l d₀ (traceLimit B) (reflected E.cover) (s.costQuota j) +
      matrixError B Z e l j w (s.packetQuota j) (exposure E)

include hb hB hn in
lemma realized_price [NeZero N] (hz : 8*l ≤ s.Z) (hj : j*d₀ = l)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4)) (hc' : Capacity (MonoIdx l) s w)
    (hp : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport) :
    priced E r B Z l d₀ j w s := by
  let a := targetRecipe E.cover hB hz
  let R := chooseRef E.z (2*l)
  obtain ⟨A⟩ := run_districts a hb (R.bases hc) hc' hj
  have he : Depicts (tile (grid N) 0) (a.orders N) E.cover :=
    depicts_shape E.cover (hB.trans hn)
  obtain ⟨V,hV⟩ := price_program (G:=grid N) (u:=0) (E:=E) (T:=T.tree)
    (B:=leafBudget K T.tree) (H₀:=sortSize K) (d:=a.shifts N)
    hζ he R hc A (by positivity) (cast_le_exp (Fintype.card Gal(K/ℚ)))
    (by unfold leafBudget; positivity) (by unfold sortSize; positivity) hp hf
  obtain ⟨Q,hQ,hcQ⟩ := (hV.and (center_cost hζ E.cover hB hz hn V)).exists
  have hs : solo (a.coeff N) = diagonal E.cover := solo_value E.cover (hB.trans hn)
  have hd : duet (a.coeff N) = reflected E.cover := duet_value E.cover (hB.trans hn)
  have he' : Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N) =
      centerOrder K (targetRecipe E.cover hB hz) N := rfl
  unfold units at hcQ
  rw [int_degree,he',hcQ,hs,hd,← count_rows,leaf_price] at hQ
  exact simplify_price rfl (diagonal_sub E.cover) hQ

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The common prime can be chosen before the extension field is specified.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
def leakage (B d M : ℕ) : ℝ := 16*d*B*tailFee B (M-2)

lemma toll_eq (B M d Z : ℕ) :
    toll B M d (2*B*(2*Z)) = leakage B d M * Z := by
  simp only [toll,leakage,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma leakage_zero (B d : ℕ) : Tendsto (leakage B d) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => M-2) atTop atTop := by
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (n+2)).mono fun _ h => by omega
  simpa only [mul_zero] using! ((tailFee_limit B).comp ht).const_mul (16*(d:ℝ)*B)

lemma prime_choice (B d : ℕ) (hη : 0 < η) :
    ∃ M : ℕ, M.Prime ∧ wide M B ∧ leakage B d M ≤ η := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((leakage_zero B d).eventually (gt_mem_nhds hη))
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes (max m (B+2))
  refine ⟨M,hp,?_,(hm M ((le_max_left _ _).trans hM)).le⟩
  have hc : (B:ℝ)+2 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  unfold wide edge
  linarith

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Choose the number of comparisons after the field and make the full scalar charge small.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
lemma choose_depth (C : ℝ) (hη : 0 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ 9*C ≤ η*k := by
  obtain ⟨k,hk⟩ := exists_nat_ge (9*C/η)
  exact ⟨k+1,Nat.succ_pos _,(div_le_iff₀' hη).mp (hk.trans (by simp))⟩

lemma charges_quiet (hw : wide M B) (hc : 0 ≤ C) (hr : 2*Z ≤ k*H)
    (ht : leakage B d M ≤ η) (hη : 0 < η) (hk : 1 ≤ k)
    (hC : 9*C ≤ η*k) (hZ : k*(C+2) ≤ η*Z)
    (hz : 1 ≤ Z) (hkH : k*H ≤ 3*Z) : Quiet (charges hw hc d hr) η := by
  have h : toll B M d (2*B*(2*Z)) ≤ η*Z := by
    rw [toll_eq]
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  refine ⟨hk,?_,h⟩
  exact fee_power hc (by exact_mod_cast hk : (0:ℝ) < k) (Nat.cast_nonneg _)
    (by exact_mod_cast hz) hη.le (by exact_mod_cast hkH) hC hZ h

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Linear load per row when the packet order stays within the selected dyadic range.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
def loadScale (B e k j : ℕ) (x : ℝ) :=
  e * (sampleRates k).packetQuota j * (16+64*B) + 2 * |x|

lemma packet_pos (k j : ℕ) : 0 ≤ (sampleRates k).packetQuota j := by
  unfold Rates.packetQuota Rates.packets
  positivity

lemma loadScale_pos (B e k j : ℕ) (x : ℝ) : 0 ≤ loadScale B e k j x := by
  unfold loadScale
  have := packet_pos k j
  positivity

lemma matrix_load_le (he : 1 ≤ e) (hz : Z ≤ 16*l) (hs : s.k = k) :
    matrixLoad B Z e l (s.packetQuota j) x ≤ e*rows l*l*loadScale B e k j x := by
  subst k
  have hp := packet_pos s.k j
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hv := rows_pos l
  have hz' : (Z:ℝ) ≤ 16*l := by exact_mod_cast hz
  have hb : (Z:ℝ)+2*B*(2*Z) ≤ (16+64*B)*l := by
    linarith only [hz',mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α:=ℝ) B)]
  have hx : x ≤ e * |x| := (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) he')
  unfold matrixLoad loadScale
  rw [show s.packetQuota j = (sampleRates s.k).packetQuota j from rfl,
    Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (e:ℝ) * (rows l * (sampleRates s.k).packetQuota j) * e by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hx (show 0 ≤ rows l * (2*l) by positivity)
  linarith only [h₁,h₂]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Absorb the entire logarithmic matrix error in one share of the target tolerance.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
variable {U : ℝ}

lemma small_matrix (hδ : 0 < δ) (he : 1 ≤ e) (ha : 1 ≤ a)
    (hu : Tall j k U) (hl : j*a^2 = l) (hz : Z ≤ 16*l) (hs : s.k = k)
    (hw : matrixFactor e j (4+U) * loadScale B e k j x ≤ δ*a) :
    matrixError B Z e l j (windowHeight U a) (s.packetQuota j) x ≤ e*rows l*(δ*(l:ℝ)^2) := by
  have h₁ := hu.nonneg
  have h₂ := rows_pos l
  have h₃ := loadScale_pos B e k j x
  have h₄ := matrix_factor_pos e j (show 0 ≤ windowHeight U a by unfold windowHeight; positivity)
  have h₅ := matrix_load_le (x:=x) (B:=B) (j:=j) he hz hs
  have h₆ : (a:ℝ)^2 ≤ l := by
    rw [← hl,Nat.cast_mul,Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hu.jpos)
  refine (mul_le_mul_of_nonneg_left h₅ h₄).trans ?_
  refine (mul_le_mul_of_nonneg_right (matrix_factor_le e j U ha)
    (by positivity : 0 ≤ (e:ℝ)*rows l*l*loadScale B e k j x)).trans ?_
  have hv : matrixFactor e j (4+U) * loadScale B e k j x * a ≤ δ*l := by
    linarith only [mul_le_mul_of_nonneg_left h₆ hδ.le,mul_le_mul_of_nonneg_right hw
      (Nat.cast_nonneg a)]
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (e:ℝ)*rows l*l by positivity)]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Choose the binary layout and then increase the mesh until all catalogue and central costs are valid.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : Endowment K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hp hf hB
lemma dyadic_price {h : ℕ} (hz : 8*l ≤ 2^h-1) (hl : 1 ≤ l) (hj : j*d₀ = l)
    (hw : wide M B) (h₀ : 0 ≤ C) (hr : 2*(2^h-1) ≤ k*H)
    (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4))
    (hc' : Capacity (MonoIdx l) (charges hw h₀ d hr) w) :
    priced E r B (2^h-1) l d₀ j w (charges hw h₀ d hr) := by
  let _ : NeZero (2^h-1) := ⟨by omega⟩
  obtain ⟨L⟩ := leaf_map (Portions B (2^h-1)) h
  obtain ⟨n,hb,hn⟩ := ((all_banks hζ hw L h₀ hr hd hC).and (eventually_ge_atTop B)).exists
  let _ : NeZero n := ⟨by omega⟩
  exact realized_price hζ hB hn hb hz hj hc hc' hp hf

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
After fixing the field, choose the scalar depth and symmetric degree to absorb all errors.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : Endowment K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hζ hp hf hB
lemma field_estimate (hw : wide M B) (hd : Module.finrank ℚ K ≤ d*M)
    (hδ : 0 < δ) (hz : 4*traceLimit B ≤ δ)
    (hj : 1 ≤ j) (hβ : 2 * |reflected E.cover| ≤ δ*j)
    (ht : leakage B d M ≤ tolerance δ j) :
    2*pressure E r ≤ arch E.cover + 8*δ := by
  obtain ⟨C,h₀,hC⟩ := core_quadratic hζ B
  have hη := tolerance_pos hδ j
  obtain ⟨k,hk,hK⟩ := choose_depth C hη
  obtain ⟨U,hU⟩ := exists_tall hj k
  let e := Fintype.card Gal(K/ℚ)
  have he : 1 ≤ e := Fintype.card_pos
  let D := matrixFactor e j (4+U) * loadScale B e k j (exposure E)
  obtain ⟨a,h,H,ha,hl,hL,hL',hr,hr',hc,hD⟩ := choose_sizes hδ hη hk hj C D
  let s := charges hw h₀ d hr
  have hq : Quiet s (tolerance δ j) :=
    charges_quiet hw h₀ hr ht hη hk hK hc (by omega) hr'
  obtain ⟨hw₁,hw₂⟩ := hU.sufficient ha (show s.k = k from rfl)
  have hP := dyadic_price hζ hB hp hf hL hl rfl hw h₀ hr hd hC hw₁ hw₂
  have hR := small_matrix hδ he ha hU rfl hL' (show s.k = k from rfl) hD
  exact four_errors hδ he hl rfl hz hβ (quota_bound hq hδ hL') hR hP

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Choose the cutoff and clipping count, then the prime, before the Galois realization.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : Endowment K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
lemma cutoff_exists (hδ : 0 < δ) : ∃ B : ℕ, 4 ≤ B ∧ 4*traceLimit B ≤ δ := by
  have ht : Tendsto (fun B => 4 * traceLimit B) atTop (𝓝 0) := by
    simpa using trace_zero.const_mul 4
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop 4).and (ht.eventually (gt_mem_nhds hδ))).exists
  exact ⟨B,hB,h.le⟩

lemma clips_exist (c : Cover) (hδ : 0 < δ) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 * |reflected c| ≤ δ*j := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * |reflected c| / δ)
  exact ⟨j+1,Nat.succ_pos _,(div_le_iff₀' hδ).mp (hj.trans (by simp))⟩

theorem suffices_bound (c : Cover) : Completion.Suffices c := by
  intro ε hε d
  let δ := ε/8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨B,hB,hz⟩ := cutoff_exists hδ
  obtain ⟨j,hj,hβ⟩ := clips_exist c hδ
  obtain ⟨M,hp,hw,ht⟩ := prime_choice B d (tolerance_pos hδ j)
  refine ⟨M,hp,?_⟩
  let _ : Fact M.Prime := ⟨hp⟩
  let _ : NeZero B := ⟨by omega⟩
  intro K _ _ _ _ ζ hζ hd
  refine Completion.needed ?_ hε
  intro E hc r ha hf
  rw [← hc] at hβ
  have h := field_estimate hζ hB ha hf hw hd hδ hz hj hβ ht
  exact h.trans_eq (by unfold δ; ring)

end OrderTriple.Realization
end
