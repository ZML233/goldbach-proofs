import Conjectures.Erdos.Oai14OrderTriple.Carry
import Conjectures.Erdos.Oai14OrderTriple.Deductions
import Conjectures.Erdos.Oai14OrderTriple.ShortRows
import Conjectures.Erdos.Oai14OrderTriple.Symmetric
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous translation of two branches preserves their contact at any two shifts.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (F : Fontaine p)
omit [IsGalois ℚ K] in
lemma twist_eq (m n : ℕ) (g : Gal(K/ℚ)) : Relabel.twist F m m g = Relabel.twist F n n g := by
  have e (m : ℕ) : ((F.frob m).trans (F.frob m).symm).toRingHom =
      RingHom.id F.A := by ext a; exact (F.frob m).symm_apply_apply a
  rw [Relabel.twist,Relabel.twist,e,e]

lemma norm_le (m n : ℕ) (g : Gal(K/ℚ)) (σ τ : Branch p K) :
    ‖F.ev m (act g σ) (F.eta n (act g τ))‖ ≤ ‖F.ev m σ (F.eta n τ)‖ := by
  change ‖F.ev m (σ.comp g.toAlgHom.toRingHom) _‖ ≤ _
  rw [← ev_twist F m m g σ]
  apply F.norm_ev_le_of_dvd
  rw [twist_eq F m n]
  exact (F.kernel ..).mp ((ev_twist F n n g τ _).trans (F.ev_eta n (act g τ)))

lemma link_invariant (m n : ℕ) (g : Gal(K/ℚ)) (σ τ : Branch p K) :
    (F.prism K).link (m,act g σ) (n,act g τ) =
      (F.prism K).link (m,σ) (n,τ) := by
  have h := norm_le F m n g.symm (act g σ) (act g τ)
  have he (υ : Branch p K) : act g.symm (act g υ) = υ := (act g).symm_apply_apply υ
  rw [he,he] at h
  change -log ‖F.ev m (act g σ) (F.eta n (act g τ))‖ / (p.val:ℝ)^m =
    -log ‖F.ev m σ (F.eta n τ)‖ / (p.val:ℝ)^m
  rw [le_antisymm (norm_le F m n g σ τ) h]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A sharp local bound from the product of all nontrivial root differences.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable {a b : ℂ_[p]}

lemma unity_norm (hM : 0 < M) (ha : a^M = 1) : ‖a‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hM.ne').mp
  rw [← norm_pow,ha,norm_one,one_pow]

lemma pow_diff (ha : ‖a‖ = 1) (n : ℕ) : ‖1-a^n‖ ≤ ‖1-a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show 1-a^n*a = 1-a^n+a^n*(1-a) from by ring]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    exact max_le ih (by rw [norm_mul,norm_pow,ha,one_pow,one_mul])

lemma prod_diff (ha : IsPrimitiveRoot a (n+1)) :
    ‖((n+1:ℕ):ℂ_[p])‖ ≤ ‖1-a‖ ^ n := by
  rw [Nat.cast_add,Nat.cast_one,← ha.prod_one_sub_pow_eq_order,norm_prod]
  exact (prod_le_prod₀ (f:=fun i => ‖1-a^(i+1)‖)
    (g:=fun _ => ‖1-a‖) (s:=range n)
      (fun _ _ => norm_nonneg _) (fun i _ => pow_diff (unity_norm (Nat.succ_pos n) ha.pow_eq_one) _)).trans_eq (by simp)

lemma norm_prime (p : Nat.Primes) (hp : M.Prime) :
    -log ‖(M:ℂ_[p])‖ = (if p.val = M then log M else 0) := by
  split
  next h => subst M; rw [cp_norm_p,log_inv,neg_neg]
  next h =>
    have he := Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_primes p.prop hp |>.mpr h)
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap',he,log_one,neg_zero]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
All primitive powers occur, with equal multiplicity, in the Galois action.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M)
abbrev UnitsM (M : ℕ) := (ZMod M)ˣ
def project (hζ : IsPrimitiveRoot ζ M) := hζ.autToPow ℚ
def shade (hζ : IsPrimitiveRoot ζ M) (σ : Gal(K/ℚ)) := (project hζ σ)⁻¹

lemma project_onto : Function.Surjective (project hζ) := by
  intro u
  let a := (u:ZMod M).val
  have h₀ := Polynomial.cyclotomic.irreducible_rat (NeZero.pos M)
  have h₁ := hζ.pow_of_coprime a (ZMod.val_coe_unit_coprime u)
  have he : IsConjRoot ℚ (ζ^a) ζ :=
    (h₁.minpoly_eq_cyclotomic_of_irreducible h₀).symm.trans
      (hζ.minpoly_eq_cyclotomic_of_irreducible h₀)
  obtain ⟨σ,hσ⟩ := he.exists_algEquiv
  refine ⟨σ,Units.ext (ZMod.val_injective M ?_)⟩
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((hζ.autToPow_spec ℚ σ).trans hσ)

lemma shade_onto : Function.Surjective (shade hζ) := by
  intro u
  obtain ⟨σ,hσ⟩ := project_onto hζ u⁻¹
  exact ⟨σ,by rw [shade,hσ,inv_inv]⟩

omit [IsGalois ℚ K] in
lemma shade_mul (σ τ : Gal(K/ℚ)) :
    shade hζ (σ*τ) = shade hζ σ * shade hζ τ := by simp [shade,mul_comm]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The contact capacity for a single class at the exceptional prime.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M)
variable {a b : ℂ_[p]}
lemma root_bound (ha : a^M = 1) (hb : b^M = 1) (hne : a ≠ b) :
    -log ‖a-b‖ ≤ (if p.val = M then log M else 0) / (M-1:ℝ) := by
  have hp : Nat.Prime M := Fact.out
  have h₀ : a ≠ 0 := by rintro rfl; rw [zero_pow hp.ne_zero] at ha; exact zero_ne_one ha
  have hz : IsPrimitiveRoot (b/a) M := isPrimitiveRoot_of_mem_nthRootsFinset hp
    ((Polynomial.mem_nthRootsFinset hp.pos _).mpr (by rw [div_pow,hb,ha,div_one]))
      (mt (div_eq_one_iff_eq h₀).mp hne.symm)
  have h : ‖(M:ℂ_[p])‖ ≤ ‖1-b/a‖^(M-1) := by
    cases M with
    | zero => exact (Nat.not_prime_zero hp).elim
    | succ n => exact prod_diff hz
  rw [one_sub_div h₀,norm_div,unity_norm hp.pos ha,div_one] at h
  have he := log_le_log (by exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h
  rw [log_pow,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at he
  rw [← norm_prime _ hp,le_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast hp.one_lt))]
  linarith

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Contacts normalized to a row in the group algebra of the Galois group.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
def crank : Gal(K/ℚ) ≃ Branch v.resPrime K :=
  Equiv.ofBijective (emb v) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj v,?_⟩
    rw [NumberField.Embeddings.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])

def force (m n : ℕ) (σ τ : Gal(K/ℚ)) :=
  (v.resPrime.val:ℝ)^m * P.link (m,emb v σ) (n,emb v τ)

omit [IsGalois ℚ K] in
lemma force_nn (m n : ℕ) : 0 ≤ force v P m n σ τ :=
  mul_nonneg (by positivity) (P.w_nonneg ..)

lemma force_total (hm : n < m) :
    ∑ τ, force v P m n σ τ = log v.resPrime.val := by
  rw [show (∑ τ, force v P m n σ τ) = (v.resPrime.val:ℝ)^m *
    ∑ ρ, P.link (m,emb v σ) (n,ρ) from by rw [← (crank v).sum_comp,mul_sum]; rfl,
    P.link_total hm]
  change _ * (log v.resPrime.val / (v.resPrime.val:ℝ)^m) = _
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero))

lemma translate (m n : ℕ) (g : Gal(K/ℚ)) :
    force v (F.prism K) m n (g*σ) (g*τ) = force v (F.prism K) m n σ τ := by
  have he (σ : Gal(K/ℚ)) : emb v (g*σ) = act g.symm (emb v σ) := by
    ext x
    rfl
  rw [force,force,he,he,link_invariant]

lemma same_shift (m : ℕ) :
    force v (F.prism K) m m σ τ = force v (F.prism K) 0 0 σ τ := by
  have h := link_shift F m (1 : Gal(K/ℚ)) (emb v σ) (emb v τ)
  have he (b : Branch v.resPrime K) : act 1 b = b := by ext; rfl
  rw [he,he] at h
  rw [force,force,h,pow_zero,one_mul,mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero))]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Bounding a row sum over an entire cyclotomic fibre.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
def classMass (hζ : IsPrimitiveRoot ζ M) (m n : ℕ) (σ : Gal(K/ℚ)) (u : UnitsM M) :=
  ∑ τ with shade hζ τ = u, force v P m n σ τ

omit [IsGalois ℚ K] in
lemma root_value (σ : Gal(K/ℚ)) :
    emb v σ ζ = emb v 1 (ζ^(shade hζ σ:ZMod M).val) := by
  rw [show (shade hζ σ:ZMod M) = (project hζ σ⁻¹:ZMod M) by rw [shade,map_inv],project,
    hζ.autToPow_spec ℚ σ⁻¹]
  rfl

lemma class_bound (m k : ℕ)
    (h : (shade hζ σ:ZMod M) ≠ (v.resPrime.val:ZMod M)^m * u.val) :
    classMass v P hζ (k+m) k σ u ≤
      (if v.resPrime.val = M then log M else 0) / (M-1:ℝ) := by
  let z := emb v 1 (ζ^u.val.val)
  have hz : z^M = 1 := by unfold z; rw [← map_pow,pow_right_comm,hζ.pow_eq_one,one_pow,map_one]
  have hne : emb v σ ζ ≠ z^(v.resPrime.val^m) := by
    rw [root_value v hζ,show z = emb v 1 (ζ^u.val.val) from rfl,← map_pow,← pow_mul,Quadratic.power_period hζ
      (u.val.val * v.resPrime.val^m)]
    intro e
    have ee := ZMod.val_injective M (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      ((emb v 1).injective e))
    exact h (by simpa [mul_comm] using ee)
  let a : 𝓞 K := ⟨ζ,hζ.isIntegral (NeZero.pos _)⟩
  let S := univ.filter (fun τ => shade hζ τ = u)
  have hu : ∀ τ ∈ S.image (crank v), τ a = z := by
    intro ρ hρ
    obtain ⟨τ,hτ,rfl⟩ := mem_image.mp hρ
    change emb v τ ζ = _
    rw [root_value v hζ,(mem_filter.mp hτ).2]
  have hl := P.link_group (k:=k) a (unity_norm (NeZero.pos M) hz).le hu hne
  rw [sum_image (crank v).injective.injOn] at hl
  have he := v.resPrime.prop.pos
  rw [classMass,show (∑ τ with shade hζ τ = u, force v P (k+m) k σ τ) =
      (v.resPrime.val:ℝ)^(k+m)*∑ τ ∈ S, P.link (k+m,emb v σ) (k,crank v τ) by rw [mul_sum];rfl]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  rw [mul_div_cancel₀ _ (by positivity)]
  exact root_bound (a:=emb v σ ζ) (by rw [← map_pow,hζ.pow_eq_one,map_one])
    (by rw [pow_right_comm,hz,one_pow]) hne

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Ramified off-diagonal rows saturate the capacity of every cyclotomic fibre.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
lemma row_total (hm : 0 < m) (k : ℕ) :
    ∑ u, classMass v P hζ (k+m) k σ u = log v.resPrime.val := by
  rw [← force_total v P σ (show k < k+m by omega),← sum_fiberwise univ (shade hζ)]
  rfl

omit [IsGalois ℚ K] in
lemma class_nn (m k : ℕ) (u : UnitsM M) :
    0 ≤ classMass v P hζ m k σ u :=
  sum_nonneg fun _ _ => force_nn .. 

lemma class_zero (hp : v.resPrime.val ≠ M) (m k : ℕ)
    (h : (shade hζ σ:ZMod M) ≠ (v.resPrime.val:ZMod M)^m * u.val) :
    classMass v P hζ (k+m) k σ u = 0 := by
  have he := class_bound v P σ hζ m k h
  rw [ite_eq_right hp,zero_div] at he
  exact he.antisymm (class_nn ..)

lemma count_units (M : ℕ) [Fact M.Prime] :
    (Fintype.card (UnitsM M):ℝ) = (M:ℝ)-1 := by
  unfold UnitsM
  rw [ZMod.card_units,Nat.cast_sub (Fact.out : M.Prime).one_lt.le,Nat.cast_one]

lemma ramified (hp : v.resPrime.val = M) (hm : 0 < m) (k : ℕ) (u : UnitsM M) :
    classMass v P hζ (k+m) k σ u = log M / (M-1:ℝ) := by
  have ht (w : UnitsM M) (_ : w ∈ univ) :
      classMass v P hζ (k+m) k σ w ≤ log M / (M-1:ℝ) := by
    have he := class_bound v P σ hζ m k (u:=w)
    rw [ite_eq_left hp] at he
    apply he
    rw [hp,ZMod.natCast_self,zero_pow hm.ne',zero_mul]
    exact Units.ne_zero _
  apply (sum_eq_sum_iff_of_le ht).mp _ u (mem_univ u)
  rw [row_total v P σ hζ hm,hp,sum_const,card_univ,nsmul_eq_mul,count_units,mul_div_cancel₀]
  have h : (1:ℝ) < M := by exact_mod_cast (Fact.out : M.Prime).one_lt
  exact (sub_pos.mpr h).ne'

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The pushforward of a high row is evaluation at the divided residue, or uniform averaging.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
def extend (g : UnitsM M → ℝ) (z : ZMod M) :=
  if h : z = 0 then (∑ u, g u)/((M:ℝ)-1) else g (Units.mk0 z h)

lemma extend_zero (g : UnitsM M → ℝ) : extend g 0 = (∑ u, g u)/((M:ℝ)-1) :=
  by simp [extend]

lemma extend_coe (g : UnitsM M → ℝ) (u : UnitsM M) : extend g u.val = g u := by
  unfold extend
  split
  · next h => exact (u.ne_zero h).elim
  exact congrArg g (Units.ext rfl)

omit [IsGalois ℚ K] in
lemma weighted_classes (m k : ℕ) (g : UnitsM M → ℝ) :
    ∑ τ, force v P m k σ τ * g (shade hζ τ) = ∑ u, classMass v P hζ m k σ u * g u := by
  rw [← sum_fiberwise univ (shade hζ)]
  refine sum_congr rfl fun u _ => ?_
  rw [classMass,sum_mul]
  exact sum_congr rfl fun τ h => by rw [(mem_filter.mp h).2]

lemma row_read (hm : 0 < m) (k : ℕ) (g : UnitsM M → ℝ) :
    ∑ τ, force v P (k+m) k σ τ * g (shade hζ τ) =
      log v.resPrime.val * extend g ((shade hζ σ).val / (v.resPrime.val:ZMod M)^m) := by
  rw [weighted_classes]
  by_cases hp : v.resPrime.val = M
  · simp only [ramified v P σ hζ hp hm k,hp,ZMod.natCast_self,zero_pow hm.ne',
      div_zero,extend_zero,← mul_sum]
    ring
  rw [← row_total v P σ hζ hm k,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases he : (shade hζ σ:ZMod M) = (v.resPrime.val:ZMod M)^m * u.val
  · have h₀ : (v.resPrime.val:ZMod M) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff ..).mp
        (fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : M.Prime) v.resPrime.prop).mp h).symm)
    rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ h₀),extend_coe]
  rw [class_zero v P σ hζ hp m k he,zero_mul,zero_mul]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Reverse the row by an involution and recover multiplication of the cyclotomic label.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
def flipAt {G : Type} [Group G] (g : G) : Equiv.Perm G where
  toFun x := g*x⁻¹*g
  invFun x := g*x⁻¹*g
  left_inv x := by group
  right_inv x := by group

lemma extend_flip (g : UnitsM M → ℝ) (u : UnitsM M) (z : ZMod M) :
    extend (g ∘ flipAt u) (u.val/z) = extend g (z*u.val) := by
  by_cases hz : z = 0
  · rw [hz,div_zero,zero_mul,extend_zero,extend_zero]
    exact congrArg (· / ((M:ℝ)-1)) (Equiv.sum_comp (flipAt u) g)
  let t := Units.mk0 z hz
  rw [show u.val / z = (u/t).val by simp [t,div_eq_mul_inv],
    show z*u.val = (t*u).val from rfl,extend_coe,extend_coe]
  exact congrArg g (show u*(u/t)⁻¹*u = t*u by simp [div_eq_mul_inv,mul_comm])

omit [IsGalois ℚ K] in
lemma shade_flip : shade hζ (flipAt σ τ) = flipAt (shade hζ σ) (shade hζ τ) := by
  simp only [flipAt,Equiv.coe_fn_mk,shade_mul]
  rw [show shade hζ τ⁻¹ = (shade hζ τ)⁻¹ by rw [shade,map_inv,shade]]

lemma column_read (hm : 0 < m) (k : ℕ) (g : UnitsM M → ℝ) :
    ∑ τ, force v (F.prism K) (k+m) k τ σ * g (shade hζ τ) =
      log v.resPrime.val * extend g ((v.resPrime.val:ZMod M)^m * (shade hζ σ).val) := by
  rw [← extend_flip,← row_read v (F.prism K) σ hζ hm k (g ∘ flipAt (shade hζ σ)),
    ← Equiv.sum_comp (flipAt σ)]
  refine sum_congr rfl fun τ _ => ?_
  rw [shade_flip,Function.comp_apply]
  have h := translate v F σ τ (k+m) k (σ*τ⁻¹)
  rw [inv_mul_cancel_right] at h
  exact congrArg (· * g (flipAt (shade hζ σ) (shade hζ τ))) h

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Equal-shift class totals are symmetric under interchange of the two fibres.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
omit [IsGalois ℚ K] in
lemma force_sym (m : ℕ) : force v P m m σ τ = force v P m m τ σ := by
  rw [force,force,P.link_comm]

def turn {G : Type} [Group G] (a b : G) : G ≃ G where
  toFun x := b*x⁻¹*a
  invFun x := a*x⁻¹*b
  left_inv x := by group
  right_inv x := by group

lemma mass_sym :
    classMass v (F.prism K) hζ 0 0 σ (shade hζ τ) =
    classMass v (F.prism K) hζ 0 0 τ (shade hζ σ) := by
  unfold classMass
  rw [sum_filter,sum_filter]
  refine Fintype.sum_equiv (turn σ τ) _ _ fun x => ?_
  have he : shade hζ (turn σ τ x) = shade hζ σ ↔ shade hζ x = shade hζ τ := by
    change shade hζ (τ*x⁻¹*σ) = _ ↔ _
    rw [shade_mul,shade_mul,show shade hζ x⁻¹ = (shade hζ x)⁻¹ by rw [shade,map_inv,shade],
      mul_eq_right, mul_inv_eq_one,eq_comm]
  have h := translate v F x σ 0 0 (τ*x⁻¹)
  rw [inv_mul_cancel_right,force_sym v _ x σ] at h
  exact if_congr he.symm h.symm rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Counting solutions in each fibre of the restriction to roots of unity.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
def multiplicity (hζ : IsPrimitiveRoot ζ M) (u : UnitsM M) :=
  (univ.filter fun σ => shade hζ σ = u).card

lemma constant_fibres (u u' : UnitsM M) :
    multiplicity hζ u = multiplicity hζ u' := by
  obtain ⟨g,hg⟩ := shade_onto hζ (u'/u)
  unfold multiplicity
  have he (σ : Gal(K/ℚ)) : shade hζ (g*σ) = u' ↔ shade hζ σ = u := by
    rw [shade_mul,hg]
    exact ⟨fun h => mul_left_cancel (h.trans (div_mul_cancel u' u).symm),
      fun h => by rw [h,div_mul_cancel]⟩
  apply card_equiv (Equiv.mulLeft g)
  intro σ
  simp only [mem_filter,mem_univ,true_and,Equiv.coe_mulLeft,he]

lemma multiplicity_pos (u : UnitsM M) : 0 < multiplicity hζ u := by
  obtain ⟨g,hg⟩ := shade_onto hζ u
  exact card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩

lemma sum_classes (g : UnitsM M → ℝ) :
    ∑ σ, g (shade hζ σ) = multiplicity hζ 1 * ∑ u, g u := by
  rw [← sum_fiberwise univ (shade hζ),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← constant_fibres hζ u 1,multiplicity,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun σ h => by rw [(mem_filter.mp h).2]

include hζ in
lemma degree_eq : (Module.finrank ℚ K:ℝ) = multiplicity hζ 1 * ((M:ℝ)-1) := by
  have h := sum_classes hζ (fun _ => 1)
  rw [sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
    count_units,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at h
  exact h

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Complete the symmetric same-shift matrix between distinct fibres to the maximal row sums.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
def cap (M : ℕ) := if v.resPrime.val = M then log M else 0

def bump (hζ : IsPrimitiveRoot ζ M) (σ : Gal(K/ℚ)) (u : UnitsM M) :=
  if shade hζ σ = u then 0 else
    (cap v M / ((M:ℝ)-1) - classMass v (F.prism K) hζ 0 0 σ u) / multiplicity hζ 1

def spring (hζ : IsPrimitiveRoot ζ M) (σ τ : Gal(K/ℚ)) :=
  force v (F.prism K) 0 0 σ τ + bump v F hζ σ (shade hζ τ)

lemma spring_sym : spring v F hζ σ τ = spring v F hζ τ σ := by
  rw [spring,spring,force_sym v _ σ τ,bump,bump,mass_sym]
  exact congrArg (_ + ·) (if_congr eq_comm rfl rfl)

lemma spring_ge : force v (F.prism K) 0 0 σ τ ≤ spring v F hζ σ τ := by
  refine le_add_of_nonneg_right ?_
  rw [bump]
  split
  · exact le_rfl
  next h =>
    refine div_nonneg (sub_nonneg.mpr (class_bound v _ σ hζ 0 0 ?_)) (by positivity)
    rw [pow_zero,one_mul]
    exact mt Units.ext h

lemma spring_fibre (u : UnitsM M) (h : shade hζ σ ≠ u) :
    ∑ τ with shade hζ τ = u, spring v F hζ σ τ = cap v M / ((M:ℝ)-1) := by
  unfold spring
  rw [sum_add_distrib]
  have ht : ∀ τ ∈ univ.filter (fun τ => shade hζ τ = u),
      bump v F hζ σ (shade hζ τ) = bump v F hζ σ u :=
    fun τ h => by rw [(mem_filter.mp h).2]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,bump,ite_eq_right h,← constant_fibres hζ u 1]
  have hs : 0 < (multiplicity hζ u:ℝ) := by exact_mod_cast multiplicity_pos hζ u
  change classMass v (F.prism K) hζ 0 0 σ u + (multiplicity hζ u:ℝ) * _ = _
  rw [mul_div_cancel₀ _ hs.ne',add_sub_cancel]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The common row sum at one shift is the discriminant contribution per embedding.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
def levy := (F.prism K).diag 0 / (Module.finrank ℚ K:ℝ)

lemma force_equal (m : ℕ) :
    ∑ τ, force v (F.prism K) m m σ τ = 2 * levy v F := by
  simp only [same_shift v F σ _ m]
  conv_lhs => arg 2; ext τ; rw [force,pow_zero,one_mul]
  rw [levy,← mul_div_assoc,eq_div_iff (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'),mul_comm]
  have h := coeta_uniform F 0 (emb v σ)
  rw [NumberField.Embeddings.card,Prism.coeta_sum,← (crank v).sum_comp] at h
  exact h

lemma levy_nonneg : 0 ≤ levy v F := by
  have h := force_equal v F 1 0
  linarith only [h,sum_nonneg (s:=univ) (fun τ _ => force_nn v (F.prism K) 1 τ 0 0)]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The augmented contact acts on a cyclotomic profile by subtracting its mean.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
variable [Fact M.Prime] (hζ : IsPrimitiveRoot ζ M) {u : UnitsM M}
def drift (hζ : IsPrimitiveRoot ζ M) (f : Gal(K/ℚ) → ℝ) (σ : Gal(K/ℚ)) :=
  ∑ τ, spring v F hζ σ τ * (f σ - f τ)

lemma same_read (g : UnitsM M → ℝ) :
    drift v F hζ (g ∘ shade hζ) σ = cap v M * (g (shade hζ σ) - extend g 0) := by
  have he (u : UnitsM M) (_ : u ∈ univ) :
      ∑ τ with shade hζ τ = u, spring v F hζ σ τ *
        ((g ∘ shade hζ) σ - (g ∘ shade hζ) τ) =
      cap v M/((M:ℝ)-1) * (g (shade hζ σ) - g u) := by
    simp only [Function.comp_apply]
    have ht : ∀ τ ∈ univ.filter (fun τ => shade hζ τ = u),
        spring v F hζ σ τ * (g (shade hζ σ) - g (shade hζ τ)) =
        spring v F hζ σ τ * (g (shade hζ σ) - g u) :=
      fun τ h => by rw [(mem_filter.mp h).2]
    rw [sum_congr rfl ht,← sum_mul]
    by_cases h : shade hζ σ = u
    · simp [h]
    rw [spring_fibre v F σ hζ u h]
  have h : (1:ℝ) < M := by exact_mod_cast (Fact.out : M.Prime).one_lt
  have hn := (sub_pos.mpr h).ne'
  rw [drift,← sum_fiberwise univ (shade hζ),sum_congr rfl he,← mul_sum,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,count_units,extend_zero]
  field_simp

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Only finitely many primes can carry same-shift contact.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
variable (v : FinPlace K) (P : Prism v.resPrime K) (F : Fontaine v.resPrime)
  (σ τ : Gal(K/ℚ))
omit [IsGalois ℚ K] in
lemma separates (h : σ ≠ τ) : ∃ a : 𝓞 K, σ.symm a ≠ τ.symm a := by
  by_contra! he
  apply h
  apply inv_injective
  ext x
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  change σ.symm (_ / _) = τ.symm (_ / _)
  rw [map_div₀,map_div₀,show σ.symm (algebraMap (𝓞 K) K a) = _ from he a,
    show σ.symm (algebraMap (𝓞 K) K b) = _ from he b]

omit [IsGalois ℚ K] in
lemma eventual_zero :
    ∀ᶠ v : FinPlace K in cofinite, ∀ P : Prism v.resPrime K,
      force v P 0 0 σ τ = 0 := by
  by_cases h : σ = τ
  · subst τ
    exact Eventually.of_forall fun _ _ => by simp [force]
  obtain ⟨a,ha⟩ := separates σ τ h
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr ha))] with v hv P
  have hl : ‖emb v σ a - emb v τ a‖ = 1 := by
    change ‖emb v 1 (σ.symm a) - emb v 1 (τ.symm a)‖ = 1
    rw [← map_sub,Jets.emb_apply]
    change v.abv (σ.symm a-τ.symm a) = 1 at hv
    rw [← v.norm_embedding] at hv
    simpa using hv
  have ht : emb v σ a ≠ emb v τ a := sub_ne_zero.mp
    (norm_ne_zero_iff.mp (hl.trans_ne one_ne_zero))
  have hn : ‖emb v τ a‖ ≤ 1 := by
    rw [← P.ev_of (0,emb v τ) a]
    exact P.norm_ev_le_one ..
  have hu := P.link_group (m:=0) (k:=0) (S:={emb v τ}) a hn
    (by simp) (σ:=emb v σ) (by simpa using ht)
  simp only [sum_singleton,Nat.pow_zero,pow_one,hl,log_one,neg_zero,zero_div] at hu
  exact le_antisymm (by simpa [force] using hu) (force_nn ..)

lemma levy_zero : ∀ᶠ v : FinPlace K in cofinite, ∀ F : Fontaine v.resPrime, levy v F = 0 := by
  filter_upwards [eventually_all.mpr fun τ => eventual_zero (1:Gal(K/ℚ)) τ] with v hv F
  have h := force_equal v F 1 0
  rw [sum_eq_zero (fun τ _ => hv τ _)] at h
  linarith

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Real profiles on a finite mesh and the unaugmented local form.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
abbrev Profile (K α : Type) [Field K] [NumberField K] := α → Gal(K/ℚ) → ℝ

def mass (f : α → Band) (a : Profile K α) := ∑ i, (f i).width * ∑ σ, a i σ
def length (f : α → Band) (a : Profile K α) := ∑ i, (f i).len * ∑ σ, a i σ
def inner (f : α → Band) (a b : Profile K α) := ∑ i, (f i).width * ∑ σ, a i σ * b i σ

def raw (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (a b : Profile K α) :=
  ∑ E, (E : ↥A.pieces).val.width * (F.prism K).bilinear (A.slot E)
    (fun k => a k.1.val.2 k.2) (fun k => b k.1.val.2 k.2)

lemma raw_sym (A : Mosaic v.resPrime f) (a b : Profile K α) :
    raw A F a b = raw A F b a :=
  sum_congr rfl fun E _ => congrArg (E.val.width * ·) (Prism.bilinear_comm ..)

lemma raw_nn (A : Mosaic v.resPrime f) {a : Profile K α} (ha : 0 ≤ a) :
    0 ≤ raw A F a a := by
  refine sum_nonneg fun E _ => mul_nonneg (Band.width_pos _).le (sum_nonneg fun i _ =>
    mul_nonneg (ha _ _) (sum_nonneg fun j _ => mul_nonneg (ha _ _) ?_))
  exact Prism.w_nonneg .. 

lemma raw_lin (A : Mosaic v.resPrime f) (a b c : Profile K α) (x : ℝ) :
    raw A F (a+x • b) c = raw A F a c + x * raw A F b c := by
  simp only [raw,bilinear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    sum_add_distrib,mul_add,mul_sum,mul_assoc,mul_left_comm x]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The added contact is a positive form in squared differences.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
def defect (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M) (x : Gal(K/ℚ) → ℝ) (σ : Gal(K/ℚ)) :=
  ∑ τ, bump v F hζ σ (shade hζ τ) * (x σ - x τ)

def added (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M) (f : α → Band) (a b : Profile K α) :=
  ∑ i, (f i).width * ∑ σ, a i σ * defect F hζ (b i) σ

lemma bump_sym (σ τ : Gal(K/ℚ)) :
    bump v F hζ σ (shade hζ τ) = bump v F hζ τ (shade hζ σ) := by
  have h := spring_sym v F σ τ hζ
  rw [spring,spring,force_sym v _ σ τ] at h
  exact add_left_cancel h

lemma bump_nn (σ τ : Gal(K/ℚ)) : 0 ≤ bump v F hζ σ (shade hζ τ) :=
  nonneg_of_le_add_right (spring_ge v F σ τ hζ)

lemma defect_sum (a b : Gal(K/ℚ) → ℝ) :
    ∑ σ, a σ * defect F hζ b σ = (∑ σ, ∑ τ,
      bump v F hζ σ (shade hζ τ) * ((a σ - a τ)*(b σ-b τ)))/2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  simp only [defect,mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun τ _ => ?_
  rw [bump_sym F hζ τ σ]
  ring

lemma added_sym (f : α → Band) (a b : Profile K α) : added F hζ f a b = added F hζ f b a := by
  simp only [added,defect_sum,mul_comm]

lemma added_nn (f : α → Band) (a : Profile K α) : 0 ≤ added F hζ f a a := by
  simp only [added,defect_sum]
  exact sum_nonneg fun _ _ => mul_nonneg (Band.width_pos _).le (div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bump_nn ..) (mul_self_nonneg _))
    zero_le_two)

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Polarized local terms with a common discriminant diagonal and the augmented same-shift form.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
def localForm (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    (a b : Profile K α) :=
  2*levy v F * inner f a b + added F hζ f a b - raw A F a b

variable (A)
lemma local_sym (a b : Profile K α) : localForm A F hζ a b = localForm A F hζ b a := by
  rw [localForm,localForm,added_sym F hζ _ a b,raw_sym F A a b]
  simp only [inner,mul_comm]

lemma local_lin (a b c : Profile K α) (x : ℝ) :
    localForm A F hζ (a+x • b) c = localForm A F hζ a c + x*localForm A F hζ b c := by
  have ha : inner f (a+x • b) c = inner f a c + x * inner f b c := by
    simp only [inner,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_add,mul_sum,mul_assoc,mul_left_comm x]
  have hb : added F hζ f (a+x • b) c = added F hζ f a c + x * added F hζ f b c := by
    simp only [added,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_add,mul_sum,mul_assoc,mul_left_comm x]
  simp only [localForm,raw_lin,ha,hb]
  ring

lemma raw_diagonal (a : Profile K α) :
    2*levy v F * inner f a a - raw A F a a ≤ localForm A F hζ a a :=
  sub_le_sub (le_add_of_nonneg_right (added_nn F hζ f a)) le_rfl

lemma local_uniform (b : α → ℝ) :
    let a : Profile K α := fun i _ => b i
    localForm A F hζ a a = 2*levy v F * inner f a a - raw A F a a := by
  simp [localForm,added,defect]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Individual readings on a prime orbit. The width at the observed frequency absorbs the shift.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E : ↥A.pieces} (a b : Profile K α)
def height (x : A.Hits E) : ℕ := x.val.1.val
def tileAt (x : A.Hits E) := x.val.2

def scan (x y : A.Hits E) (σ : Gal(K/ℚ)) :=
  ∑ τ, force v (F.prism K) (height x) (height y) σ τ * b (tileAt y) τ

def lead (i : α) (σ : Gal(K/ℚ)) := 2 * levy v F * b i σ + defect F hζ (b i) σ

def meter (x : A.Hits E) (σ : Gal(K/ℚ)) :=
  lead F hζ b (tileAt x) σ - ∑ y : A.Hits E, scan F b x y σ

lemma scan_eq (x : A.Hits E) (σ : Gal(K/ℚ)) :
    (∑ y : A.Hits E, scan F b x y σ) =
    Atlas.factor v.resPrime (height x) * (F.prism K).interaction (A.slot E)
      (fun j => b j.1.val.2 j.2) (x,σ) := by
  simp only [scan,force,interaction,Fintype.sum_prod_type,mul_sum,Mosaic.slot,
    Atlas.factor,height,tileAt,mul_comm,mul_left_comm]

lemma self_scan (x : A.Hits E) (σ : Gal(K/ℚ)) :
    lead F hζ b (tileAt x) σ - scan F b x x σ =
    drift v F hζ (b (tileAt x)) σ := by
  rw [lead,← force_equal v F σ (height x),sum_mul,scan,defect,← sum_add_distrib,← sum_sub_distrib,
    drift]
  refine sum_congr rfl fun τ _ => ?_
  rw [same_shift,spring]
  ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The local form as a width-weighted sum at every frequency of every occupied prime orbit.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E : ↥A.pieces} (a b : Profile K α)
variable (A)
lemma raw_scan :
    raw A F a b = ∑ E, ∑ x : A.Hits E,
      (A.cell (E,x.val.1)).width * ∑ σ, a (tileAt x) σ * ∑ y : A.Hits E, scan F b x y σ := by
  refine sum_congr rfl fun E _ => ?_
  rw [bilinear,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hw : (A.cell (E,x.val.1)).width = E.val.width / Atlas.factor v.resPrime (height x) := by
    rw [Mosaic.cell,Atlas.lift,Band.width_scale]; rfl
  rw [hw,mul_sum,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [scan_eq,tileAt]
  have hh := Atlas.positive v.resPrime (height x)
  field_simp

lemma lead_eq :
    2*levy v F * inner f a b + added F hζ f a b = ∑ E, ∑ x : A.Hits E,
      (A.cell (E,x.val.1)).width * ∑ σ, a (tileAt x) σ * lead F hζ b (tileAt x) σ := by
  have he := A.every_width (fun i => ∑ σ, a i σ * lead F hζ b i σ)
  simp only [Mosaic.cell,Atlas.lift,Band.width_scale,tileAt]
  rw [he]
  simp only [inner,added,lead,mul_add,mul_sum,sum_add_distrib,mul_left_comm (2*levy v F)]

lemma local_meter :
    localForm A F hζ a b = ∑ E, ∑ x : A.Hits E,
      (A.cell (E,x.val.1)).width * ∑ σ, a (tileAt x) σ * meter F hζ b x σ := by
  rw [localForm,raw_scan,lead_eq (A:=A)]
  simp only [meter,mul_sub,sum_sub_distrib]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Shifts within a mosaic are uniquely determined by multiplying the frequency.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
def cellOf (x : A.Hits E) := A.cell (E,x.val.1)

omit [IsGalois ℚ K]
lemma hits_tile (ht : t ∈ cellOf x) : t ∈ f (tileAt x) := A.lies x ht

lemma shifted_mem (ht : t ∈ cellOf x) (he : height y = height x + l) :
    Atlas.factor v.resPrime l * t ∈ cellOf y := by
  change _ ∈ Atlas.lift _ (height y) _
  rw [Atlas.mem_lift,he,Atlas.factor,Atlas.factor,pow_add,mul_comm (_ ^ height x : ℝ),
    mul_div_mul_left _ _ (pow_ne_zero l (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero))]
  exact Atlas.mem_lift.mp ht

lemma shifted_inv (ht : t ∈ cellOf x) (he : height x = height y + l) :
    t / Atlas.factor v.resPrime l ∈ cellOf y := by
  change _ ∈ Atlas.lift _ (height y) _
  rw [Atlas.mem_lift,← div_mul_eq_div_div,Atlas.factor,Atlas.factor,← pow_add,add_comm,← he]
  exact Atlas.mem_lift.mp ht

lemma shifted_unique (ht : t ∈ cellOf x) (hr : r ∈ cellOf x')
    (he : r = Atlas.factor v.resPrime l*t) :
    E' = E ∧ height x' = height x + l := by
  have hu : r ∈ Atlas.lift v.resPrime (height x + l) E.val := by
    rw [he,Atlas.mem_lift,Atlas.factor,Atlas.factor,pow_add,mul_comm (_ ^ height x : ℝ),
      mul_div_mul_left _ _ (pow_ne_zero l (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero))]
    exact Atlas.mem_lift.mp ht
  have hg : height x' = height x + l := level_unique A.period
    (Atlas.mem_lift.mpr (A.inner _ E'.property (Atlas.mem_lift.mp hr)))
    (Atlas.mem_lift.mpr (A.inner _ E.property (Atlas.mem_lift.mp hu)))
  rw [← hg] at hu
  exact ⟨Subtype.ext (A.apart _ _ E'.property E.property _ (Atlas.mem_lift.mp hr) (Atlas.mem_lift.mp hu)),hg⟩

lemma found (A : Mosaic v.resPrime f) {i : α} (ht : t ∈ f i) :
    ∃ E, ∃ x : A.Hits E, t ∈ cellOf x := by
  obtain ⟨⟨E,j⟩,hj,he⟩ := A.find ht
  exact ⟨E,⟨(j,i),mem_filter.mpr ⟨mem_univ _,(A.mem_visits _).mp hj⟩⟩,he⟩

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A compact frequency box bounds all differences of orbit indices, uniformly over the primes.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
structure Inside (f : α → Band) (c d : ℝ) : Prop where
  start : 0 < c
  edge : c < d
  fit : ∀ i t, t ∈ f i → c ≤ t ∧ t < d

def jumps (p : Nat.Primes) (N : ℕ) := (Ioc 0 N).filter fun j => p.val ^ j ≤ N

lemma jumps_mem : l ∈ jumps p N ↔ 0 < l ∧ p.val^l ≤ N := by
  simp only [jumps,mem_filter,mem_Ioc]
  have he : l < p.val^l := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.prop.two_le _)
  omega

omit [IsGalois ℚ K] in
lemma bound_shift (hf : Inside f c d) (hn : d ≤ N*c) (ht : t ∈ cellOf x)
    (hxy : height x < height y) :
    height y - height x ∈ jumps v.resPrime N := by
  have hg := shifted_mem ht (y:=y) (l:=height y - height x) (by omega)
  have hh := (hf.fit _ _ (hits_tile hg)).2
  have h₁ := (hf.fit _ _ (hits_tile ht)).1
  have hu := mul_le_mul_of_nonneg_left h₁ (Atlas.positive v.resPrime (height y - height x)).le
  have he := le_of_mul_le_mul_right ((hu.trans hh.le).trans hn) hf.start
  rw [Atlas.factor] at he
  exact jumps_mem.mpr ⟨by omega,by exact_mod_cast he⟩

omit [IsGalois ℚ K] in
lemma bound_down (hf : Inside f c d) (hn : d ≤ N*c) (ht : t ∈ cellOf x)
    (hxy : height y < height x) :
    height x - height y ∈ jumps v.resPrime N :=
  bound_shift hf hn (shifted_inv ht (y:=y) (l:=height x-height y) (by omega)) hxy

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Representing a cyclotomic step function by orders constant on each band.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
structure Encoded (f : α → Band) (hζ : IsPrimitiveRoot ζ M) (b : Profile K α)
    (g : ℝ → UnitsM M → ℝ) : Prop where
  atBand : ∀ i t, t ∈ f i → b i = g t ∘ shade hζ
  away : ∀ t, 0 < t → (∀ i, t ∉ f i) → g t = 0

def down (g : ℝ → UnitsM M → ℝ) (t : ℝ) (u : UnitsM M) (n : ℕ) :=
  extend (g (t/n)) (u.val/(n:ZMod M))

def up (g : ℝ → UnitsM M → ℝ) (t : ℝ) (u : UnitsM M) (n : ℕ) :=
  extend (g (n*t)) ((n:ZMod M)*u.val)/n

lemma extend_nil (z : ZMod M) : extend 0 z = 0 := by unfold extend; split <;> simp

lemma force_scale (n k : ℕ) (σ τ : Gal(K/ℚ)) :
    force v (F.prism K) k (k+n) σ τ =
      force v (F.prism K) (k+n) k τ σ / Atlas.factor v.resPrime n := by
  rw [force,force,Prism.link_comm,Atlas.factor,pow_add]
  have hp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.prop.pos
  field_simp

variable (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
include hg ht
lemma down_scan (σ : Gal(K/ℚ)) (hy : height y < height x) :
    scan F b x y σ = log v.resPrime.val * down g t (shade hζ σ)
      (v.resPrime.val ^ (height x - height y)) := by
  have he : height x = height y + (height x-height y) := by omega
  have hu := hg.atBand _ _ (hits_tile (shifted_inv ht he))
  rw [scan,hu]
  conv_lhs => arg 2; ext τ; lhs; rw [he]
  simp only [Function.comp_apply]
  rw [row_read v _ σ hζ (by omega : 0 < height x-height y) (height y)
    (g (t / Atlas.factor v.resPrime (height x-height y)))]
  simp only [down,Nat.cast_pow,Atlas.factor]

lemma up_scan (σ : Gal(K/ℚ)) (hy : height x < height y) :
    scan F b x y σ = log v.resPrime.val * up g t (shade hζ σ)
      (v.resPrime.val ^ (height y - height x)) := by
  have he : height y = height x + (height y-height x) := by omega
  have hu := hg.atBand _ _ (hits_tile (shifted_mem ht he))
  rw [scan,hu]
  conv_lhs => arg 2; ext τ; lhs; rw [he,force_scale]
  simp only [div_mul_eq_mul_div,← sum_div,Function.comp_apply]
  rw [column_read v F σ hζ (by omega : 0 < height y-height x) (height x)]
  simp only [up,Nat.cast_pow,Atlas.factor,mul_div_assoc]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Any unoccupied orbit index gives a zero reading at the corresponding frequency.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
include hg ht
omit [IsGalois ℚ K]
lemma down_miss (u : UnitsM M) (hl : 0 < l)
    (hs : ∀ y : A.Hits E, height y < height x → height x - height y ≠ l) :
    down g t u (v.resPrime.val^l) = 0 := by
  have hp := Atlas.positive v.resPrime l
  have h₀ := (cellOf x).pos.trans_le ht.1
  have h : g (t/Atlas.factor v.resPrime l) = 0 := by
    refine hg.away _ (div_pos h₀ hp) ?_
    intro i hi
    obtain ⟨Y,y,hy⟩ := found A hi
    obtain ⟨he,he'⟩ := shifted_unique hy ht (mul_div_cancel₀ _ hp.ne').symm
    subst Y
    exact hs y (by omega) (by omega)
  rw [down,Nat.cast_pow]
  unfold Atlas.factor at h
  rw [h,extend_nil]

lemma up_miss (u : UnitsM M) (hl : 0 < l)
    (hs : ∀ y : A.Hits E, height x < height y → height y - height x ≠ l) :
    up g t u (v.resPrime.val^l) = 0 := by
  have hp := Atlas.positive v.resPrime l
  have h₀ := (cellOf x).pos.trans_le ht.1
  have h : g (Atlas.factor v.resPrime l*t) = 0 := by
    refine hg.away _ (mul_pos hp h₀) ?_
    intro i hi
    obtain ⟨Y,y,hy⟩ := found A hi
    obtain ⟨he,he'⟩ := shifted_unique ht hy (l:=l) rfl
    subst Y
    exact hs y (by omega) (by omega)
  simp only [up,Nat.cast_pow]
  unfold Atlas.factor at h
  rw [h,extend_nil,zero_div]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Reindex each side of the orbit about the point being tested.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
include hf hn hg ht

lemma scan_down (σ : Gal(K/ℚ)) :
    (∑ y : A.Hits E with height y < height x, scan F b x y σ) =
    ∑ j ∈ jumps v.resPrime N, log v.resPrime.val * down g t (shade hζ σ) (v.resPrime.val^j) := by
  refine sum_of_injOn (fun y => height x - height y) ?_ ?_ ?_ ?_
  · intro u hu w hw he
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hw).2
    apply A.distinct E
    apply Fin.ext
    change height u = height w
    dsimp only at he
    omega
  · exact fun _ h => bound_down hf hn ht (mem_filter.mp h).2
  · intro j hj h
    rw [down_miss hg ht _ (jumps_mem.mp hj).1 (fun y hy e =>
      h ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,e⟩),mul_zero]
  · exact fun _ h => down_scan F hg ht σ (mem_filter.mp h).2


lemma scan_up (σ : Gal(K/ℚ)) :
    (∑ y : A.Hits E with height x < height y, scan F b x y σ) =
    ∑ j ∈ jumps v.resPrime N, log v.resPrime.val * up g t (shade hζ σ) (v.resPrime.val^j) := by
  refine sum_of_injOn (fun y => height y - height x) ?_ ?_ ?_ ?_
  · intro u hu w hw he
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hw).2
    apply A.distinct E
    apply Fin.ext
    change height u = height w
    dsimp only at he
    omega
  · exact fun _ h => bound_shift hf hn ht (mem_filter.mp h).2
  · intro j hj h
    rw [up_miss hg ht _ (jumps_mem.mp hj).1 (fun y hy e =>
      h ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,e⟩),mul_zero]
  · exact fun _ h => up_scan F hg ht σ (mem_filter.mp h).2

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The local form on an occupied cell reads a single prime term of the scalar operator.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
omit [IsGalois ℚ K] in
lemma split_row (x : A.Hits E) (g : A.Hits E → ℝ) :
    ∑ y, g y = g x + (∑ y with height y < height x, g y) +
      ∑ y with height x < height y, g y := by
  have hu : g x = ∑ y, if x = y then g y else 0 := by simp
  conv_rhs => lhs; lhs; rw [hu]
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy (height x) (height y) with h|h|h
  · have hn : x ≠ y := fun he => h.ne (he ▸ rfl)
    simp [h,h.not_gt,hn]
  · have he : x = y := A.distinct E (Fin.ext h)
    simp [he]
  have hn : x ≠ y := fun he => h.ne' (he ▸ rfl)
  simp [h,h.not_gt,hn]

def readPrime (p : Nat.Primes) (N : ℕ) (g : ℝ → UnitsM M → ℝ) (t : ℝ) (u : UnitsM M) :=
  (if p.val = M then log M else 0) * (g t u - extend (g t) 0) -
    ∑ j ∈ jumps p N, log p.val * (down g t u (p.val^j) + up g t u (p.val^j))

include hf hn hg ht in
lemma meter_value (σ : Gal(K/ℚ)) :
    meter F hζ b x σ = readPrime v.resPrime N g t (shade hζ σ) := by
  rw [meter,split_row x,← sub_sub,← sub_sub,self_scan,scan_down F hf hn hg ht,
    scan_up F hf hn hg ht,hg.atBand _ _ (hits_tile ht),same_read,cap,readPrime]
  simp only [mul_add,sum_add_distrib,sub_add_eq_sub_sub]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Weighted integration as a relation, so integrability travels with each exact value.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
structure Scored (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  ii : IntervalIntegrable (fun t => f t * rho t) volume a b
  eq : (∫ t in a..b, f t * rho t) = x

namespace Scored
variable (hf : Scored a b f x) (hg : Scored a b g y)
include hf
lemma unique (hh : Scored a b f y) : x = y := hf.eq.symm.trans hh.eq

lemma val (hx : x = y) : Scored a b f y := hx ▸ hf

lemma ae (h : ∀ᵐ t : ℝ, t ∈ Ι a b → f t = g t) : Scored a b g x := by
  have he : ∀ᵐ t : ℝ, t ∈ Ι a b → f t*rho t = g t*rho t :=
    h.mono fun t ht hs => by rw [ht hs]
  exact ⟨hf.ii.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he),
    (integral_congr_ae he).symm.trans hf.eq⟩

lemma congr (hab : a ≤ b) (h : ∀ t ∈ Set.Ico a b, f t = g t) : Scored a b g x := by
  apply hf.ae
  rw [Set.uIoc_of_le hab]
  filter_upwards [Ico_ae_eq_Ioc (a:=a) (b:=b) (μ:=volume)] with t ht h'
  exact h t (ht.mpr h')

lemma scale (c : ℝ) : Scored a b (fun t => c*f t) (c*x) := by
  constructor
  · simp only [mul_assoc]; exact hf.ii.const_mul _
  · simp only [mul_assoc,intervalIntegral.integral_const_mul,hf.eq]

include hg
lemma add : Scored a b (fun t => f t + g t) (x+y) := by
  constructor
  · simp only [add_mul]; exact hf.ii.add hg.ii
  · simp only [add_mul,intervalIntegral.integral_add hf.ii hg.ii,hf.eq,hg.eq]
lemma sub : Scored a b (fun t => f t - g t) (x-y) := by
  constructor
  · simp only [sub_mul]; exact hf.ii.sub hg.ii
  · simp only [sub_mul,intervalIntegral.integral_sub hf.ii hg.ii,hf.eq,hg.eq]

end Scored

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Finite sums and restriction to one half-open interval.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
namespace Scored
lemma sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf : ∀ i ∈ s, Scored a b (F i) (x i)) :
    Scored a b (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, x i) := by
  have he := fun i hi => (hf i hi).ii
  constructor
  · convert IntervalIntegrable.sum s he using 1
    ext t; simp only [sum_mul,Finset.sum_apply]
  · simp only [sum_mul]
    rw [intervalIntegral.integral_finsetSum he]
    exact sum_congr rfl fun i hi => (hf i hi).eq

lemma whole (ha : 0 < a) (hb : a ≤ b) : Scored a b (fun _ => 1) (a⁻¹-b⁻¹) :=
  ⟨by simpa using (rho_smooth ha hb).continuousOn.intervalIntegrable (μ:=volume),
    by simpa using rho_integral ha hb⟩

lemma cut (hab : a ≤ b) (hcd : c ≤ d) (h : Set.Ico a b ⊆ Set.Ico c d)
    (hf : Scored a b f x) :
    Scored c d (fun t => if t ∈ Set.Ico a b then f t else 0) x := by
  have he : (fun t => (if t ∈ Set.Ico a b then f t else 0) * rho t) =
      (Set.Ico a b).indicator (fun t => f t*rho t) := by
    ext t; simp [Set.indicator,ite_mul]
  constructor
  · rw [he,intervalIntegrable_iff_integrableOn_Ico_of_le hcd,
      integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet,
      Set.inter_eq_self_of_subset_left h]
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le hab).mp hf.ii
  · rw [he,intervalIntegral.integral_of_le hcd,← integral_Ico_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right h,
      integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,hf.eq]
end Scored

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The integral of a function specified on occupied cells of the periodic mosaic.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
structure Records (f : α → Band) (a : Profile K α) (w : ℝ → Gal(K/ℚ) → ℝ) : Prop where
  agree : ∀ i t, t ∈ f i → a i = w t
  off : ∀ t, 0 < t → (∀ i, t ∉ f i) → w t = 0

omit [Fintype α] [IsGalois ℚ K] in
lemma Encoded.records (hg : Encoded f hζ b g) :
    Records f b (fun t σ => g t (shade hζ σ)) where
  agree := hg.atBand
  off t h ht := by funext σ; simp [hg.away t h ht]

lemma score_partition (hf : Inside f c d) {y : α → ℝ} {Y : ℝ → ℝ}
    (hs : ∀ i j t, t ∈ f i → t ∈ f j → i = j)
    (hy : ∀ i t, t ∈ f i → Y t = y i) (ho : ∀ t ∈ Set.Ico c d, (∀ i, t ∉ f i) → Y t = 0) :
    Scored c d Y (∑ i, (f i).width * y i) := by
  have he (i : α) (_ : i ∈ univ) :
      Scored c d (fun t => if t ∈ f i then y i else 0) ((f i).width * y i) := by
    have hu := (Scored.whole (f i).pos (f i).lt.le).scale (y i)
    have hq := hu.cut (f i).lt.le hf.edge.le (show Set.Ico (f i).lo (f i).hi ⊆ Set.Ico c d from
      fun t ht => hf.fit i t ht)
    simpa [Band.width,one_div,mul_comm,show ∀ t, t ∈ f i ↔ t ∈ Set.Ico (f i).lo (f i).hi from
      fun _ => Iff.rfl] using hq
  refine (Scored.sum univ he).congr hf.edge.le ?_
  intro t ht
  by_cases h : ∃ i, t ∈ f i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i,ite_eq_left hi,hy i _ hi]
    · exact fun j _ hj => ite_eq_right (fun h => hj (hs _ _ t h hi))
    simp
  push Not at h
  simp [h,ho t ht h]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Each local bilinear correction is the weighted integral of the corresponding prime-power operator.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
abbrev Occupied (A : Mosaic v.resPrime f) := Σ E, A.Hits E
def scene (A : Mosaic v.resPrime f) (z : Occupied A) := cellOf z.2

omit [IsGalois ℚ K] in
lemma separated (A : Mosaic v.resPrime f) (i j : Occupied A) (t : ℝ)
    (hi : t ∈ scene A i) (hj : t ∈ scene A j) : i = j := by
  obtain ⟨E,x⟩ := i
  obtain ⟨D,y⟩ := j
  obtain ⟨he,hh⟩ := shifted_unique (x:=x) (x':=y) hi hj (l:=0) (by simp [Atlas.factor])
  subst D
  exact congrArg (Sigma.mk E) (A.distinct E (Fin.ext hh.symm))

variable (hw : Records f a w) (A)
include hf hn hg hw in
lemma score_prime :
    Scored c d (fun t => ∑ σ, w t σ * readPrime v.resPrime N g t (shade hζ σ))
      (localForm A F hζ a b) := by
  rw [local_meter]
  let h (i : Occupied A) := ∑ σ, a (tileAt i.2) σ * meter F hζ b i.2 σ
  have he : Inside (scene A) c d :=
    ⟨hf.start,hf.edge,fun i t ht => hf.fit _ _ (hits_tile (x:=i.2) ht)⟩
  have hh := score_partition he (y:=h) (Y:=fun t =>
    ∑ σ, w t σ * readPrime v.resPrime N g t (shade hζ σ)) (separated A)
  refine (hh ?_ ?_).val ?_
  · intro i t ht
    unfold h
    rw [← hw.agree _ _ (hits_tile (x:=i.2) ht)]
    exact sum_congr rfl fun σ _ => congrArg (a (tileAt i.2) σ * ·) (meter_value F hf hn hg (x:=i.2) ht σ).symm
  · intro t ht ho
    have hw' : w t = 0 := by
      refine hw.off t (hf.start.trans_le ht.1) ?_
      intro i hi
      obtain ⟨E,x,hx⟩ := found A hi
      exact ho ⟨E,x⟩ hx
    simp [hw']
  · rw [Fintype.sum_sigma]; rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Collecting the finitely many relevant powers of all primes.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
open scoped ArithmeticFunction.vonMangoldt

lemma all_primes (N : ℕ) :
    ∀ᶠ Q : Finset Nat.Primes in atTop, ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q := by
  let S := (range (N+1)).filter Nat.Prime
  let f : ↥S → Nat.Primes := fun i => ⟨i.val,(mem_filter.mp i.property).2⟩
  filter_upwards [eventually_ge_atTop (univ.image f)] with Q hQ p hp
  exact hQ (mem_image.mpr ⟨⟨p.val,mem_filter.mpr ⟨mem_range.mpr (by omega),p.prop⟩⟩,mem_univ _,rfl⟩)

lemma jump_series {Q : Finset Nat.Primes} (hQ : ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q)
    (a : ℕ → ℝ) :
    ∑ p ∈ Q, ∑ i ∈ jumps p N, log p.val * a (p.val^i) = ∑ n ∈ Ioc 0 N, Λ n * a n := by
  let S := Q.sigma (fun p => jumps p N)
  let d (z : Σ _ : Nat.Primes, ℕ) := z.1.val^z.2
  have H (z) (hz : z ∈ S) := jumps_mem.mp (mem_sigma.mp hz).2
  rw [sum_sigma']
  refine sum_of_injOn d ?_ ?_ ?_ ?_
  · intro x hx y hy e
    obtain ⟨p,i⟩ := x
    obtain ⟨q,j⟩ := y
    change p.val^i = q.val^j at e
    have hd : p.val ∣ q.val^j := e ▸ dvd_pow_self _ (H _ hx).1.ne'
    have he : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
      (p.prop.dvd_of_dvd_pow hd))
    subst q
    exact congrArg (Sigma.mk p) ((pow_right_strictMono₀ p.prop.one_lt).injective e)
  · intro x hx
    exact mem_Ioc.mpr ⟨pow_pos x.1.prop.pos _,(H x hx).2⟩
  · intro n hn hn'
    by_cases he : Λ n = 0
    · rw [he,zero_mul]
    obtain ⟨p,i,hp,hi,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp he)
    have h := (mem_Ioc.mp hn).2
    exact False.elim (hn' ⟨⟨⟨p,hp⟩,i⟩,mem_sigma.mpr
      ⟨hQ _ ((Nat.le_self_pow hi.ne' _).trans h),jumps_mem.mpr ⟨hi,h⟩⟩,rfl⟩)
  · intro x hx
    rw [show d x = x.1.val^x.2 from rfl,ArithmeticFunction.vonMangoldt_apply_pow (H x hx).1.ne',
      ArithmeticFunction.vonMangoldt_apply_prime x.1.prop]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Push the local corrections down to rational primes and apply the von Mangoldt identity.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
def finite (V : ∀ v : FinPlace K, Mosaic v.resPrime f)
    (L : ∀ v : FinPlace K, Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    (Q : Finset Nat.Primes) (a b : Profile K α) :=
  ∑ v ∈ places K Q, v.place.weight * localForm (V v) (L v) hζ a b

def readAll (N : ℕ) (g : ℝ → UnitsM M → ℝ) (t : ℝ) (u : UnitsM M) :=
  log M * (g t u - extend (g t) 0) -
    ∑ n ∈ Ioc 0 N, Λ n * (down g t u n + up g t u n)

lemma read_all (hQ : ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q)
    (hm : (⟨M,Fact.out⟩:Nat.Primes) ∈ Q) (g : ℝ → UnitsM M → ℝ) (t : ℝ) (u : UnitsM M) :
    ∑ p ∈ Q, readPrime p N g t u = readAll N g t u := by
  rw [readAll,← jump_series hQ]
  simp only [readPrime,sum_sub_distrib]
  congr 1
  refine (sum_eq_single_of_mem (f:=fun p : Nat.Primes => (if p.val = M then log M else 0) * (g t u - extend (g t) 0)) _ hm ?_).trans ?_
  · intro p _ hp
    rw [ite_eq_right (show p.val ≠ M from fun h => hp (Subtype.ext h)),zero_mul]
  simp

include hf hn hg in
lemma global_score (hw : Records f a w) (hQ : ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q)
    (hm : (⟨M,Fact.out⟩:Nat.Primes) ∈ Q) :
    Scored c d (fun t => ∑ σ, w t σ * readAll N g t (shade hζ σ))
      (finite V L hζ Q a b) := by
  have h (v : FinPlace K) (_ : v ∈ places K Q) :=
    (score_prime (V v) (L v) hf hn hg hw).scale v.place.weight
  refine (Scored.sum _ h).congr hf.edge.le ?_
  intro t _
  rw [sum_places K Q (fun p => ∑ σ, w t σ * readPrime p N g t (shade hζ σ)),sum_comm]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,read_all hQ hm]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Encoding the shifted floors across the cyclotomic quotient.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {M N n : ℕ} [Fact M.Prime] {a b c d t x y u v : ℝ}
    {z z' : ZMod M} {h : UnitsM M} {g g' : ℝ → UnitsM M → ℝ}
def floorSignal (z : ZMod M) (y : ℝ) (h : UnitsM M) := (⌊y+phase (z*h.val)⌋₊ : ℝ)

def clippedFloor (c : ℝ) (z : ZMod M) (b t : ℝ) : UnitsM M → ℝ :=
  if t < b then floorSignal z (c*t) else 0

def pattern (u v : ℝ) (z : ZMod M) (t : ℝ) (h : UnitsM M) :=
  digit u v (phase (z*h.val)) t

def clip (u v : ℝ) (z : ZMod M) (b t : ℝ) : UnitsM M → ℝ :=
  if t < b then pattern u v z t else 0

lemma mean_floor (z : ZMod M) (hy : 0 ≤ y) :
    extend (floorSignal z y) 0 = averaged z y := by
  rw [extend_zero]
  unfold floorSignal
  rw [averaged_eq hy,mul_div_cancel_left₀ _ (sub_pos.mpr (aux_one M)).ne']

lemma average_unit (z : ZMod M) (h : UnitsM M) (y : ℝ) :
    averaged (z*h.val) y = averaged z y := by simp [averaged,h.ne_zero]

lemma read_floor (z : ZMod M) (hy : 0 ≤ y) (u : ZMod M) :
    extend (floorSignal z y) u =
      if u = 0 then averaged z y else (⌊y + phase (z*u)⌋₊:ℝ) := by
  split
  next hu => rw [hu,mean_floor z hy]
  next hu =>
    have he := extend_coe (floorSignal z y) (Units.mk0 u hu)
    exact he

lemma down_floor (hc : 0 < c) (ht : 0 < t) (htb : t < b) (z : ZMod M)
    (h : UnitsM M) (hn : 0 < n) :
    down (clippedFloor c z b) t h n = descend (z*h.val) (c*t) n := by
  have hu := div_le_self ht.le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [down,clippedFloor,ite_eq_left (hu.trans_lt htb),read_floor z (by positivity),descend]
  simp only [div_eq_zero_iff,h.ne_zero,false_or,ZMod.natCast_eq_zero_iff,average_unit,mul_div_assoc]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The upward half of the sum stops precisely at the moving threshold.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {M N n : ℕ} [Fact M.Prime] {a b c d t x y u v : ℝ}
    {z z' : ZMod M} {h : UnitsM M} {g g' : ℝ → UnitsM M → ℝ}
lemma up_floor (hc : 0 < c) (ht : 0 < t) (z : ZMod M) (h : UnitsM M)
    (hn : (n:ℝ)*t < b) :
    up (clippedFloor c z b) t h n = ascend (z*h.val) (c*t) n/n := by
  rw [up,clippedFloor,ite_eq_left hn,read_floor z (by positivity),ascend]
  simp only [mul_eq_zero,h.ne_zero,or_false,ZMod.natCast_eq_zero_iff,average_unit,mul_left_comm]

def liftSum (c : ℝ) (z : ZMod M) :=
  moving (fun n t => Λ n/n * ascend z (c*t) n)

lemma sum_up (hc : 0 < c) (ht : 0 < t) (htb : t < b) (hN : b ≤ N*t)
    (hne : ∀ n : ℕ, (n:ℝ)*t ≠ b) (z : ZMod M) (h : UnitsM M) :
    ∑ n ∈ Ioc 0 N, Λ n * up (clippedFloor c z b) t h n = liftSum c (z*h.val) b t := by
  have he : ⌊b/t⌋₊ ≤ N := Nat.floor_le_of_le ((div_le_iff₀ ht).mpr hN)
  have h₀ := (div_pos (ht.trans htb) ht).le
  rw [liftSum,moving,← sum_subset (show Ioc 0 ⌊b/t⌋₊ ⊆ Ioc 0 N from Ioc_subset_Ioc_right he)]
  · refine sum_congr rfl fun i hi => ?_
    have hb := (le_div_iff₀ ht).mp ((Nat.le_floor_iff h₀).mp (mem_Ioc.mp hi).2)
    rw [up_floor hc ht z h (hb.lt_of_ne (hne i)),← mul_div_assoc,div_mul_eq_mul_div]
  · intro n hn hn'
    have hb : ¬ (n:ℝ)*t < b := fun h =>
      hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
        (Nat.le_floor_iff h₀).mpr ((le_div_iff₀ ht).mpr h.le)⟩)
    rw [up,clippedFloor,ite_eq_right hb,extend_nil,zero_div,mul_zero]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The local contribution of one floor, including the correction at the ramified prime.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {M N n : ℕ} [Fact M.Prime] {a b c d t x y u v : ℝ}
    {z z' : ZMod M} {h : UnitsM M} {g g' : ℝ → UnitsM M → ℝ}
lemma single_read (hc : 0 < c) (ht : 0 < t) (htb : t < b) (hN : b ≤ N*t)
    (hM : M*(c*b) ≤ (N:ℝ)) (hne : ∀ n : ℕ, (n:ℝ)*t ≠ b)
    (z : ZMod M) (h : UnitsM M) :
    readAll N (clippedFloor c z b) t h =
      -Carry.paid (z*h.val) (c*t) - liftSum c (z*h.val) b t := by
  have hb := ht.trans htb
  have hn : 0 < N := Nat.cast_pos.mp (pos_of_mul_pos_left (hb.trans_le hN) ht.le)
  have hN' : M*(c*t) ≤ (N:ℝ) := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htb.le hc.le) (Nat.cast_nonneg M)).trans hM
  have hd : ∑ n ∈ Ioc 0 N, Λ n * down (clippedFloor c z b) t h n =
      principal (z*h.val) (c*t) + paid (z*h.val) (c*t) := by
    rw [paid,← add_assoc,← lower_formula (by positivity) hn hN']
    exact sum_congr rfl fun i hi => by rw [down_floor hc ht htb z h (mem_Ioc.mp hi).1]
  rw [readAll]
  simp only [mul_add,sum_add_distrib,hd,sum_up hc ht htb hN hne z h]
  rw [clippedFloor,ite_eq_left htb,mean_floor _ (by positivity),Carry.principal,average_unit,floorSignal]
  ring

lemma extend_sub (g g' : UnitsM M → ℝ) (w : ZMod M) :
    extend (g-g') w = extend g w - extend g' w := by
  unfold extend
  split <;> simp [sum_sub_distrib,sub_div]

lemma read_sub (N : ℕ) (g g' : ℝ → UnitsM M → ℝ) (t : ℝ) (u : UnitsM M) :
    readAll N (g-g') t u = readAll N g t u - readAll N g' t u := by
  simp only [readAll,down,up,Pi.sub_apply,extend_sub,sub_div,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  ring

end OrderTriple.Torus
end
