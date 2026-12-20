import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual

/- FreeARead -/
section
/-!
# Reading and inserting horizontal coefficients
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} (A : Family n K N)

def read (U : Finset (Fin n)) : A.FormsP →ₗ[ℂ_[2]] A.ScalarP where
  toFun f t := ∑ T, (word (A.chart t.1).a T U) • f (t.1,t.2,T)
  map_add' f g := by funext t; simp [smul_add,sum_add_distrib]
  map_smul' c f := by funext t; simp [Finset.smul_sum,smul_comm c]

def write (T : Finset (Fin n)) : A.ScalarP →ₗ[ℂ_[2]] A.FormsP where
  toFun f z := if z.2.2 = T then (A.diagonal z.1)⁻¹ • f (z.1,z.2.1) else 0
  map_add' f g := by funext z;by_cases h : z.2.2 = T <;> simp [h,smul_add]
  map_smul' c f := by funext z;by_cases h : z.2.2 = T <;> simp [h,smul_comm c]

theorem read_at (U : Finset (Fin n)) (f : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N) :
    A.read U f (s,a) = ∑ T, (word (A.chart s).a T U) • f (s,a,T) := rfl

theorem write_at (T : Finset (Fin n)) (f : A.ScalarP) (s : A.FaceT) (a : MonicBase.Tag N)
    (U : Finset (Fin n)) :
    A.write T f (s,a,U) = if U = T then (A.diagonal s)⁻¹ • f (s,a) else 0 := rfl

theorem read_local {U : Finset (Fin n)} (f : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N)
    (hu : A.axes s ⊆ U) : A.read U f (s,a) = A.diagonal s • f (s,a,U) := by
  rw [read_at]
  simp [A.word_read s hu,ite_smul]

theorem read_atom (U : Finset (Fin n)) (s : A.FaceT) (a : MonicBase.Tag N)
    (T : Finset (Fin n)) (e : Index (Var n)) :
    A.read U (atom (s,a,T) e) = (word (A.chart s).a T U) • atom (s,a) e := by
  funext ⟨t,b⟩
  rw [read_at,Pi.smul_apply,mono_at]
  by_cases h : (t,b) = (s,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [mono_at,smul_ite]
  rw [ite_eq_right h,smul_zero]
  exact sum_eq_zero fun S _ => by
    rw [mono_at,ite_eq_right (fun he => h (congrArg (fun x : A.Tag => (x.1,x.2.1)) he)),smul_zero]

theorem write_atom (T : Finset (Fin n)) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) :
    A.write T (atom (s,a) e) = (A.diagonal s)⁻¹ • atom (s,a,T) e := by
  funext ⟨t,b,U⟩
  rw [write_at,Pi.smul_apply,mono_at,mono_at]
  by_cases h : (t,b) = (s,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [smul_ite]
  rw [ite_eq_right h,smul_zero,ite_eq_right (show (t,b,U) ≠ (s,a,T) from
    fun he => h (congrArg (fun x : A.Tag => (x.1,x.2.1)) he)),smul_zero,ite_self]

theorem unpack_read (U : Finset (Fin n)) (f : A.FormsP) :
    A.unpackScalar (A.read U f) = A.unpack f U := by
  rw [on_columns A.unpack f,Finset.sum_apply]
  have h := on_columns (A.unpackScalar.comp (A.read U)) f
  rw [LinearMap.comp_apply] at h
  rw [h]
  apply sum_congr rfl
  rintro ⟨s,a,T⟩ _
  rw [Finset.sum_apply]
  exact sum_congr rfl fun m _ => by
    rw [LinearMap.comp_apply,read_atom,map_smul,unpackScalar_atom,Pi.smul_apply,
      unpack_atom,simple_at]

theorem norm_read (U : Finset (Fin n)) {f : A.FormsP} {c : ℝ} {m : ℕ} (hc : 0 ≤ c)
    (hf : ∀ t, Tame (f t) c m) : A.WideBound (A.read U f) c m := by
  rintro ⟨s,a⟩
  rw [read_at]
  refine Tame.tsum _ _ hc (fun T _ => ((hf _).smul _).mono ?_ le_rfl)
  exact mul_le_of_le_one_left hc (A.word_bound _ _ _)

theorem norm_write (T : Finset (Fin n)) {f : A.ScalarP} {c : ℝ} {m : ℕ} (hc : 0 ≤ c)
    (hf : A.WideBound f c m) : ∀ t, Tame (A.write T f t) c m := by
  rintro ⟨s,a,U⟩
  rw [write_at]
  split
  · simpa only [norm_inv,A.norm_diagonal,inv_one,one_mul] using
      (hf (s,a)).smul ((A.diagonal s)⁻¹)
  exact Tame.zero hc

variable {A}

theorem low_poly.entry {f : A.FormsP} (hf : A.low_poly f) {s : A.FaceT}
    {a : MonicBase.Tag N} {T : Finset (Fin n)} {e : Index (Var n)}
    (he : (f (s,a,T)).coeff (expn e) ≠ 0) :
    A.axes s ⊆ T ∧ A.scalarMeek s e := by
  have h := hf s a T e he
  refine ⟨?_,fun j hj => (h j hj).2⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (h j hj).1

theorem low_poly.vanish {f : A.FormsP} (hf : A.low_poly f) {s : A.FaceT}
    {a : MonicBase.Tag N} {T : Finset (Fin n)} (h : ¬ A.axes s ⊆ T) :
    f (s,a,T) = 0 :=
  coeff_ext_zero fun _ => by_contra fun he => h (hf.entry he).1

theorem low_poly.project {f : A.FormsP} (hf : A.low_poly f) (U : Finset (Fin n)) (r : ℕ) :
    A.scalarLayer r (A.atRank r (A.read U f)) := by
  intro s a e he
  rw [atRank_apply] at he
  split at he
  · next hs =>
    refine ⟨hs,?_⟩
    rw [read_at,coeff_sum] at he
    obtain ⟨T,_,ht⟩ := exists_ne_zero_of_sum_ne_zero he
    rw [coeff_smul] at ht
    exact (hf.entry (fun h => ht (by rw [h,smul_zero]))).2
  exact (he rfl).elim

theorem scalarLayer.write {f : A.ScalarP} {r : ℕ} (hf : A.scalarLayer r f)
    {T : Finset (Fin n)} (ht : ∀ i : Fin n, i.val < r → i ∈ T) :
    A.low_poly (A.write T f) := by
  intro s a U e he j hj
  rw [embed_apply,write_at] at he
  split at he
  · next h =>
    subst U
    rw [coeff_smul] at he
    have ⟨hs,hm⟩ := hf s a e fun h => he (by rw [h,smul_zero])
    exact ⟨ht _ ((A.pl_lt s hj).trans_eq hs),hm j hj⟩
  exact (he rfl).elim

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAConn -/
section
/-!
# The directional connection

A row of the inverse matrix describes differentiation in a local
coordinate. In the first free coordinate the difference from the global
derivative is vertical. This remains true after passage to a fixed rank.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

def weight (A : Family n K N) (w : A.FaceT → ℂ_[2]) : Module.End ℂ_[2] A.ScalarP where
  toFun f t := w t.1 • f t
  map_add' f g := by funext t; simp [smul_add]
  map_smul' c f := by funext t; simp [smul_comm c]

theorem weight_atom (w : A.FaceT → ℂ_[2]) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) :
    A.weight w (atom (s,a) e) = w s • atom (s,a) e := by
  funext t
  change w t.1 • atom (s,a) e t = w s • atom (s,a) e t
  rw [mono_at]
  split
  · next h => rw [h]
  · simp

theorem rankGe.weight {f : A.ScalarP} (hf : A.rankGe r f) (w : A.FaceT → ℂ_[2]) :
    A.rankGe r (A.weight w f) := by
  intro s a hs
  change w s • f (s,a) = _
  rw [hf s a hs,smul_zero]

theorem commute_chart_conn (A : Family n K N) (i j : Fin n) (x : Rat n) :
    A.conn i (A.conn j x) = A.conn j (A.conn i x) :=
  twice (Ratio.comm _ _) (by rw [Derivation.map_smul,Derivation.map_smul,Ratio.comm]) x

theorem vertical.zero (A : Family n K N) (r : ℕ) : A.vertical r 0 :=
  ⟨fun _ => 0,fun _ => onRanks.zero _ _,0,onRanks.zero _ _,by simp⟩

theorem vertical.add {f g : Rat n} (hf : A.vertical r f) (hg : A.vertical r g) :
    A.vertical r (f+g) := by
  obtain ⟨x,hx,u,hu,rfl⟩ := hf
  obtain ⟨y,hy,v,hv,rfl⟩ := hg
  refine ⟨fun i => x i + y i,fun i => (hx i).add (hy i),u+v,hu.add hv,?_⟩
  simp only [map_add,sum_add_distrib]
  abel

theorem vertical.smul {f : Rat n} (hf : A.vertical r f) (c : ℂ_[2]) :
    A.vertical r (c • f) := by
  obtain ⟨x,hx,u,hu,rfl⟩ := hf
  exact ⟨fun i => c • x i,fun i => (hx i).smul c,c • u,hu.smul c,
    by simp only [smul_add,Finset.smul_sum,map_smul]⟩

theorem vertical.upper {f : Rat n} (hf : A.onRanks (r+1) f) : A.vertical r f :=
  ⟨fun _ => 0,fun _ => onRanks.zero _ _,f,hf,by simp⟩

namespace Comparison

variable (C : A.Comparison)

theorem coeff_rank (i : Fin n) {f : A.ScalarP} (hf : A.rankGe r f) :
    A.rankGe r (C.coeffP i f) := by
  obtain ⟨_,_,h⟩ := C.divided
  obtain ⟨g,hg,he,_⟩ := h r i 1 f hf
  have heq : g = C.coeffP i f := C.inj_scalar (by rw [he,C.unpack_coeff];simp)
  exact heq ▸ hg

include C in
theorem conn_rank (i : Fin n) {x : Rat n} (hx : A.onRanks r x) :
    A.onRanks r (A.conn i x) := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨_,C.coeff_rank i hf,C.unpack_coeff i f⟩

include C in
theorem conn_vertical (i : Fin n) {x : Rat n} (hx : A.vertical r x) :
    A.vertical r (A.conn i x) := by
  obtain ⟨f,hf,g,hg,rfl⟩ := hx
  exact ⟨fun j => A.conn i (f j),fun j => C.conn_rank i (hf j),
    A.conn i g,C.conn_rank i hg,by simp only [map_add,map_sum,commute_chart_conn A i]⟩

def tangent (i : Fin n) : Module.End ℂ_[2] A.ScalarP :=
  ∑ k, (C.coeffP k).comp (A.weight fun s => (A.chart s).b i k)

theorem tangent_atom (i : Fin n) (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    C.tangent i (atom (s,a) e) =
      ∑ k, ((A.chart s).b i k) • C.coeffP k (atom (s,a) e) := by
  simp only [tangent,LinearMap.sum_apply,LinearMap.comp_apply,weight_atom,map_smul]

theorem unpack_tangent (i : Fin n) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) :
    A.unpackScalar (C.tangent i (atom (s,a) e)) =
      ∑ k, ((A.chart s).b i k) • A.conn k (A.scalar s a e) := by
  simp only [tangent_atom,map_sum,map_smul,C.unpack_coeff,unpackScalar_atom]

theorem tangent_rank (i : Fin n) {f : A.ScalarP} (hf : A.rankGe r f) :
    A.rankGe r (C.tangent i f) := by
  rw [tangent,LinearMap.sum_apply]
  exact (A.rankSpace r).sum_mem fun k _ => C.coeff_rank k (hf.weight _)

def block (r : ℕ) (i : Fin n) : Module.End ℂ_[2] A.ScalarP :=
  (A.atRank r).comp (C.tangent i)

theorem block_def (r : ℕ) (i : Fin n) (f : A.ScalarP) :
    C.block r i f = A.atRank r (C.tangent i f) := rfl

theorem block_vertical (i : Fin n) {f : A.ScalarP} (hf : A.scalarLayer i.val f) :
    A.vertical i.val (A.unpackScalar (C.block i.val i f) - A.conn i (A.unpackScalar f)) := by
  let t := C.tangent i f
  let w (k : Fin n) := A.weight (fun s => (A.chart s).b i k) f
  let h (k : Fin n) := A.unpackScalar (w k)
  have ht : A.unpackScalar t = ∑ k, A.conn k (h k) := by
    simp only [t,tangent,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,C.unpack_coeff,h,w]
  have hw (k : Fin n) (hk : ¬ k.val < i.val) : w k = if k = i then f else 0 := by
    funext ⟨s,a⟩
    change (A.chart s).b i k • f (s,a) = _
    by_cases hs : s.val.card = i.val
    · have h₁ : k ∉ A.axes s := mt (A.axes_iff _ _).mp (by rw [hs];exact hk)
      rw [A.tail_dual s h₁]
      split <;> simp
    rw [hf.rank _ _ hs,smul_zero]
    split <;> simp [hf.rank s a hs]
  have ht' : A.unpackScalar t = (∑ k : Fin n with k.val < i.val, A.conn k (h k))
      + A.conn i (A.unpackScalar f) := by
    rw [ht,← sum_filter_add_sum_filter_not _ (fun k : Fin n => k.val < i.val)]
    congr 1
    rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,lt_irrefl _⟩)]
    · simp [h,hw i (lt_irrefl _)]
    intro j hj hji
    simp [h,hw j (mem_filter.mp hj).2,hji]
  have hrest := (C.tangent_rank i hf.ge).rest
  refine ⟨h,fun k => ⟨w k,hf.ge.weight _,rfl⟩,-A.unpackScalar (t - A.atRank i.val t),?_,?_⟩
  · exact ⟨-(t - A.atRank i.val t),(A.rankSpace _).neg_mem hrest,map_neg _ _⟩
  rw [map_sub,ht']
  change A.unpackScalar (A.atRank i.val t) - _ = _
  abel

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAHoriz -/
section
/-!
# Components of the horizontal differential
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

theorem exterior_chart (A : Family n K N) (s : A.FaceT)
    (v : Sheet 2 (Fin n)) (x : Rat n) :
    A.delta (simple v x) =
      ∑ i, simple (up ((A.chart s).a i) v)
        (∑ k, (A.chart s).b i k • A.conn k x) := by
  let a := (A.chart s).a
  let b := (A.chart s).b
  have he (j k : Fin n) : (∑ i, a i j * b i k) = if k = j then 1 else 0 := by
    simp_rw [mul_comm (a _ j)]
    exact Coordinates.reverse_paired (A.chart s).dual k (mem_univ _) j (mem_univ _)
  rw [delta,exterior_simple]
  simp_rw [simple_up]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← map_sum]
  congr 1
  simp_rw [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul]
  change _ = ∑ k, (∑ i, a i j * b i k) • A.conn k x
  simp [he,ite_smul]

def covers (r : ℕ) (T : Finset (Fin n)) : Prop := ∀ i : Fin n, i.val < r → i ∈ T

theorem covers.axes {T : Finset (Fin n)} (ht : covers r T)
    {s : A.FaceT} (hs : s.val.card = r) : A.axes s ⊆ T :=
  fun _ hi => ht _ (((A.axes_iff _ _).mp hi).trans_eq hs)

theorem covers.erase {T : Finset (Fin n)} (ht : covers r T) {i : Fin n} (hi : r ≤ i.val) :
    covers r (T.erase i) := fun _ hk =>
  mem_erase.mpr ⟨fun h => (hk.trans_le hi).ne (congrArg Fin.val h),ht _ hk⟩

theorem covers.insert {T : Finset (Fin n)} (ht : covers r T) (i : Fin n) :
    covers r (insert i T) := fun _ hk => mem_insert_of_mem (ht _ hk)

def supportedFrom (A : Family n K N) (r : ℕ) (f : A.FormsP) : Prop :=
  ∀ s a T, s.val.card < r → f (s,a,T) = 0

theorem supportedFrom.read {f : A.FormsP} (hf : A.supportedFrom r f) (U : Finset (Fin n)) :
    A.rankGe r (A.read U f) := by
  intro s a hs
  rw [read_at]
  simp [hf s a _ hs]

theorem rankGe.truncate {f : A.ScalarP} (hf : A.rankGe (r+1) f) : A.atRank r f = 0 := by
  funext ⟨s,a⟩
  rw [atRank_apply]
  split
  · exact hf _ _ (by omega)
  rfl

namespace Comparison

variable (C : A.Comparison)

theorem read_D (U : Finset (Fin n)) (f : A.FormsP) :
    A.read U (C.D f) = ∑ i ∈ U, sgn 2 U i • C.coeffP i (A.read (U.erase i) f) := by
  apply C.inj_scalar
  rw [A.unpack_read,C.unpack_D,delta,exterior,LinearMap.sum_apply,Finset.sum_apply,map_sum]
  simp only [map_smul,C.unpack_coeff,A.unpack_read,directed,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem read_rank {f : A.FormsP} (hf : A.supportedFrom r f) (U : Finset (Fin n)) :
    A.rankGe r (A.read U (C.D f)) := by
  rw [C.read_D]
  exact (A.rankSpace r).sum_mem fun i _ =>
    (C.coeff_rank i (hf.read (U.erase i))).smul _

theorem form_rank {f : A.FormsP} (hf : A.supportedFrom r f) (hl : A.low_poly f) :
    A.supportedFrom r (C.D f) := by
  intro s a T hs
  by_cases ht : A.axes s ⊆ T
  · have he := C.read_rank hf T s a hs
    rw [A.read_local _ _ _ ht] at he
    exact (smul_eq_zero.mp he).resolve_left (A.diagonal_ne _)
  exact low_poly.vanish (C.meek _ hl) ht

theorem read_D_atom (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n))
    (e : Index (Var n)) (ht : A.axes s ⊆ T) (U : Finset (Fin n)) :
    A.read U (C.D (atom (s,a,T) e)) = ∑ i ∈ U with s.val.card ≤ i.val,
      sgn 2 U i • C.tangent i (A.read (U.erase i) (atom (s,a,T) e)) := by
  apply C.inj_scalar
  rw [A.unpack_read,C.unpack_D,A.unpack_atom,A.exterior_chart s,Finset.sum_apply,map_sum]
  let V := U.filter fun i => s.val.card ≤ i.val
  refine (sum_subset (subset_univ V) ?_).symm.trans ?_
  · intro i _ hi
    by_cases hi' : i ∈ A.axes s
    · rw [up_kill _ (ht hi'),simple_zero]
      rfl
    have hin : i ∉ U := fun h => hi (mem_filter.mpr
      ⟨h,le_of_not_gt (mt (A.axes_iff _ _).mpr hi')⟩)
    rw [A.tail_up s hi',simple_at,wedge_def,ite_eq_right hin,zero_smul]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hiU,hge⟩ := mem_filter.mp hi
  have hi' : i ∉ A.axes s := mt (A.axes_iff _ _).mp (not_lt.mpr hge)
  rw [A.tail_up s hi',simple_at,wedge_def,ite_eq_left hiU,mul_smul,A.read_atom,
    map_smul,map_smul,map_smul,C.unpack_tangent]



theorem project_read_D {f : A.FormsP} (hf : A.supportedFrom r f) (hl : A.low_poly f)
    (U : Finset (Fin n)) :
    A.atRank r (A.read U (C.D f)) = ∑ i ∈ U with r ≤ i.val,
      sgn 2 U i • C.block r i (A.atRank r (A.read (U.erase i) f)) := by
  let lhs := (A.atRank r).comp ((A.read U).comp C.D)
  let rhs := ∑ i ∈ U with r ≤ i.val,
    sgn 2 U i • (C.block r i).comp ((A.atRank r).comp (A.read (U.erase i)))
  have hrhs (g : A.FormsP) : rhs g = ∑ i ∈ U with r ≤ i.val,
      sgn 2 U i • C.block r i (A.atRank r (A.read (U.erase i) g)) := by
    simp only [rhs,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  rw [← hrhs]
  apply poly_eq lhs rhs f
  rintro ⟨s,a,T⟩ e he
  have hs : r ≤ s.val.card := le_of_not_gt fun h => he (by rw [hf s a T h];rfl)
  let x : A.FormsP := atom (s,a,T) e
  have hx : A.supportedFrom s.val.card x := by
    intro t b V ht
    exact (mono_at _ _ _).trans (ite_eq_right (fun h => ht.ne
      (congrArg (fun u : A.Tag => u.1.val.card) h)))
  rw [hrhs]
  change A.atRank r (A.read U (C.D x)) = ∑ i ∈ U with r ≤ i.val,
    sgn 2 U i • C.block r i (A.atRank r (A.read (U.erase i) x))
  rcases hs.eq_or_lt with h|h
  · subst r
    have ht := hl.entry he
    have hread (V : Finset (Fin n)) : A.atRank s.val.card (A.read V x) = A.read V x := by
      dsimp only [x]
      rw [A.read_atom,map_smul,(layer_atom rfl ht.2 (a:=a)).at_rank]
    rw [show x = _ from rfl,C.read_D_atom s a T e ht.1 U,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,hread,block_def]
  have hx' : A.supportedFrom (r+1) x := fun t b V ht => hx t b V (ht.trans_le h)
  rw [(C.read_rank hx' U).truncate]
  symm
  exact sum_eq_zero fun i _ => by rw [(hx'.read _).truncate,map_zero,smul_zero]

theorem project_write {T : Finset (Fin n)} (_ht : covers r T) (f : A.ScalarP)
    (hf : A.scalarLayer r f) :
    A.supportedFrom r (A.write T f) := by
  intro s a U hs
  rw [A.write_at,hf.rank _ _ hs.ne,smul_zero,ite_self]

theorem write_read {T U : Finset (Fin n)} (hu : covers r U) (f : A.ScalarP)
    (hf : A.scalarLayer r f) :
    A.atRank r (A.read U (A.write T f)) = if U = T then f else 0 := by
  funext ⟨s,a⟩
  rw [atRank_apply]
  split
  · next hs =>
    rw [A.read_local _ _ _ (hu.axes hs),A.write_at]
    split
    · rw [smul_smul,mul_inv_cancel₀ (A.diagonal_ne s),one_smul]
    rw [smul_zero]
    rfl
  · next hs =>
    split
    · exact (hf.rank s a hs).symm
    rfl

theorem project_single {i : Fin n} (hi : r ≤ i.val) {T : Finset (Fin n)}
    (ht : covers r T) (hit : i ∉ T) (f : A.ScalarP) (hf : A.scalarLayer r f) :
    A.atRank r (A.read (insert i T) (C.D (A.write T f))) =
      sgn 2 T i • C.block r i f := by
  rw [C.project_read_D (project_write ht f hf) (hf.write ht)]
  rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_insert_self ..,hi⟩)]
  · rw [erase_insert hit,write_read ht f hf,ite_eq_left rfl,sgn_insert]
  intro j hj hji
  have he : (insert i T).erase j ≠ T := fun he =>
    hit (he ▸ (mem_erase.mpr ⟨hji.symm,mem_insert_self _ _⟩ : i ∈ (insert i T).erase j))
  rw [write_read ((ht.insert i).erase (mem_filter.mp hj).2) f hf,ite_eq_right he,map_zero,smul_zero]

theorem block_layer {i : Fin n} (hi : r ≤ i.val) {f : A.ScalarP} (hf : A.scalarLayer r f) :
    A.scalarLayer r (C.block r i f) := by
  let T := univ.erase i
  have ht : covers r T := covers.erase (fun _ _ => mem_univ _) hi
  have he := C.project_single hi ht (notMem_erase i _) f hf
  have hl : A.low_poly (C.D (A.write T f)) := C.meek _ (hf.write ht)
  have h := (A.Layer r).smul_mem (sgn 2 T i) (hl.project (insert i T) r)
  rw [he,smul_smul,sgn_self,one_smul] at h
  exact h

def B (i : Fin n) : Module.End ℂ_[2] (A.Layer i.val) :=
  (C.block i.val i).restrict (fun _ h => C.block_layer le_rfl h)

theorem B_def (i : Fin n) (f : A.Layer i.val) :
    (C.B i f).val = C.block i.val i f.val := rfl

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end
