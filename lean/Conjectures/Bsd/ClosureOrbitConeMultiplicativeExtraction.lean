import Mathlib
namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M]

structure Law (K : Set (M → ℝ)) (C : M → ℝ) : Prop where
  comp : IsCompact K
  ne : K.Nonempty
  norm : ∀ p ∈ K, p 1 = 1
  pos : ∀ p ∈ K, ∀ x, 0 ≤ p x
  cap : ∀ p ∈ K, ∀ y t, p (y*t) ≤ C y * p t
  move : ∀ p ∈ K, ∀ t, 0 < p t → (fun y => p (y*t) / p t) ∈ K
  mix : ∀ p ∈ K, ∀ (n : ℕ) (a : ℕ → ℝ) (t : ℕ → M), (∀ i, 0 ≤ a i) →
    0 < ∑ i ∈ Finset.range n, a i * p (t i) →
    (fun y => (∑ i ∈ Finset.range n, a i * p (y*t i)) /
      ∑ i ∈ Finset.range n, a i * p (t i)) ∈ K

variable {K : Set (M → ℝ)} {C : M → ℝ}
lemma Law.bound (h : Law K C) {p} (hp : p ∈ K) (y) : p y ≤ C y := by
  simpa [h.norm p hp] using h.cap p hp y 1
lemma Law.Cpos (h : Law K C) (y) : 0 ≤ C y := by
  obtain ⟨p,hp⟩ := h.ne
  exact (h.pos p hp y).trans (h.bound hp y)

noncomputable def A (x : M) (n : ℕ) (u : ℝ) (p : M → ℝ) :=
  ∑ i ∈ Finset.range (n+1), u^i * p (x^i)

lemma pick (h : Law K C) (x : M) (nonzero : ∃ p ∈ K, 0 < p x)
    (n : ℕ) (hn : 0 < n) (L : ℝ) (lh : 1 < L) :
    ∃ u : ℝ, 0 < u ∧ (∀ p ∈ K, A x n u p ≤ L) ∧ ∃ p ∈ K, A x n u p = L := by
  let m (u : ℝ) := sSup (A x n u '' K)
  have ac : Continuous (Function.uncurry (A x n)) := by
    change Continuous (fun a : ℝ × (M → ℝ) => ∑ i ∈ Finset.range (n+1), a.1^i * a.2 (x^i))
    fun_prop
  have mc : Continuous m := h.comp.continuous_sSup ac
  have attain (u : ℝ) : (∀ p ∈ K, A x n u p ≤ m u) ∧ ∃ p ∈ K, A x n u p = m u := by
    have cu : Continuous (A x n u) := by unfold A; fun_prop
    obtain ⟨p,hp,b⟩ := h.comp.exists_isMaxOn h.ne cu.continuousOn
    have eq : m u = A x n u p := by
      apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (h.ne.image _)
      · rintro _ ⟨q,hq,rfl⟩; exact b hq
      · exact fun v hv => ⟨_,⟨p,hp,rfl⟩,hv⟩
    rw [eq]
    exact ⟨fun q hq => b hq,p,hp,rfl⟩
  have zero : m 0 = 1 := by
    obtain ⟨p,hp,q⟩ := (attain 0).2
    rw [← q,A,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [h.norm p hp]
    · intro i _ ne
      rw [zero_pow ne,zero_mul]
  obtain ⟨p,hp,px⟩ := nonzero
  let R := L / p x
  have lp : 0 < L := by linarith
  have rp : 0 ≤ R := by unfold R; positivity
  have lb : L ≤ m R := by
    refine le_trans ?_ ((attain R).1 p hp)
    unfold A
    have h1 := Finset.single_le_sum (f:=fun i => R^i * p (x^i))
      (fun i _ => mul_nonneg (pow_nonneg rp _) (h.pos p hp _))
      (mem_range.mpr (show 1 < n+1 by omega))
    rwa [pow_one,pow_one,show R*p x = L from div_mul_cancel₀ _ px.ne'] at h1
  obtain ⟨u,⟨lo,_⟩,he⟩ := intermediate_value_Icc rp mc.continuousOn (show L ∈ Icc (m 0) (m R)
    from ⟨zero.le.trans lh.le,lb⟩)
  have up : 0 < u := lo.lt_of_ne (by rintro rfl; linarith)
  exact ⟨u,up,he ▸ (attain u)⟩
end OrbitBarycenter

namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M] {K : Set (M → ℝ)} {C : M → ℝ}
variable {x : M} {u L : ℝ} {n : ℕ}

lemma slide (h : Law K C) (up : 0 < u) (_lp : 0 ≤ L)
    {i : ℕ} (cap : ∀ q ∈ K, u^i * q (x^i) ≤ L)
    {p} (hp : p ∈ K) (t : M) : u^i * p (x^i*t) ≤ L*p t := by
  rcases (h.pos p hp t).eq_or_lt with z|l
  · have w := h.cap p hp (x^i) t
    rw [← z,mul_zero] at w ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) w
  · have a := cap _ (h.move p hp t l)
    rwa [← mul_div_assoc,div_le_iff₀ l] at a

lemma ceiling (h : Law K C) (up : 0 < u) (lp : 0 < L)
    (hn : 0 < n) (hnl : L^2 ≤ (n:ℝ)+1)
    (bd : ∀ p ∈ K, A x n u p ≤ L) :
    (∀ p ∈ K, u^n * p (x^n) ≤ 1) ∧ ∀ i : ℕ, ∀ p ∈ K, u^i * p (x^i) ≤ L := by
  have low (i : ℕ) (le : i ≤ n) (p) (hp : p ∈ K) : u^i * p (x^i) ≤ L :=
    (Finset.single_le_sum (f:=fun i => u^i * p (x^i))
      (fun i _ => mul_nonneg (pow_nonneg up.le _) (h.pos p hp _))
      (mem_range.mpr (Nat.lt_succ_of_le le))).trans (bd p hp)
  have endpt (p) (hp : p ∈ K) : u^n * p (x^n) ≤ 1 := by
    have point (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
        u^n*p (x^n) ≤ L*(u^i*p (x^i)) := by
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      have t := slide h up lp.le (low (n-i) (Nat.sub_le _ _)) hp (x^i)
      have l := mul_le_mul_of_nonneg_right t (pow_nonneg up.le i)
      rw [← pow_add,Nat.sub_add_cancel le,mul_right_comm,← pow_add,Nat.sub_add_cancel le] at l
      exact l.trans_eq (by ring)
    have aux := Finset.sum_le_sum point
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_sum] at aux
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)+1)
    exact aux.trans ((mul_le_mul_of_nonneg_left (bd p hp) lp.le).trans
      (by rw [mul_one,← sq]; exact hnl))
  refine ⟨endpt,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro p hp
    rcases le_total i n with l|l
    · exact low i l p hp
    have k := slide h up zero_le_one endpt hp (x^(i-n))
    rw [← pow_add,Nat.add_sub_of_le l,one_mul] at k
    have y := mul_le_mul_of_nonneg_left k (pow_nonneg up.le (i-n))
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel l] at y
    exact y.trans (ih (i-n) (by omega) p hp)
end OrbitBarycenter

namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M] {K : Set (M → ℝ)} {C : M → ℝ}
variable {x : M} {u L : ℝ} {n : ℕ}

lemma average (h : Law K C) (up : 0 < u) (lp : 1 < L)
    (last : ∀ p ∈ K, u^n * p (x^n) ≤ 1)
    (attain : ∃ p ∈ K, A x n u p = L) :
    ∃ q ∈ K, ∀ y : M, |u*q (x*y) - q y| ≤ C y / (L-1) := by
  obtain ⟨p,hp,eq⟩ := attain
  let T (y : M) (i : ℕ) := u^i * p (y * x^i)
  let s (y : M) := ∑ i ∈ Finset.range n, T y i
  have sl : L-1 ≤ s 1 := by
    unfold s T
    simp only [one_mul]
    rw [A,sum_range_succ] at eq
    linarith [last p hp]
  have sp : 0 < s 1 := (sub_pos.mpr lp).trans_le sl
  let q (y) := s y / s 1
  have hk : q ∈ K := by
    have sone : s 1 = ∑ i ∈ Finset.range n, u^i * p (x^i) := by simp [s,T]
    unfold q
    simp only [sone]
    exact h.mix p hp n (fun i => u^i) (fun i => x^i) (fun _ => by positivity) (sone ▸ sp)
  refine ⟨q,hk,?_⟩
  intro y
  have shift (i : ℕ) : u * T (x*y) i = T y (i+1) := by
    unfold T
    rw [pow_succ',pow_succ',mul_assoc u]
    congr 2
    ac_rfl
  have diff : u*s (x*y) - s y = T y n - T y 0 := by
    unfold s
    rw [mul_sum]
    simp only [shift]
    rw [← sum_sub_distrib,sum_range_sub]
  have y0 : T y 0 = p y := by simp [T]
  have yn : T y n ≤ C y := by
    refine (mul_le_mul_of_nonneg_left (h.cap p hp y (x^n)) (pow_nonneg up.le n)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (h.Cpos _) (last _ hp)
  have ynp : 0 ≤ T y n := mul_nonneg (by positivity) (h.pos p hp _)
  unfold q
  rw [← mul_div_assoc,← sub_div,diff,y0,abs_div,abs_of_pos sp]
  exact div_le_div₀ (h.Cpos _) (abs_le.mpr (by constructor <;> linarith [h.bound hp y,h.pos p hp y]))
    (sub_pos.mpr lp) sl
end OrbitBarycenter

namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M] {K : Set (M → ℝ)} {C : M → ℝ}
variable {x : M} {u L : ℝ} {n : ℕ}

lemma eigen (h : Law K C) (x : M) : ∃ q ∈ K, (∀ y, q (x*y) = q x * q y) ∧
    ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, p (x^n) < b^n := by
  by_cases nonzero : ∃ p ∈ K, 0 < p x
  swap
  · push Not at nonzero
    obtain ⟨q,hq⟩ := h.ne
    have eq (p) (hp : p ∈ K) (y) : p (x*y) = 0 := by
      rw [mul_comm]
      apply le_antisymm _ (h.pos p hp _)
      exact (h.cap p hp _ _).trans (mul_nonpos_of_nonneg_of_nonpos (h.Cpos _) (nonzero _ hp))
    have q0 : q x = 0 := le_antisymm (nonzero _ hq) (h.pos _ hq x)
    refine ⟨q,hq,fun y => by rw [q0,zero_mul,eq q hq],?_⟩
    intro b hb
    rw [q0] at hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro p hp
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ',eq _ hp]
    positivity
  let L (k : ℕ) : ℝ := (k:ℝ)+2
  have take (k : ℕ) : ∃ (u : ℝ) (q : M → ℝ), 0 < u ∧ q ∈ K ∧
      (∀ y, |u*q (x*y) - q y| ≤ C y / (L k-1)) ∧
      (∀ i : ℕ, ∀ p ∈ K, u^i * p (x^i) ≤ L k) := by
    let n := (k+2)^2
    have lp : 1 < L k := by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hn : 0 < n := by unfold n; positivity
    obtain ⟨u,up,bd,hit⟩ := pick h x nonzero n hn (L k) lp
    have le : L k ^ 2 ≤ (n:ℝ)+1 := by unfold L n; push_cast; linarith
    obtain ⟨last,all⟩ := ceiling h up (zero_lt_one.trans lp) hn le bd
    obtain ⟨q,hq,ha⟩ := average h up lp last hit
    exact ⟨u,q,up,hq,ha,all⟩
  choose u q hu hq ha all using take
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨r,hr,lim⟩ := h.comp.ultrafilter_le_nhds (v.map q) (by
    rw [Ultrafilter.coe_map,Filter.le_principal_iff,Filter.mem_map]
    exact Eventually.of_forall hq)
  have conv : Tendsto q v (𝓝 r) := by rwa [Ultrafilter.coe_map] at lim
  have cv := tendsto_pi_nhds.mp conv
  have grow : Tendsto (fun k => L k-1) (v : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun k => by unfold L; linarith) (tendsto_natCast_atTop_atTop.mono_left hv)
  have eq (y : M) : Tendsto (fun k => u k * q k (x*y)) (v : Filter ℕ) (𝓝 (r y)) := by
    have t : Tendsto (fun k => u k*q k (x*y) - q k y) (v : Filter ℕ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => ha k y) (tendsto_const_nhds.div_atTop grow))
    simpa using t.add (cv y)
  have one : Tendsto (fun k => u k * q k x) (v : Filter ℕ) (𝓝 1) := by
    simpa [h.norm r hr] using eq 1
  refine ⟨r,hr,?_,?_⟩
  · intro y
    have e := tendsto_nhds_unique_of_eventuallyEq (one.mul (cv (x*y))) ((cv x).mul (eq y))
      (Eventually.of_forall fun k => by ring)
    simpa using e
  · intro b hb
    have e := (cv x).eventually_lt (one.const_mul b) (by simpa)
    obtain ⟨k,hk⟩ := e.exists
    have t : 1 < u k * b := by
      by_contra! hn
      have hh := mul_le_of_le_one_left (h.pos _ (hq k) x) hn
      linarith
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt t).eventually (eventually_gt_atTop (L k))] with n hn
    intro p hp
    rw [mul_pow] at hn
    exact lt_of_mul_lt_mul_left ((all k n p hp).trans_lt hn) (pow_nonneg (hu k).le _)
end OrbitBarycenter

namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M] {K : Set (M → ℝ)} {C : M → ℝ}
variable {x : M} {u L : ℝ} {n : ℕ}

lemma clAll {U : Type*} {V : Sort*} [TopologicalSpace U] {F : V → U → Prop}
    (h : ∀ v, IsClosed {u | F v u}) : IsClosed {u | ∀ v, F v u} := by
  rw [show {u | ∀ v, F v u} = ⋂ v, {u | F v u} by ext; simp]
  exact isClosed_iInter h

def slice (x : M) (c : ℝ) : Set (M → ℝ) := {p | ∀ y, p (x*y) = c * p y}

lemma restrict (h : Law K C) (x : M) (c : ℝ) (ne : (K ∩ slice x c).Nonempty) :
    Law (K ∩ slice x c) C := by
  have cl : IsClosed (slice x c) := clAll fun y =>
    isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply y))
  refine ⟨h.comp.inter_right cl,ne,fun p hp => h.norm p hp.1,
    fun p hp => h.pos p hp.1,fun p hp => h.cap p hp.1,?_,?_⟩
  · rintro p ⟨hp,he⟩ t ht
    refine ⟨h.move p hp t ht,?_⟩
    intro y
    change ∀ y, p (x*y) = c * p y at he
    dsimp
    rw [mul_assoc,he,mul_div_assoc]
  · rintro p ⟨hp,he⟩ n a t ha ht
    refine ⟨h.mix p hp n a t ha ht,?_⟩
    intro y
    change ∀ y, p (x*y) = c * p y at he
    dsimp
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc x,he,mul_left_comm]

lemma slice_val (h : Law K C) {p : M → ℝ} {c : ℝ}
    (hp : p ∈ K ∩ slice x c) : p x = c := by
  simpa [h.norm p hp.1] using hp.2 1

lemma common (h : Law K C) : ∃ p ∈ K, ∀ x y, p (x*y) = p x * p y := by
  classical
  let E (x : M) : Set (M → ℝ) := {p | ∀ y, p (x*y) = p x * p y}
  have cl (x) : IsClosed (E x) := clAll fun y =>
    isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))
  suffices (K ∩ ⋂ x, E x).Nonempty by
    obtain ⟨p,hp,he⟩ := this
    exact ⟨p,hp,mem_iInter.mp he⟩
  apply h.comp.inter_iInter_nonempty E cl
  intro s
  induction s using Finset.induction_on generalizing K with
  | empty => simpa using h.ne
  | @insert z s _ ih =>
    obtain ⟨q,hq,hfix,_⟩ := eigen h z
    obtain ⟨p,hp,he⟩ := ih (restrict h z (q z) ⟨q,hq,hfix⟩)
    refine ⟨p,hp.1,mem_iInter₂.mpr fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hh
    · intro y
      rw [slice_val h hp]
      exact hp.2 y
    · exact mem_iInter₂.mp he i hh
end OrbitBarycenter

namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M] {K : Set (M → ℝ)} {C : M → ℝ}
variable {x : M} {u L : ℝ} {n : ℕ}

def good (p q : M → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x*t) ≤ ∑ i, b i * p (y i*t)) →
    ∀ t, a * q (x*t) ≤ ∑ i, b i * q (y i*t)

def space (p C : M → ℝ) : Set (M → ℝ) :=
  {q | q 1 = 1 ∧ (∀ y, 0 ≤ q y) ∧ (∀ y t, q (y*t) ≤ C y * q t) ∧ good p q}

lemma space_closed (p C : M → ℝ) : IsClosed (space p C) := by
  have cg : IsClosed {q | good p q} := by
    unfold good
    apply clAll; intro I
    apply clAll; intro inst
    apply clAll; intro a
    apply clAll; intro b
    apply clAll; intro x
    apply clAll; intro y
    apply clAll; intro hyp
    apply clAll; intro t
    exact isClosed_le (continuous_const.mul (continuous_apply _))
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply _))
  have cn : IsClosed {q : M → ℝ | ∀ y, 0 ≤ q y} :=
    clAll fun y => isClosed_le continuous_const (continuous_apply _)
  have cu : IsClosed {q : M → ℝ | ∀ y t, q (y*t) ≤ C y * q t} :=
    clAll fun y => clAll fun t => isClosed_le (continuous_apply _)
      (continuous_const.mul (continuous_apply _))
  exact (isClosed_eq (continuous_apply _) continuous_const).inter (cn.inter (cu.inter cg))

lemma space_compact (p C : M → ℝ) : IsCompact (space p C) := by
  refine (isCompact_univ_pi (fun y : M => isCompact_Icc (a := (0:ℝ)) (b := C y))).of_isClosed_subset
    (space_closed p C) ?_
  rintro q ⟨norm,pos,cap,_⟩ y _
  exact ⟨pos y,by simpa [norm] using cap y 1⟩

end OrbitBarycenter

namespace OrbitBarycenter
open Set Finset Real Filter Topology
variable {M : Type*} [CommMonoid M] {K : Set (M → ℝ)} {C : M → ℝ}
variable {x : M} {u L : ℝ} {n : ℕ}

lemma mix_mem {p q : M → ℝ} (hq : q ∈ space p C) (n : ℕ)
    (a : ℕ → ℝ) (t : ℕ → M) (ha : ∀ i, 0 ≤ a i)
    (hd : 0 < ∑ i ∈ Finset.range n, a i * q (t i)) :
    (fun y => (∑ i ∈ Finset.range n, a i * q (y*t i)) /
      ∑ i ∈ Finset.range n, a i * q (t i)) ∈ space p C := by
  obtain ⟨_,pos,cap,inheritQ⟩ := hq
  refine ⟨?_,?_,?_,?_⟩
  · simp only [one_mul,div_self hd.ne']
  · intro y
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (pos _)) hd.le
  · intro y z
    dsimp
    rw [← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hd.le
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc y,mul_left_comm (C y)]
    exact mul_le_mul_of_nonneg_left (cap _ _) (ha _)
  · intro I inst r b x y hyp z
    simp only [← mul_div_assoc,← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hd.le
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
    apply Finset.sum_le_sum
    intro i _
    have hc := mul_le_mul_of_nonneg_left (inheritQ I r b x y hyp (z*t i)) (ha i)
    rw [Finset.mul_sum] at hc
    simp only [mul_assoc x z,mul_assoc (y _) z,mul_left_comm r (a i),mul_left_comm (b _) (a i)]
    exact hc

lemma laws {p : M → ℝ} (hp : p ∈ space p C) : Law (space p C) C := by
  refine ⟨space_compact p C,⟨p,hp⟩,fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2.1,?_,
    fun _ h => mix_mem h⟩
  intro q hq t ht
  simpa using mix_mem hq 1 (fun _ => 1) (fun _ => t) (fun _ => zero_le_one) (by simpa)
end OrbitBarycenter

open OrbitBarycenter in
theorem Conjectures.Bsd.ClosureOrbitConeMultiplicativeExtraction : (by classical exact ∀ {M : Type*} [CommMonoid M] (p : M → ℝ), (∀ x, 0 ≤ p x) → p 1 = 1 → (∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) → ∀ x : M, ∃ q : M →* ℝ, (∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M), (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) → a * q x ≤ ∑ i, b i * q (y i)) ∧ ∀ b, q x < b → ∀ᶠ n : ℕ in Filter.atTop, p (x ^ n) < b ^ n) := by
  intro M _ p hn h1 hu x
  choose C hc using hu
  have hp : p ∈ space p C := ⟨h1,hn,hc,by intro I _ a b z y h; exact h⟩
  have h := laws hp
  obtain ⟨r,hr,he,g⟩ := eigen h x
  obtain ⟨q,hq,hm⟩ := common (restrict h x (r x) ⟨r,hr,he⟩)
  refine ⟨⟨⟨q,hq.1.1⟩,hm⟩,?_,?_⟩
  · intro I _ a b z y ha
    simpa using hq.1.2.2.2 I a b z y ha 1
  · intro b hb
    change q x < b at hb
    rw [slice_val h hq] at hb
    exact (g b hb).mono fun _ e => e p hp
