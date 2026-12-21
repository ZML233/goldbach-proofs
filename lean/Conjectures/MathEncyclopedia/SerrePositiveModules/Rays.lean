import Conjectures.MathEncyclopedia.SerrePositiveModules.Reduction
import Conjectures.MathEncyclopedia.SerrePositiveModules.Towers

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
variable {R H M : Type u} [CommRing R] [CommRing H] [AddCommGroup M]

lemma flat_pair [Module R M] [Module.Flat R M] {a b : R}
    (hr : ∀ x y, a*x = b*y → b ∣ x) {u v : M}
    (he : a • u = b • v) : ∃ w, u = b • w := by
  have eq : ∑ i : Fin 2, ![a,-b] i • ![u,v] i = 0 := by
    simp [Fin.sum_univ_two,he]
  obtain ⟨n,c,y,hy,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero eq
  have hd (j) : b ∣ c 0 j := by
    apply hr _ (c 1 j)
    have h := hc j
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_mul,
      ←sub_eq_add_neg,sub_eq_zero] using h
  choose z hz using hd
  refine ⟨∑ j, z j • y j,?_⟩
  have h0 : u = ∑ j, c 0 j • y j := hy 0
  rw [h0,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hz,mul_smul]

variable [IsDomain R]

lemma var_pair [Module (PowerSeries R) M] [Module.Flat (PowerSeries R) M]
    {a : (PowerSeries R)} (ha : PowerSeries.constantCoeff a ≠ 0)
    {u v : M} (he : a • u = (PowerSeries.X:(PowerSeries R)) • v) : ∃ w, u = (PowerSeries.X:(PowerSeries R)) • w := by
  apply flat_pair _ he
  intro x y h
  have e := congrArg PowerSeries.constantCoeff h
  rw [map_mul,map_mul,PowerSeries.constantCoeff_X,zero_mul] at e
  exact PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp e).resolve_left ha)

variable [Algebra (PowerSeries R) H]

lemma regular_face [Module.Flat (PowerSeries R) H] {a : (PowerSeries R)}
    (ha : PowerSeries.constantCoeff a ≠ 0) :
    IsSMulRegular (face R H) (drop R H (algebraMap (PowerSeries R) H a)) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x
  obtain ⟨y,rfl⟩ := (Ideal.Quotient.mk_surjective x)
  change _ * drop R H y = 0 → drop R H y = 0
  rw [←map_mul,drop_zero,drop_zero]
  rintro ⟨z,hz⟩
  obtain ⟨w,hw⟩ := var_pair ha (u:=y) (v:=z) (by rw [Algebra.smul_def,Algebra.smul_def];exact hz)
  exact ⟨w,by rw [hw,Algebra.smul_def]⟩

lemma regular_face_p [Module.Flat (PowerSeries R) H] {p : ℕ} (hp : (p:R) ≠ 0) :
    IsSMulRegular (face R H) (p:face R H) := by
  have h := regular_face (H:=H) (a:=(p:(PowerSeries R))) (by rwa [map_natCast])
  rwa [map_natCast,map_natCast] at h

lemma unit_rad {I : Ideal H} [IsAdicComplete I H] {x : H} (h : x ∈ I.radical) :
    IsUnit (1-x) := by
  have e := (Ideal.radical_mono (IsAdicComplete.le_jacobson_bot I)) h
  rw [(Ideal.isRadical_jacobson _).radical] at e
  obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp e (-1)
  rw [Ideal.mem_bot,sub_eq_zero] at hz
  exact isUnit_iff_exists_inv.mpr ⟨z,by convert hz using 1;ring⟩

variable [IsLocalRing R]

lemma tau_mem : tau R H ∈ origin (PowerSeries R) H := Ideal.mem_map_of_mem _ ps_X_mem_max

lemma face_map : (origin (PowerSeries R) H).map (drop R H) = origin (PowerSeries R) (face R H) := by
  rw [origin,Ideal.map_map];rfl

lemma drop_ker : RingHom.ker (drop R H) ≤ origin (PowerSeries R) H := by
  intro x hx
  exact Ideal.mem_of_dvd _ ((drop_zero R H).mp hx) tau_mem

lemma origin_nat {p : ℕ} (hm : (p:R) ∈ maximalIdeal R) : (p:H) ∈ origin (PowerSeries R) H := by
  have hl : (p:(PowerSeries R)) ∈ maximalIdeal (PowerSeries R) := by rw [mem_ps_max,map_natCast];exact hm
  simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap (PowerSeries R) H) hl

end Serre
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.Ladder
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι] [IsLocalRing R]
  [IsNoetherianRing R] {p : ℕ} [hp : Fact p.Prime] {L : Ladder R ι p}
  {H : Type u} [CommRing H] [Algebra (PowerSeries R) H]

lemma nil_times_pow {A : Type u} [CommRing A] {x y : A} (n) (hn : 0 < n)
    (h : IsNilpotent (x*y^n)) : IsNilpotent (x*y) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨n*k,?_⟩
  rw [mul_pow,show x^(n*k) = x^(n*k-k)*x^k from (pow_sub_mul_pow _ (by
    exact Nat.le_mul_of_pos_left k hn)).symm,mul_assoc,pow_mul y]
  rw [mul_pow] at hk
  rw [hk,mul_zero]

lemma van_times {m} (i : ι) {x : L.A 0}
    (h : IsNilpotent (x*(L.atN 0).val i)) :
    IsNilpotent (L.walk (Nat.zero_le m) x * (L.atN m).val i) := by
  apply nil_times_pow (p^m) (pow_pos hp.out.pos _)
  rw [L.later,←map_mul]
  exact h.map _

lemma van_next (i : ι) {x : L.A 0} (h : IsNilpotent (x * (L.atN 0).val i))
    {g a : L.A 1} (e : g^p = p*a - L.tr 0 x) (n : ℕ) :
    ∃ y, IsNilpotent ((L.walk (Nat.succ_le_succ (Nat.zero_le n)) g * (L.atN (n+1)).val i)^p -
      p*y) := by
  let l := Nat.succ_le_succ (Nat.zero_le n)
  refine ⟨L.walk l a * ((L.atN (n+1)).val i)^p,?_⟩
  rw [mul_pow,←map_pow,e,map_sub,map_mul,map_natCast,←L.walk_one,←RingHom.comp_apply,
    ←L.walk_trans,sub_mul,mul_assoc,sub_sub_cancel_left,L.compat]
  have hn := van_times (m:=n) i h
  have ht := hn.map (L.tr n)
  rw [map_mul,←L.walk_one n,←RingHom.comp_apply,←L.walk_trans] at ht
  rw [L.walk_one n] at ht
  exact ht.neg

namespace Output
variable (w : L.Output H)
include w in
lemma complete : IsAdicComplete (origin (PowerSeries R) H) H :=
  by rw [origin,IsAdicComplete.map_algebraMap_iff];exact w.space.model.complete
include w in
lemma separated : IsHausdorff (origin (PowerSeries R) (face R H)) (face R H) :=
  IsHausdorff.map_algebraMap_iff.mpr w.space.model.face_sep

lemma lift (hm : (p:R) ∈ maximalIdeal R) (i : ι) :
    ∃ u : ℕ → H, (∀ n, drop R H (u n) = w.val n i) ∧ ∀ n, u (n+1)^p = u n := by
  have := w.complete
  have := w.separated
  exact sharp (drop R H) Ideal.Quotient.mk_surjective drop_ker (face_map (R:=R) (H:=H)).le
    (origin_nat hm) _ fun n => w.next n i

lemma switch (hm : (p:R) ∈ maximalIdeal R) (i : ι) {x : L.A 0}
    (hx : IsNilpotent (x*(L.atN 0).val i))
    {g a : L.A 1} (e : g^p = p*a - L.tr 0 x)
    {u : ℕ → H} (hu : ∀ n, drop R H (u n) = w.val n i) (ht : ∀ n, u (n+1)^p = u n)
    {f c b : H} (hf : f = p*c - b^p) (hc : IsUnit c)
    (hb : drop R H b = w.map 1 g) (he : drop R H f = w.map 0 x) :
    Switch (tau R H) f u := by
  have := w.complete
  have := w.space.model.flat
  refine exchange (I:=origin (PowerSeries R) H) hc ht (fun n => correction (drop R H)
    Ideal.Quotient.mk_surjective (fun _ => drop_zero R H)
    (regular_face_p L.φ.nz) (origin_nat hm) tau_mem w.pow (ht n) ?_ ?_ hf)
  · obtain ⟨y,hy⟩ := van_next i hx e n
    have hd := w.div hy
    rw [map_mul,w.transit] at hd
    rw [map_mul,hb,hu];exact hd
  rw [map_mul,he,hu,val,←w.transit (Nat.zero_le n) x,←map_mul]
  exact w.zero hm (van_times i hx)

end Output
end Serre.Wt.Ladder
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  {I : Ideal A} {z : A}

lemma loop_zero [IsHausdorff I M] (hz : z ∈ I.radical)
    {v : ℕ → M} (h : ∀ i, v i = z • v (i+1)) (n : ℕ) : v n = 0 := by
  obtain ⟨k,hk⟩ := hz
  have hv (j) : v n = z^j • v (n+j) := by
    induction j with
    | zero => rw [pow_zero,one_smul,Nat.add_zero]
    | succ j ih =>
      rw [pow_succ,←Nat.add_assoc,mul_smul,←h,←ih]
  apply IsHausdorff.haus' (I:=I)
  intro m
  rw [SModEq.zero,hv (k*m),pow_mul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hk m) Submodule.mem_top

lemma sum_exists [IsAdicComplete I M] (hz : z ∈ I.radical)
    (u : ℕ → M) : ∃ v : ℕ → M, ∀ i, v i = u i + z • v (i+1) := by
  obtain ⟨k,hk⟩ := hz
  let s := fun i n => ∑ j ∈ Finset.range n, z^j • u (i+j)
  have he (i m n) (h : k*m ≤ n) : s i (k*m) - s i n ∈ times (I^m) M := by
    induction n,h using Nat.le_induction with
    | base => rw [sub_self];exact Submodule.zero_mem _
    | succ n h ih =>
      have ha : z^n ∈ I^m := Ideal.mem_of_dvd _ (pow_dvd_pow _ h)
        (by rw [pow_mul];exact Ideal.pow_mem_pow hk m)
      rw [show s i (n+1) = s i n + z^n • u (i+n) by unfold s;rw [Finset.sum_range_succ],←sub_sub]
      exact Submodule.sub_mem _ ih (Submodule.smul_mem_smul ha Submodule.mem_top)
  have hs (i) : ∃ y, ∀ m n, k*m ≤ n → s i n - y ∈ times (I^m) M := by
    obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=I) (M:=M) (fun m => s i (k*m))
      (fun h => SModEq.sub_mem.mpr (he _ _ _ (Nat.mul_le_mul_left _ h)))
    refine ⟨y,fun m n h => ?_⟩
    have ht := (times (I^m) M).sub_mem (SModEq.sub_mem.mp (hy m)) (he i m n h)
    rwa [sub_sub_sub_cancel_left] at ht
  choose v hv using hs
  refine ⟨v,fun i => IsHausdorff.eq_iff_smodEq (I:=I) |>.mpr fun m => SModEq.sub_mem.mpr ?_⟩
  have hd : s i (k*m+1) = u i + z • s (i+1) (k*m) := by
    unfold s
    rw [Finset.sum_range_succ',pow_zero,one_smul,Nat.add_zero,add_comm,Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [pow_succ',mul_smul,show i+(j+1)=i+1+j by omega]
  have hl := (times (I^m) M).sub_mem
    ((times (I^m) M).smul_mem z (hv (i+1) m (k*m) le_rfl))
    (hv i m (k*m+1) (Nat.le_succ _))
  rw [smul_sub,hd] at hl
  convert hl using 1
  abel

end Serre
end
end

section
open PowerSeries Finset
universe u
noncomputable section
namespace Serre
namespace Conv
variable {R A M D : Type u} [CommRing R] [CommRing A] [AddCommGroup M] [Module R M]

def act (F : PowerSeries R) (w : ℕ → M) (n : ℕ) : M :=
  ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, coeff t.1 F • w t.2

lemma assoc (F G : PowerSeries R) (w : ℕ → M) : act (F*G) w = act F (act G w) := by
  funext n
  simp only [act,coeff_mul,Finset.sum_smul,Finset.smul_sum,Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_,j⟩,⟨k,l⟩⟩ => ⟨(k,l+j),(l,j)⟩)
    (fun ⟨⟨i,_⟩,⟨k,l⟩⟩ => ⟨(i+k,l),(i,k)⟩)
  all_goals simp only [Set.MapsTo,Set.LeftInvOn,Set.EqOn,Finset.mem_coe,Finset.mem_sigma,
    Finset.HasAntidiagonal.mem_antidiagonal,Set.InvOn,Set.RightInvOn,Prod.forall,Sigma.forall,mul_smul]
  all_goals intros;first | rfl | grind

lemma const (a : R) (w : ℕ → M) (n : ℕ) : act (C a) w n = a • w n := by
  unfold act
  rw [Finset.sum_eq_single_of_mem (0,n) (by simp)]
  · simp
  rintro ⟨i,j⟩ h hn
  have hi : i ≠ 0 := by
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
    rintro rfl;rw [zero_add] at h;exact hn (by rw [h])
  simp [coeff_C,hi]

lemma var_zero (w : ℕ → M) : act (X : PowerSeries R) w 0 = 0 := by
  simp [act,coeff_X]
lemma var_succ (w : ℕ → M) (n : ℕ) : act (X : PowerSeries R) w (n+1) = w n := by
  unfold act
  rw [Finset.sum_eq_single_of_mem (1,n) (by simp [add_comm])]
  · simp
  rintro ⟨i,j⟩ h hn
  have hi : i ≠ 1 := by
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
    rintro rfl;exact hn (by rw [show j = n by omega])
  simp [coeff_X,hi]

scoped instance power : Module (PowerSeries R) (ℕ → M) :=
  { smul := act
    one_smul w := by
      change act 1 w = w
      rw [←map_one PowerSeries.C]
      exact funext fun n => by rw [const,one_smul]
    mul_smul := assoc
    smul_zero a := funext fun n => by change act a (0 : ℕ → M) n = 0;simp [act]
    smul_add a x y := funext fun n => by change act a (x+y) n = act a x n + act a y n;simp [act,smul_add,Finset.sum_add_distrib]
    zero_smul x := funext fun n => by change act (0:PowerSeries R) x n = 0;simp [act], add_smul a b x := funext fun n => by change act (a+b) x n = act a x n + act b x n;simp [act,add_smul,Finset.sum_add_distrib] }

scoped instance power_comm [Ring D] [Module D M] [SMulCommClass R D M] :
    SMulCommClass (PowerSeries R) D (ℕ → M) where
  smul_comm F d x := by
    funext n
    change act F (d • x) n = d • act F x n
    simp only [act,Finset.smul_sum,Pi.smul_apply]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma map_smul [Algebra R A] [Module A M] [IsScalarTower R A M]
    (F : PowerSeries R) (x : ℕ → M) :
    act (PowerSeries.map (algebraMap R A) F) x = act F x := by
  funext n
  simp only [act,coeff_map,IsScalarTower.algebraMap_smul]

end Conv
end Serre
end
end

section
open PowerSeries Function
universe u
noncomputable section
namespace Serre.Conv
variable {A M D : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  {I : Ideal A} {z : A}

def delta (z : A) : PowerSeries A := X - C z
def head (x : M) : ℕ → M
  | 0 => x
  | _+1 => 0

lemma delta_zero (z : A) (w : ℕ → M) : (delta z • w) 0 = -(z • w 0) := by
  rw [delta,sub_smul,Pi.sub_apply]
  change act (X:PowerSeries A) w 0 - act (C z) w 0 = _
  rw [var_zero,const,zero_sub]

lemma delta_succ (z : A) (w : ℕ → M) (i : ℕ) :
    (delta z • w) (i+1) = w i - z • w (i+1) := by
  rw [delta,sub_smul,Pi.sub_apply]
  change act (X:PowerSeries A) w (i+1) - act (C z) w (i+1) = _
  rw [var_succ,const]

lemma kill [IsHausdorff I M] (hz : z ∈ I.radical)
    {w : ℕ → M} (h : ∀ i : ℕ, (delta z • w) (i+1) = 0) : w = 0 := by
  exact funext (loop_zero hz fun i => sub_eq_zero.mp ((delta_succ z w i).symm.trans (h i)))

lemma regular [IsHausdorff I M] (hz : z ∈ I.radical) : IsSMulRegular (ℕ → M) (delta z) :=
  isSMulRegular_iff_right_eq_zero_of_smul.mpr fun w h => kill hz fun i => congrFun h _

lemma divide [IsAdicComplete I M] (hz : z ∈ I.radical) (f : ℕ → M) :
    ∃ x : M, ∃ y : ℕ → M, f = head x + delta z • y := by
  obtain ⟨w,hw⟩ := sum_exists hz f
  refine ⟨w 0,fun i => w (i+1),funext fun i => ?_⟩
  cases i with
  | zero => rw [Pi.add_apply,head,delta_zero,hw 0];abel
  | succ i =>
    rw [Pi.add_apply,head,delta_succ,zero_add]
    exact (eq_sub_of_add_eq (hw (i+1)).symm)

lemma unique [IsHausdorff I M] (hz : z ∈ I.radical)
    {x y : M} {f g : ℕ → M} (he : head x + delta z • f = head y + delta z • g) :
    x = y := by
  have h : f - g = 0 := kill hz (fun i => by
    rw [smul_sub,Pi.sub_apply,sub_eq_zero]
    have eq := congrFun he (i+1)
    rwa [Pi.add_apply,Pi.add_apply,head,head,zero_add,zero_add] at eq)
  have heq : head x = head y := add_right_cancel (by rwa [sub_eq_zero.mp h] at he)
  exact congrFun heq 0

def value [IsAdicComplete I M] (hz : z ∈ I.radical) (f : ℕ → M) : M := (divide hz f).choose

lemma value_iff [IsAdicComplete I M] (hz : z ∈ I.radical) (f : ℕ → M) (x : M) :
    value hz f = x ↔ ∃ y : ℕ → M, f = head x + delta z • y := by
  have e : ∃ y, f = head (value hz f) + delta z • y := (divide hz f).choose_spec
  constructor
  · rintro rfl;exact e
  rintro ⟨g,hg⟩
  obtain ⟨y,hy⟩ := e
  exact unique hz (hy.symm.trans hg)

lemma value_head [IsAdicComplete I M] (hz : z ∈ I.radical) (x : M) :
    value hz (head x) = x := (value_iff _ _ _).mpr ⟨0,by rw [smul_zero,add_zero]⟩

lemma value_zero [IsAdicComplete I M] (hz : z ∈ I.radical) (f : ℕ → M) :
    value hz f = 0 ↔ ∃ y, f = delta z • y := by
  rw [value_iff,show head (0:M) = 0 by funext n;cases n <;> rfl];simp

lemma value_add [IsAdicComplete I M] (hz : z ∈ I.radical) (f g : ℕ → M) :
    value hz (f+g) = value hz f + value hz g := by
  obtain ⟨x,hx⟩ := (value_iff hz f _).mp rfl
  obtain ⟨y,hy⟩ := (value_iff hz g _).mp rfl
  refine (value_iff _ _ _).mpr ⟨x+y,?_⟩
  rw [smul_add,show head (value hz f + value hz g) = head (value hz f) + head (value hz g)
    by funext i;cases i <;> simp [head],add_add_add_comm,←hx,←hy]

lemma value_smul [IsAdicComplete I M] (hz : z ∈ I.radical)
    [Ring D] [Module D M] [SMulCommClass A D M] (d : D) (f : ℕ → M) :
    value hz (d • f) = d • value hz f := by
  obtain ⟨x,hx⟩ := (value_iff hz f _).mp rfl
  refine (value_iff _ _ _).mpr ⟨d • x,?_⟩
  rw [show head (d • value hz f) = d • head (value hz f) by
    funext i;cases i <;> simp [head],smul_comm (delta z) d,←smul_add,←hx]

end Serre.Conv
end
end

section
open PowerSeries Function
universe u
noncomputable section
namespace Serre.Conv
variable {A M D : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  {I : Ideal A} {z : A}

def seq (f : PowerSeries A) (i : ℕ) := coeff i f
lemma seq_inj : Injective (seq (A:=A)) := fun _ _ h => PowerSeries.ext (congrFun h)
lemma seq_C (x : A) : seq (C x) = head x := by
  funext n;cases n <;> simp [seq,coeff_C,head]
lemma seq_mul (f g : PowerSeries A) : seq (f*g) = f • seq g :=
  funext fun n => coeff_mul _ _ _
lemma seq_add (f g : PowerSeries A) : seq (f+g) = seq f + seq g :=
  funext fun n => map_add _ _ _

variable [IsAdicComplete I A] (hz : z ∈ I.radical)
lemma split_value (f : PowerSeries A) (a : A) :
    value hz (seq f) = a ↔ delta z ∣ f - C a := by
  rw [value_iff]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨PowerSeries.mk y,sub_eq_iff_eq_add'.mpr (seq_inj ?_)⟩
    rw [seq_add,seq_C,seq_mul,show seq (PowerSeries.mk y) = y from funext fun i => coeff_mk _ _]
    exact hy
  rintro ⟨g,hg⟩
  exact ⟨seq g,by rw [sub_eq_iff_eq_add'.mp hg,seq_add,seq_C,seq_mul]⟩

lemma residue_value (f : PowerSeries A) : delta z ∣ f - C (value hz (seq f)) :=
  (split_value hz _ _).mp rfl

def point : PowerSeries A →+* A where
  toFun f := value hz (seq f)
  map_one' := (split_value hz _ _).mpr (by rw [map_one,sub_self];exact dvd_zero _)
  map_mul' f g := by
    apply (split_value hz _ _).mpr
    let a := value hz (seq f)
    let b := value hz (seq g)
    have h := dvd_add (dvd_mul_of_dvd_left (residue_value hz f) g)
      (dvd_mul_of_dvd_right (residue_value hz g) (C a))
    rw [map_mul,show f*g-C (value hz (seq f))*C (value hz (seq g)) =
      (f-C a)*g+C a*(g-C b) by change f*g-C a*C b = _;ring]
    exact h
  map_zero' := (split_value hz _ _).mpr (by rw [map_zero,sub_self];exact dvd_zero _)
  map_add' f g := by rw [seq_add,value_add]

lemma point_C (a : A) : point hz (C a) = a := by
  change value hz (seq _) = _
  rw [seq_C,value_head]
lemma point_X : point hz X = z :=
  (split_value hz _ _).mpr (dvd_refl _)
lemma point_ker (f : PowerSeries A) : point hz f = 0 ↔ delta z ∣ f := by
  change value hz (seq f) = _ ↔ _
  rw [split_value,map_zero,sub_zero]
lemma point_dvd (f : PowerSeries A) : delta z ∣ f - C (point hz f) := residue_value hz _

variable [IsAdicComplete I M]
lemma point_smul (f : PowerSeries A) (x : ℕ → M) :
    value hz (f • x) = point hz f • value hz x := by
  obtain ⟨g,hg⟩ := point_dvd hz f
  conv => lhs;arg 2; rw [sub_eq_iff_eq_add'.mp hg]
  rw [add_smul,mul_smul,value_add,(value_zero hz _).mpr ⟨_,rfl⟩,add_zero]
  have h : C (point hz f) • x = point hz f • x := funext fun n => const _ _ n
  rw [h,value_smul]

def project (D : Type u) [Ring D] [Module D M] [SMulCommClass A D M] :
    (ℕ → M) →ₗ[D] M where
  toFun := value hz
  map_add' := value_add _
  map_smul' := value_smul _

lemma project_sur [Ring D] [Module D M] [SMulCommClass A D M] :
    Surjective (project (M:=M) hz D) := fun x => ⟨_,value_head hz x⟩

end Serre.Conv
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {D X Y T R S : Type u} [Ring D] [AddCommGroup X] [Module D X]
  [AddCommGroup Y] [Module D Y] [AddCommGroup T] [Module D T] [CommRing R] [CommRing S]
  (v : Density D)

lemma Density.common (f : T →ₗ[D] X) (g : T →ₗ[D] Y) (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) : v.val X = v.val Y := by
  have he : LinearMap.ker f = LinearMap.ker g := Submodule.ext h
  rw [← v.at_iso (f.quotKerEquivOfSurjective hf),←v.at_iso (g.quotKerEquivOfSurjective hg),he]

variable [Module R X] [SMulCommClass R D X] [Module S Y] [SMulCommClass S D Y]
  {I : Ideal R} {J : Ideal S}

lemma mass_eq (f : X →ₗ[D] Y) (hs : Surjective f)
    (h : ∀ x, x ∈ times I X ↔ f x ∈ times J Y) : mass v I X = mass v J Y := by
  apply v.common (toFibre D X I) ((toFibre D Y J).comp f) (fibre_sur _ _ _)
    ((fibre_sur D Y J).comp hs)
  intro x;rw [LinearMap.comp_apply,fibre_ker,fibre_ker];exact h x

lemma mass_change (f : X →ₗ[D] Y) (hs : Surjective f)
    (ha : ∀ a ∈ I, ∀ x, ∃ b ∈ J, f (a • x) = b • f x)
    (hb : ∀ b ∈ J, ∃ a ∈ I, ∀ x, f (a • x) = b • f x)
    (hk : ∀ x, f x = 0 → x ∈ times I X) : mass v I X = mass v J Y := by
  apply mass_eq v f hs
  intro x
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_
      (fun y z hy hz => by rw [map_add];exact Submodule.add_mem _ hy hz)
    intro a h y _
    obtain ⟨b,hb,he⟩ := ha a h y
    rw [he];exact Submodule.smul_mem_smul hb Submodule.mem_top
  intro h
  have lift (y) (hy : y ∈ times J Y) : ∃ z ∈ times I X, f z = y := by
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro b h y _
      obtain ⟨a,ha,he⟩ := hb b h
      obtain ⟨w,rfl⟩ := hs y
      exact ⟨_,Submodule.smul_mem_smul ha Submodule.mem_top,he w⟩
    rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,Submodule.add_mem _ hz hw,map_add _ _ _⟩
  obtain ⟨z,hz,he⟩ := lift _ h
  exact (Submodule.sub_mem_iff_left _ hz).mp (hk _ (by rw [map_sub,he,sub_self]))

namespace Conv
open PowerSeries IsLocalRing
lemma mass_series [IsLocalRing R] : mass v (maximalIdeal (PowerSeries R)) (ℕ → X) =
    mass v (maximalIdeal R) X := by
  let f : (ℕ → X) →ₗ[D] X := LinearMap.proj 0
  refine mass_change v f (fun x => ⟨head x,rfl⟩) ?_ ?_ ?_
  · intro a ha x
    refine ⟨constantCoeff a,(mem_ps_max _).mp ha,?_⟩
    change act a x 0 = constantCoeff a • x 0
    simp [act,coeff_zero_eq_constantCoeff]
  · intro b hb
    refine ⟨C b,(mem_ps_max _).mpr (by rwa [constantCoeff_C]),fun x => const b x 0⟩
  intro x hx
  have he : x = (PowerSeries.X : PowerSeries R) • (fun n => x (n+1)) := by
    funext i
    change _ = act _ _ i
    cases i with
    | zero => rw [var_zero];exact hx
    | succ i => rw [var_succ]
  rw [he]
  exact Submodule.smul_mem_smul ps_X_mem_max Submodule.mem_top
end Conv

end Serre
end
end

section
open PowerSeries Function IsLocalRing
universe u
noncomputable section
namespace Serre
open scoped Conv
variable {R H M : Type u} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [CommRing H] [Algebra R H]

namespace Model
variable (b : Model (maximalIdeal R) M)

def bundle : (b.idx → PowerSeries R) →ₗ[PowerSeries R] (ℕ → M) where
  toFun x n := b.q (fun a => coeff n (x a))
  map_add' x y := by
    funext n
    change b.q (fun a => coeff n ((x+y) a)) = b.q _ + b.q _
    rw [←map_add]
    apply congrArg b.q;funext a;rw [Pi.add_apply,map_add];rfl
  map_smul' f x := by
    funext n
    change b.q (fun a => coeff n (f*x a)) = Conv.act f (fun i => b.q (fun a => coeff i (x a))) n
    unfold Conv.act
    simp only [←map_smul,←map_sum]
    apply congrArg b.q;funext a;rw [coeff_mul,Finset.sum_apply]
    rfl

def series : Model (maximalIdeal (PowerSeries R)) (ℕ → M) where
  idx := b.idx
  level := b.level
  q := b.bundle
  sur := by
    intro y
    choose z hz using fun n => b.sur (y n)
    refine ⟨fun a => PowerSeries.mk (fun n => z n a),funext fun n => ?_⟩
    change b.q (fun a => coeff n (PowerSeries.mk (fun m => z m a))) = y n
    simp only [coeff_mk,hz]
  ker := by
    intro x
    constructor
    · intro hx n
      obtain ⟨k,hk⟩ := finite_bounds (s:=Finset.range n) (l:=b.level)
        (p:=fun i a => coeff i (x a) ∈ maximalIdeal R ^ (n-i))
        (fun i _ => (b.ker (fun a => coeff i (x a))).mp (congrFun hx i) (n-i))
      exact ⟨k,fun a ha => (ps_mem_max_pow n _).mpr fun i hi =>
        hk a ha i (Finset.mem_range.mpr hi)⟩
    intro hx
    refine funext fun i => (b.ker (fun a => coeff i (x a))).mpr fun n => ?_
    obtain ⟨k,hk⟩ := hx (n+i+1)
    exact ⟨k,fun a ha => Ideal.pow_le_pow_right (show n ≤ n+i+1-i by omega)
      ((ps_mem_max_pow _ _).mp (hk a ha) i (by omega))⟩

def along {N : Type u} [AddCommGroup N] [Module R N] (f : N ≃ₗ[R] M) :
    Model (maximalIdeal R) N where
  idx := b.idx
  level := b.level
  q := f.symm.toLinearMap.comp b.q
  sur := f.symm.surjective.comp b.sur
  ker x := by rw [LinearMap.comp_apply,LinearEquiv.coe_coe,map_eq_zero_iff _ f.symm.injective,b.ker]

end Model

abbrev seriesAlg (R H : Type u) [CommRing R] [CommRing H] [Algebra R H] :
    Algebra (PowerSeries R) (PowerSeries H) := (PowerSeries.map (algebraMap R H)).toAlgebra

def Model.ringSeries (b : Model (maximalIdeal R) H) :
    letI := seriesAlg R H
    Model (maximalIdeal (PowerSeries R)) (PowerSeries H) := by
  letI := seriesAlg R H
  let e : PowerSeries H ≃ₗ[PowerSeries R] (ℕ → H) := {
    toFun := Conv.seq
    invFun := PowerSeries.mk
    left_inv := fun f => PowerSeries.ext fun i => coeff_mk _ _
    right_inv := fun f => funext fun i => coeff_mk _ _
    map_add' := Conv.seq_add
    map_smul' := fun f x => by
      change Conv.seq (PowerSeries.map (algebraMap R H) f * x) = Conv.act f (Conv.seq x)
      rw [Conv.seq_mul]
      exact Conv.map_smul f (Conv.seq x) }
  exact b.series.along e

def Room.series (w : Room R H) :
    letI := seriesAlg R H
    Room (PowerSeries R) (PowerSeries H) := by
  letI := seriesAlg R H
  refine {
    model := w.model.ringSeries
    D := w.D
    ring := w.ring
    v := w.v
    W := ℕ → w.W
    group := inferInstance
    base := Conv.power
    space := Conv.power
    height := ?_
    action := inferInstance
    commute := Conv.power_comm
    commuteH := Conv.power_comm
    wModel := w.wModel.series
    unit := (Conv.mass_series w.v).trans w.unit }
  constructor
  intro a b x
  change Conv.act ((PowerSeries.map (algebraMap R H) a)*b) x = Conv.act a (Conv.act b x)
  rw [Conv.assoc,Conv.map_smul]

end Serre
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre
variable {R A H : Type u} [CommRing R] [CommRing A] [CommRing H]
  {I : Ideal H} {n : ℕ}

lemma iter_unique [IsHausdorff I H] (f g : IterPS A n →+* H)
    (hc : ∀ a, f (iterC A n a) = g (iterC A n a))
    (hx : ∀ i, f (iterX A (n:=n) i) = g (iterX A i))
    (hm : ∀ i, f (iterX A (n:=n) i) ∈ I.radical) : f = g := by
  apply RingHom.ext;intro a
  apply sub_eq_zero.mp
  apply adic_zero I
  intro k
  let q := Ideal.Quotient.mk (I^k)
  have e : q.comp f = q.comp g := iter_ext_nil _ _
    (fun a => congrArg q (hc a)) (fun i => congrArg q (hx i)) (fun i => by
      obtain ⟨d,hd⟩ := hm i
      refine ⟨d*k,?_⟩
      rw [RingHom.comp_apply,←map_pow,pow_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hd k))
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun e a

lemma iter_radical [IsLocalRing A] {f : IterPS A n →+* H}
    (hc : ∀ a ∈ maximalIdeal A, f (iterC A n a) ∈ I.radical)
    (hx : ∀ i, f (iterX A (n:=n) i) ∈ I.radical) :
    maximalIdeal (IterPS A n) ≤ I.radical.comap f := by
  rw [iter_maximalIdeal]
  exact sup_le (Ideal.map_le_iff_le_comap.mpr hc)
    (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hx i))

lemma rad_eval [IsAdicComplete I H] (f : A →+* H)
    (x : Fin n → H) (hx : ∀ i, x i ∈ I.radical) :
    ∃ g : IterPS A n →+* H, (∀ a, g (iterC A n a) = f a) ∧
      ∀ i, g (iterX A i) = x i := by
  induction n with
  | zero => exact ⟨f,fun _ => rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g,hc,hv⟩ := ih (fun i => x i.castSucc) (fun i => hx i.castSucc)
    let h := (Conv.point (hx (Fin.last n))).comp (PowerSeries.map g)
    refine ⟨h,fun a => ?_,fun i => ?_⟩
    · change h (PowerSeries.C (iterC A n a)) = _
      rw [RingHom.comp_apply,PowerSeries.map_C,Conv.point_C,hc]
    refine Fin.lastCases ?_ ?_ i
    · simp only [iterX,Fin.lastCases_last]
      change h PowerSeries.X = _
      rw [RingHom.comp_apply,PowerSeries.map_X,Conv.point_X]
    intro j
    simp only [iterX,Fin.lastCases_castSucc]
    change h (PowerSeries.C (iterX A j)) = _
    rw [RingHom.comp_apply,PowerSeries.map_C,Conv.point_C,hv]

lemma radical_power {x : H} {p : ℕ} (hp : 0 < p) :
    x^p ∈ I.radical ↔ x ∈ I.radical := by
  constructor
  · rintro ⟨k,hk⟩;exact ⟨p*k,by rwa [pow_mul]⟩
  exact fun h => Ideal.pow_mem_of_mem _ h _ hp

lemma radical_transfer {J : Ideal A} (f : A →+* H) (h : J ≤ I.radical.comap f) :
    J.radical ≤ I.radical.comap f := by
  rintro x ⟨k,hk⟩
  obtain ⟨l,hl⟩ := (show f (x^k) ∈ I.radical from h hk)
  rw [map_pow,←pow_mul] at hl
  exact ⟨_,hl⟩

lemma origin_push [IsLocalRing R] [IsLocalRing A] [Algebra R H]
    (f : A →+* R) [IsLocalHom f] {c : A} (hc : c ∈ maximalIdeal A) :
    algebraMap R H (f c) ∈ origin R H :=
  Ideal.mem_map_of_mem _ (by rw [←maximalIdeal_comap f] at hc;exact hc)

end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
variable {R A H : Type u} [CommRing R] [CommRing A] [CommRing H]
  [IsLocalRing R] [IsNoetherianRing R]

lemma finite_complete [IsAdicComplete (maximalIdeal R) R] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] : IsAdicComplete (origin R A) A := by
  let e := (finBasis R A).equivFun
  rw [origin,IsAdicComplete.map_algebraMap_iff]
  refine { haus' := ?_, prec' := ?_ }
  · intro x h
    apply e.injective;rw [map_zero];funext i
    apply adic_zero (maximalIdeal R)
    intro n
    exact Model.eval (Model.test e.toLinearMap (SModEq.zero.mp (h n))) i
  intro f hf
  have hs (i m n) (hm : m ≤ n) : e (f m) i - e (f n) i ∈ maximalIdeal R ^ m := by
    have h := Model.eval (Model.test e.toLinearMap (SModEq.sub_mem.mp (hf hm))) i
    rwa [LinearEquiv.coe_coe,map_sub,Pi.sub_apply] at h
  choose y hy using fun i => adic_limit (maximalIdeal R) (fun n => e (f n) i) (hs i)
  refine ⟨e.symm y,fun n => SModEq.sub_mem.mpr ?_⟩
  have he := Model.test e.symm.toLinearMap (Model.coords (J:=maximalIdeal R ^ n)
    (x:=e (f n)-y) fun i => hy i n)
  rwa [LinearEquiv.coe_coe,map_sub,LinearEquiv.symm_apply_apply] at he

lemma radical_lift {I : Ideal A} {J : Ideal H} {f : A →+* H} (hs : Surjective f) (h : I.map f = J)
    (hk : RingHom.ker f ≤ I) {x : A} (hx : f x ∈ J.radical) :
    x ∈ I.radical := by
  apply Ideal.radical_mono (show J.comap f ≤ I from ?_) (show x ∈ (J.comap f).radical from ?_)
  · rw [←h,Ideal.comap_map_of_surjective _ hs];exact sup_le le_rfl hk
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,show f (x^n) ∈ J by rwa [map_pow]⟩

end Serre
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.Ladder
variable {R V ι : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite ι]
  [IsNoetherianRing R] {p : ℕ} [hp : Fact p.Prime] {L : Ladder R ι p}
  {H : Type u} [CommRing H] [Algebra (PowerSeries R) H] [CommRing V] [IsLocalRing V]
  {n : ℕ}

structure Graft (w : L.Output H) (σ : V →+* R) (F : FrobeniusLift V p)
    (e : (IterPS V n) →+* L.A 0) where
  g : (IterPS V n) →+* L.A 1
  b : (IterPS V n) →+* H
  tr : ∀ t, g ((F.many n).map t) = L.tr 0 (e t)
  link : ∀ t, drop R H (b t) = w.map 1 (g t)
  coeff : ∀ c, b ((F.many n).map (iterC V n c)) = fromBase R H (σ c)
  rad : ∀ t ∈ maximalIdeal (IterPS V n), b t ∈ (origin (PowerSeries R) H).radical

namespace Output
variable (w : L.Output H)

lemma map_one (x) : w.map 1 (L.tr 0 x) = w.map 0 x := by
  rw [← L.walk_one,w.transit]

lemma rad_zero {x : L.A 0} (hx : x ∈ (origin R (L.A 0)).radical) :
    w.map 0 x ∈ (origin (PowerSeries R) (face R H)).radical := by
  apply radical_transfer (J:=origin R (L.A 0)) (w.map 0) _ hx
  rw [origin,Ideal.map_le_iff_le_comap]
  intro c hc
  change w.map 0 (algebraMap R (L.A 0) c) ∈ (origin (PowerSeries R) (face R H)).radical
  rw [w.coeff]
  exact Ideal.le_radical (Ideal.mem_map_of_mem (algebraMap (PowerSeries R) (face R H))
    ((mem_ps_max _).mpr (show PowerSeries.constantCoeff (PowerSeries.C c) ∈ maximalIdeal R by
      rwa [PowerSeries.constantCoeff_C])))

lemma lift_var (i : ι) (hx : (L.atN 0).val i ∈ (origin R (L.A 0)).radical) :
    ∃ z : H, drop R H z = w.val 1 i ∧ z ∈ (origin (PowerSeries R) H).radical := by
  have h : w.val 1 i ∈ (origin (PowerSeries R) (face R H)).radical :=
    (radical_power hp.out.pos).mp (by rw [w.next];exact w.rad_zero hx)
  obtain ⟨z,hz⟩ := (show Surjective (drop R H) from Ideal.Quotient.mk_surjective) (w.val 1 i)
  exact ⟨z,hz,radical_lift (f:=drop R H) Ideal.Quotient.mk_surjective face_map drop_ker
    (by rwa [hz])⟩

end Output

lemma stage_rad (hm : (p:R) ∈ maximalIdeal R) (i : ι)
    (hx : (L.atN 0).val i ∈ (origin R (L.A 0)).radical) :
    (L.atN 1).val i ∈ (origin R (L.A 1)).radical := by
  rw [← radical_power hp.out.pos,L.compat]
  apply radical_transfer (J:=origin R (L.A 0)) (L.tr 0) _ hx
  rw [origin,Ideal.map_le_iff_le_comap]
  intro c hc
  change L.tr 0 (algebraMap R (L.A 0) c) ∈ (origin R (L.A 1)).radical
  rw [L.coeff]
  exact Ideal.le_radical (Ideal.mem_map_of_mem _ (L.φ.local_map hm c hc))

end Serre.Wt.Ladder
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.Ladder
variable {R V ι : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite ι]
  [IsNoetherianRing R] {p : ℕ} [hp : Fact p.Prime] {L : Ladder R ι p}
  {H : Type u} [CommRing H] [Algebra (PowerSeries R) H] [CommRing V] [IsLocalRing V]
  {n : ℕ} (w : L.Output H) {σ : V →+* R} {F : FrobeniusLift V p}

lemma graft [IsAdicComplete (maximalIdeal R) R] (hm : (p:R) ∈ maximalIdeal R)
    (hf : Bijective F.map) (hs : ∀ a ∈ maximalIdeal V, σ a ∈ maximalIdeal R)
    (e : (IterPS V n) →+* L.A 0) (he : ∀ c, e (iterC V n c) = algebraMap R (L.A 0) (σ c))
    (ix : Fin n → ι) (hi : ∀ i, e (iterX V i) = (L.atN 0).val (ix i))
    (hx : ∀ i, e (iterX V (n:=n) i) ∈ (origin R (L.A 0)).radical) :
    Nonempty (Graft w σ F e) := by
  have hv (i) : (L.atN 0).val (ix i) ∈ (origin R (L.A 0)).radical := hi i ▸ hx i
  let E := RingEquiv.ofBijective F.map hf
  let t := σ.comp E.symm.toRingHom
  have htc (c) : t (F.map c) = σ c := congrArg σ (E.symm_apply_apply c)
  have ht (c) (hc : c ∈ maximalIdeal V) : t c ∈ maximalIdeal R :=
    hs _ (by
      intro h
      have hh : IsUnit (E (E.symm c)) := IsUnit.map E h
      rw [E.apply_symm_apply] at hh
      exact hc hh)
  let y := fun i => (L.atN 1).val (ix i)
  have hy (i) : y i ∈ (origin R (L.A 1)).radical := stage_rad hm _ (hv i)
  have : IsAdicComplete (origin R (L.A 1)) (L.A 1) := finite_complete
  obtain ⟨g,hg,hg'⟩ := rad_eval ((L.tr 0).comp ((algebraMap R (L.A 0)).comp t)) y hy
  have eg : (L.tr 0).comp e = g.comp (F.many n).map := by
    apply iter_unique (I:=origin R (L.A 1))
    · intro c
      rw [RingHom.comp_apply,he,RingHom.comp_apply,F.many_c,hg,
        RingHom.comp_apply,RingHom.comp_apply,htc]
    · intro i
      rw [RingHom.comp_apply,hi,RingHom.comp_apply,F.many_x,map_pow,hg']
      exact (L.compat 0 _).symm
    intro i
    rw [RingHom.comp_apply,hi,←L.compat]
    exact Ideal.pow_mem_of_mem _ (hy i) _ hp.out.pos
  choose z hq hz using fun i => w.lift_var _ (hv i)
  have := w.complete
  have := w.separated
  obtain ⟨b,hb,hb'⟩ := rad_eval ((fromBase R H).comp t) z hz
  have eb : (w.map 1).comp g = (drop R H).comp b := by
    apply iter_unique (I:=origin (PowerSeries R) (face R H))
    · intro c
      rw [RingHom.comp_apply,hg,RingHom.comp_apply,RingHom.comp_apply,w.map_one,w.coeff,
        RingHom.comp_apply (drop R H) b,hb];rfl
    · intro i
      rw [RingHom.comp_apply,hg',RingHom.comp_apply,hb',hq];rfl
    intro i
    rw [RingHom.comp_apply,hg']
    apply (radical_power hp.out.pos).mp
    rw [←map_pow,show y i ^ p = _ from L.compat 0 (ix i),w.map_one]
    exact w.rad_zero (hv i)
  refine ⟨⟨g,b,fun a => (DFunLike.congr_fun eg a).symm,
    fun a => (DFunLike.congr_fun eb a).symm,fun c => ?_,fun a ha => ?_⟩⟩
  · rw [F.many_c,hb,RingHom.comp_apply,htc]
  apply iter_radical (f:=b) _ _ ha
  · intro c hc
    rw [hb,RingHom.comp_apply]
    exact Ideal.le_radical (Ideal.mem_map_of_mem (algebraMap (PowerSeries R) H) ((mem_ps_max _).mpr
      (show PowerSeries.constantCoeff (PowerSeries.C (t c)) ∈ maximalIdeal R by
        rw [PowerSeries.constantCoeff_C];exact ht c hc)))
  intro i;rw [hb'];exact hz i

end Serre.Wt.Ladder
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.Ladder.Graft
variable {R V ι : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite ι]
  [IsNoetherianRing R] {p : ℕ} [hp : Fact p.Prime] {L : Ladder R ι p}
  {H : Type u} [CommRing H] [Algebra (PowerSeries R) H] [CommRing V] [IsLocalRing V]
  {n : ℕ} {w : L.Output H} {σ : V →+* R} {F : FrobeniusLift V p}

variable {e : IterPS V n →+* L.A 0} (d : Graft w σ F e)

abbrev hom : (IterPS V n) →+* H := d.b.comp (F.many n).map

lemma red (x) : drop R H (d.hom x) = w.map 0 (e x) := by
  rw [hom,RingHom.comp_apply,d.link,d.tr,w.map_one]

lemma small (hm : (p:(IterPS V n)) ∈ maximalIdeal (IterPS V n)) (x : (IterPS V n)) (hx : x ∈ maximalIdeal (IterPS V n)) :
    d.hom x ∈ (origin (PowerSeries R) H).radical := d.rad _ ((F.many n).local_map hm x hx)

lemma exchange_at (hm : (p:R) ∈ maximalIdeal R)
    (hm' : (p:(IterPS V n)) ∈ maximalIdeal (IterPS V n)) (hn : (p:(IterPS V n)) ∉ maximalIdeal (IterPS V n) ^ 2)
    {r : (IterPS V n)} (hr : (p:(IterPS V n))-r ∈ maximalIdeal (IterPS V n) ^ 2)
    {u : ℕ → H} (i : ι) (hu : ∀ m, drop R H (u m) = w.val m i)
    (ht : ∀ m, u (m+1)^p = u m) (hx : IsNilpotent (e r*(L.atN 0).val i)) :
    Switch (tau R H) (d.hom r) u := by
  have := w.complete
  obtain ⟨a,ha,he⟩ := (F.many n).error_small hm' hn _ hr
  have hφ : (F.many n).map r = p*(1-a) - (p-r)^p := by
    rw [map_sub,map_natCast] at he
    linear_combination -he
  have hg : d.g (p-r)^p = p*d.g (1-a) - L.tr 0 (e r) := by
    rw [←d.tr,hφ];simp only [map_sub,map_mul,map_natCast,map_pow];abel
  have hf : d.hom r = p*(1-d.b a) - d.b (p-r)^p := by
    rw [hom,RingHom.comp_apply,hφ,map_sub,map_mul,map_natCast,map_pow,map_sub,map_one]
  exact w.switch hm i hx hg hu ht hf (unit_rad (d.rad _ ha)) (d.link _) (d.red r)

end Serre.Wt.Ladder.Graft
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
structure Sprout (A : Type u) [CommRing A] (p : ℕ) where
  u : ℕ → A
  step : ∀ n, u (n+1)^p = u n

namespace Sprout
variable {A B M R D : Type u} [CommRing A] [CommRing B] {p : ℕ} [hp : Fact p.Prime]
  (x : Sprout A p)

def map (f : A →+* B) : Sprout B p :=
  ⟨fun n => f (x.u n),fun _ => by rw [←map_pow,x.step]⟩

lemma dvd {m n : ℕ} (h : m ≤ n) : x.u n ∣ x.u m := by
  induction n,h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih =>
    exact dvd_trans (show x.u (n+1) ∣ x.u n by rw [←x.step n];exact dvd_pow_self _ hp.out.ne_zero) ih

lemma first (n : ℕ) : x.u n ^ (p^n) = x.u 0 := by
  simpa using pow_tower x.u x.step 0 n

variable (M : Type u) [AddCommGroup M] [Module A M]
def Ray : Submodule A M :=
  { carrier := {y | ∃ n, ∃ z, y = x.u n • z}
    zero_mem' := ⟨0,0,(smul_zero _).symm⟩, add_mem' := by
      rintro _ _ ⟨n,y,rfl⟩ ⟨m,z,rfl⟩
      obtain ⟨a,ha⟩ := x.dvd (le_max_left n m)
      obtain ⟨b,hb⟩ := x.dvd (le_max_right n m)
      exact ⟨max n m,a • y+b • z,by rw [ha,hb,mul_smul,mul_smul,smul_add]⟩
    smul_mem' := by
      rintro a _ ⟨n,y,rfl⟩
      exact ⟨n,a • y,smul_comm _ _ _⟩ }

variable {M}

lemma mem (n) (z : M) : x.u n • z ∈ x.Ray M := ⟨n,z,rfl⟩

lemma climb {m n : ℕ} (h : m ≤ n) (z : M) : ∃ y : M, x.u m • z = x.u n • y := by
  obtain ⟨a,ha⟩ := x.dvd h
  exact ⟨a • z,by rw [ha,mul_smul]⟩

lemma common {α : Type*} [Fintype α] (f : α → x.Ray M) :
    ∃ n, ∃ y : α → M, ∀ a, (f a).val = x.u n • y a := by
  choose m g hg using fun i => (show ∃ m, ∃ z, (f i).val = x.u m • z from (f i).property)
  let n := Finset.univ.sup m
  choose y hy using fun i => x.climb (show m i ≤ n from Finset.le_sup (Finset.mem_univ _)) (g i)
  exact ⟨n,y,fun i => (hg i).trans (hy i)⟩

lemma carry (y : M) (n) : x.u (n+1)^(p-1) • y ∈ x.Ray M := by
  obtain ⟨a,ha⟩ := dvd_pow_self (x.u (n+1)) (show p-1 ≠ 0 by have := hp.out.two_le;omega)
  exact ⟨n+1,a • y,by rw [ha,mul_smul]⟩

variable [Ring D] [Module D M] [SMulCommClass A D M]

instance (priority := 90) extra : Module D (x.Ray M) := by
  letI : SMul D (x.Ray M) := ⟨fun d z => ⟨d • z.val,by
    obtain ⟨n,y,hy⟩ := z.property
    exact ⟨n,d • y,by rw [hy,←smul_comm]⟩⟩⟩
  exact Injective.module D (x.Ray M).subtype.toAddMonoidHom (Submodule.subtype_injective _) (fun _ _ => rfl)

instance rayComm : SMulCommClass A D (x.Ray M) :=
  ⟨fun a d z => Subtype.ext (smul_comm a d z.val)⟩

def part (D : Type u) [Ring D] [Module D M] [SMulCommClass A D M] (n : ℕ) :
    M →ₗ[D] x.Ray M where
  toFun y := ⟨_,x.mem n y⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

variable [CommRing R] [Algebra R A] [Module R M] [IsScalarTower R A M] [SMulCommClass R D M]
instance (priority := 95) rayCommBase : SMulCommClass R D (x.Ray M) :=
  ⟨fun a d z => Subtype.ext (smul_comm a d z.val)⟩

end Sprout
end Serre
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R D E : Type u} [CommRing R] [Ring D]
  (v : Density D) (W : Type u) [AddCommGroup W] [Module R W] [Module D W]
  [SMulCommClass R D W] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

def Plain.extendEquiv (e : M ≃ₗ[R] N) : W ⊗[R] M ≃ₗ[D] W ⊗[R] N where
  toLinearMap := Plain.extend D W e.toLinearMap
  invFun := Plain.extend D W e.symm.toLinearMap
  left_inv := Plain.extend_retract _ _ _ _ e.symm_apply_apply
  right_inv := Plain.extend_retract _ _ _ _ e.apply_symm_apply

lemma tensor_mass [IsLocalRing R] [Module.Flat R W] (hf : IsFiniteLength R M) :
    v.val (W ⊗[R] M) = mass v (maximalIdeal R) W * (Module.length R M : ℝ≥0∞) := by
  induction hf with
  | of_subsingleton => simp [v.zero]
  | @of_simple_quotient M _ _ N _ _ ih =>
    have ex : Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff,Submodule.ker_mkQ,Submodule.range_subtype]
    rw [v.sum (Plain.extend D W N.subtype) (Plain.extend D W N.mkQ)
      (Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype)
      (LinearMap.lTensor_surjective _ N.mkQ_surjective) (Module.Flat.lTensor_exact W ex),
      Module.length_eq_add_of_exact _ _ N.injective_subtype N.mkQ_surjective ex,
      ENat.toENNReal_add,mul_add,ih]
    obtain ⟨m,hm,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R (M ⧸ N)›
    rw [eq_maximalIdeal hm] at e
    rw [v.at_iso (Plain.extendEquiv (D:=D) W e),
      Module.length_eq_one_iff.mpr (inferInstance : IsSimpleModule R (M ⧸ N))]
    simp [mass,Fibre]

variable {W} [AddCommGroup E] [Module R E] [Module D E] [SMulCommClass R D E]

def slide (M : Type u) [AddCommGroup M] [Module R M]
    (f : W →ₗ[D] E) (h : ∀ (r : R) w, f (r • w) = r • f w) : W ⊗[R] M →ₗ[D] E ⊗[R] M :=
  let g : W →ₗ[R] E := {
    toFun := f
    map_add' := map_add f
    map_smul' := h }
  { toFun := g.rTensor M
    map_add' := map_add _
    map_smul' := by
      intro d x
      induction x using TensorProduct.inductionOn with
      | add _ _ i j => rw [smul_add,map_add,map_add,i,j,smul_add]
      | tmul w m => change f (d • w) ⊗ₜ[R] m = (d • f w) ⊗ₜ[R] m;rw [map_smul] }

namespace Sprout
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] [Algebra R A]
    [Module A W] [IsScalarTower R A W] [SMulCommClass A D W] (x : Sprout A p)

lemma part_base (n) (r : R) (w : W) : x.part D n (r • w) = r • x.part D n w :=
  Subtype.ext (smul_comm _ _ w)

def partFibre (I : Ideal R) (n : ℕ) : Fibre W I →ₗ[D] Fibre (x.Ray W) I :=
  slide _ (x.part D n) (x.part_base n)

lemma mass_le (I : Ideal R) : mass v I (x.Ray W) ≤ mass v I W := by
  let f := x.partFibre (W:=W) (D:=D) I
  have h : Monotone (fun i => LinearMap.range (f i)) := by
    intro i j hij y
    rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := fibre_sur D W I a
    obtain ⟨t,ht⟩ := x.climb hij z
    exact ⟨toFibre D W I t,congrArg (toFibre D (x.Ray W) I)
      (show x.part D j t = x.part D i z from Subtype.ext ht.symm)⟩
  have he : ∀ y, ∃ i, y ∈ LinearMap.range (f i) := by
    intro y
    obtain ⟨z,rfl⟩ := fibre_sur D (x.Ray W) I y
    obtain ⟨i,w,hw⟩ := z.property
    exact ⟨i,toFibre D W I w,congrArg (toFibre D (x.Ray W) I)
      (show x.part D i w = z from Subtype.ext hw.symm)⟩
  exact (v.exhaust _ h he).trans (iSup_le fun _ => v.lower _)

end Sprout
end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre.Sprout
variable {R A : Type u} [CommRing R] [CommRing A] {p : ℕ} [hp : Fact p.Prime]
    {x : Sprout A p} (W : Type u) [AddCommGroup W] [Module A W]

def Solid (x : Sprout A p) := ∀ n (w : W), x.u n • w = 0 → x.u (n+1) • w = 0
variable {W}

lemma peel (x : Sprout A p) (n) : x.u n = x.u (n+1) * x.u (n+1)^(p-1) := by
  rw [←pow_succ',Nat.sub_add_cancel hp.out.pos,x.step]

lemma flat (R : Type u) [CommRing R] [Algebra R A] [Module R W] [IsScalarTower R A W]
    [Module.Flat R W] (h : x.Solid W) : Module.Flat R (x.Ray W) := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l f z hz
  obtain ⟨n,y,hy⟩ := x.common z
  have e : ∑ i, f i • (x.u (n+1) • y i) = 0 := by
    simp_rw [smul_comm (f _) (x.u _)]
    rw [←Finset.smul_sum]
    apply h
    rw [Finset.smul_sum]
    have ht := congrArg Subtype.val hz
    rw [Submodule.coe_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    change x.u n • f i • y i = f i • (z i).val
    rw [hy,smul_comm]
  obtain ⟨k,c,w,hw,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero e
  refine ⟨k,c,fun j => ⟨_,x.carry (w j) n⟩,fun i => ?_,hc⟩
  apply Subtype.ext
  dsimp only at hw
  rw [Submodule.coe_sum,hy,x.peel n,mul_comm,mul_smul,hw,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ (w j)

lemma div_ray {a b : A} (h : ∀ n, a ∣ b*x.u n) (z : x.Ray W) :
    ∃ y : x.Ray W, b • z = a • y := by
  obtain ⟨n,w,hw⟩ := z.property
  obtain ⟨q,hq⟩ := h (n+1)
  refine ⟨q • (⟨_,x.carry w n⟩ : x.Ray W),Subtype.ext ?_⟩
  change b • z.val = a • q • x.u (n+1)^(p-1) • w
  rw [hw,x.peel n,mul_smul,←mul_smul,hq,mul_smul]

lemma regular {a b : A} (h : x.Solid W) (ha : IsSMulRegular W a)
    (hd : ∀ n, b ∣ a*x.u n) : IsSMulRegular (x.Ray W) b := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro z hz
  obtain ⟨n,w,hw⟩ := z.property
  have he : b • z.val = 0 := congrArg Subtype.val hz
  rw [hw,smul_comm] at he
  have ht : x.u n • (b • w) = 0 := he
  obtain ⟨c,hc⟩ := hd (n+1)
  have eh : a • x.u (n+1) • x.u (n+1) • w = 0 := by
    rw [←mul_smul,hc,mul_comm,mul_smul,smul_comm b,h _ _ ht,smul_zero]
  have h2 := isSMulRegular_iff_right_eq_zero_of_smul.mp ha _ eh
  obtain ⟨c,hc⟩ := dvd_pow_self (x.u (n+1)) (show p-1 ≠ 0 by have := hp.out.two_le;omega)
  apply Subtype.ext
  change z.val = 0
  rw [hw,x.peel n,hc,←mul_assoc,mul_comm,mul_smul,mul_smul,h2,smul_zero]

lemma pure {a : A} (h : ∀ n (w y : W), x.u n • w = a • y →
    ∃ z : W, x.u (n+1) • w = a • z) (z : x.Ray W)
    (k : ∃ y : W, z.val = a • y) : ∃ w : x.Ray W, z = a • w := by
  obtain ⟨n,w,hw⟩ := z.property
  obtain ⟨y,hy⟩ := k
  obtain ⟨t,ht⟩ := h n w y (hw.symm.trans hy)
  refine ⟨⟨_,x.carry t n⟩,Subtype.ext ?_⟩
  change z.val = a • x.u (n+1)^(p-1) • t
  rw [hw,x.peel n,mul_comm,mul_smul,ht,smul_comm]

end Serre.Sprout
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {D X Y : Type u} [Ring D] [AddCommGroup X] [Module D X] [AddCommGroup Y] [Module D Y]
  (v : Density D)

lemma Density.empty_sum {ι : Type*} (s : Finset ι) (f : ι → X →ₗ[D] Y)
    (h : ∀ i, v.val (LinearMap.range (f i)) = 0) :
    v.val (LinearMap.range (∑ i ∈ s, f i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,LinearMap.range_zero,v.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    let a := f i
    let b := ∑ i ∈ s, f i
    let g := (LinearMap.range a).subtype.coprod (LinearMap.range b).subtype
    apply le_zero_iff.mp
    refine (v.mono (V:=LinearMap.range g) ?_).trans ((v.lower g).trans ?_)
    · rintro _ ⟨x,rfl⟩
      exact ⟨(a.rangeRestrict x,b.rangeRestrict x),rfl⟩
    rw [v.prod,h,ih,zero_add]

variable {R : Type u} [CommRing R] [IsLocalRing R]
  (W : Type u) [AddCommGroup W] [Module R W] [Module D W] [SMulCommClass R D W]
  [Module.Flat R W] {M : Type u} [AddCommGroup M] [Module R M]

lemma positive_range (hw : mass v (maximalIdeal R) W = 1)
    (f : M →ₗ[R] M) (hm : IsFiniteLength R M) (hf : ∃ x, f x ≠ 0) :
    v.val (LinearMap.range (Plain.extend D W f)) ≠ 0 := by
  let N := LinearMap.range f
  let t := Plain.extend D W N.subtype
  have hi : Injective t := Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype
  let g := Plain.extend D W f.rangeRestrict
  have hs : Surjective g := LinearMap.lTensor_surjective _ f.surjective_rangeRestrict
  have h : LinearMap.range t = LinearMap.range (Plain.extend D W f) := by
    have he : t.comp g = Plain.extend D W f := LinearMap.ext fun x => Plain.extend_comp _ _ _ _ x
    rw [←he,LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,Submodule.map_top]
  have hn : IsFiniteLength R N := Module.length_ne_top_iff.mp
    (ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hm)
      (Module.length_le_of_injective _ N.injective_subtype))
  rw [←h,←v.at_iso (LinearEquiv.ofInjective t hi),tensor_mass v W hn,hw,one_mul]
  obtain ⟨x,hx⟩ := hf
  have : Nontrivial N := ⟨_,0,show f.rangeRestrict x ≠ 0 from
    fun h => hx (congrArg Subtype.val h)⟩
  exact ne_of_gt (by simpa using ENat.toENNReal_strictMono (Module.length_pos_iff.mpr this))

variable [IsNoetherianRing R]
lemma finite_quotient {I : Ideal R} {n : ℕ} (h : maximalIdeal R ^ n ≤ I) :
    IsFiniteLength R (R ⧸ I) := by
  cases n with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top] at h
    rw [top_unique h];exact .of_subsingleton
  | succ n =>
    apply Module.length_ne_top_iff.mp
    apply length_ne_top_of_annihilated_radical_eq_maximalIdeal (I:=maximalIdeal R ^ (n+1))
      (by rw [Ideal.radical_pow _ (by omega),Ideal.IsPrime.radical inferInstance])
    intro a ha y
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk I a * y = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h ha),zero_mul]

end Serre
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Sprout
variable {R A W D : Type u} [CommRing R] [IsLocalRing R] [CommRing A]
    {p : ℕ} [hp : Fact p.Prime] [AddCommGroup W] [Module A W] [Ring D] [Module D W]
    [SMulCommClass A D W] (x : Sprout A p)

def incl (D : Type u) [Ring D] [Module D W] [SMulCommClass A D W] : x.Ray W →ₗ[D] W where
  toFun z := z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Algebra R A] [Module R W] [IsScalarTower R A W] [SMulCommClass R D W]

def inclFibre (I : Ideal R) : Fibre (x.Ray W) I →ₗ[D] Fibre W I :=
  slide _ (x.incl D) (fun _ _ => rfl)

def hit (I : Ideal R) : Fibre W I →ₗ[D] Fibre W I :=
  (x.inclFibre I).comp (x.partFibre I 0)

lemma empty_hit (v : Density D) (h : x.Solid W) [Module.Flat R W] {I : Ideal R}
    (hf : IsFiniteLength R (R ⧸ I)) (he : mass v (maximalIdeal R) (x.Ray W) = 0) :
    v.val (LinearMap.range (x.hit (W:=W) (D:=D) I)) = 0 := by
  have := flat R h
  apply le_zero_iff.mp
  have hk : LinearMap.range (x.hit (W:=W) (D:=D) I) ≤ LinearMap.range (x.inclFibre I) :=
    by rintro _ ⟨y,rfl⟩;exact ⟨_,rfl⟩
  refine (v.mono hk).trans ((v.lower _).trans ?_)
  change v.val (x.Ray W ⊗[R] (R ⧸ I)) ≤ _
  rw [tensor_mass v _ hf,he,zero_mul]

lemma some_pos {ι : Type*} [Fintype ι] (w : Room R A) [IsNoetherianRing R]
    (u : ι → Sprout A p) (hu : ∀ i, (u i).Solid w.W)
    {I : Ideal R} (hf : IsFiniteLength R (R ⧸ I)) {g t : R} (hg : g ∉ I) (ht : t ∈ I)
    (b : A) (he : ∑ i, (u i).u 0 = algebraMap R A g + algebraMap R A t * b) :
    ∃ i, mass w.v (maximalIdeal R) ((u i).Ray w.W) ≠ 0 := by
  let f := g • LinearMap.id (R:=R) (M:=R ⧸ I)
  have hn : ∃ x, f x ≠ 0 := by
    refine ⟨1,?_⟩
    change g • (1:R ⧸ I) ≠ 0
    rw [Algebra.smul_def,mul_one];exact mt Ideal.Quotient.eq_zero_iff_mem.mp hg
  have := w.wModel.flat
  have hr := positive_range w.v w.W w.unit f hf hn
  let l := fun i => (u i).hit (W:=w.W) (D:=w.D) I
  have eq : ∑ i, l i = Plain.extend w.D w.W f := by
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := fibre_sur w.D w.W I y
    rw [LinearMap.sum_apply]
    change (∑ i, ((u i).u 0 • z) ⊗ₜ[R] (1:R ⧸ I)) = z ⊗ₜ[R] (g • (1:R ⧸ I))
    rw [←sum_tmul,←Finset.sum_smul,he,add_smul,mul_smul,IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul,add_tmul,smul_tmul,smul_tmul]
    rw [show t • (1:R ⧸ I) = 0 by rw [Algebra.smul_def,mul_one];exact Ideal.Quotient.eq_zero_iff_mem.mpr ht,
      tmul_zero,add_zero]
  by_contra! hem
  apply hr
  rw [←eq]
  exact w.v.empty_sum _ l fun i => (u i).empty_hit w.v (hu i) hf (hem i)

end Serre.Sprout
end
end

section
open Module IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
variable {A W : Type u} [CommRing A] [AddCommGroup W] [Module A W]
    {p : ℕ} [hp : Fact p.Prime]

def ModReg (W : Type u) [AddCommGroup W] [Module A W] (s t : A) :=
  ∀ x y : W, s • x = t • y → ∃ z, x = t • z

lemma mod_regular {t s : A} (h : ModReg W s t) (ht : IsSMulRegular W t)
    (hs : ∀ w : W, (∀ n : ℕ, ∃ y, w = t^n • y) → w = 0) : IsSMulRegular W s := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hx
  apply hs
  intro n
  induction n generalizing x with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨y,rfl⟩ := h x 0 (hx.trans (smul_zero t).symm)
    rw [smul_comm] at hx
    obtain ⟨z,hz⟩ := ih y (isSMulRegular_iff_right_eq_zero_of_smul.mp ht _ hx)
    exact ⟨z,by rw [hz,pow_succ',mul_smul]⟩

namespace Sprout
variable {x : Sprout A p} {s t : A}

def Control (x : Sprout A p) (s : A) := ∀ n, x.u n ∣ s * x.u (n+1)

lemma Control.solid (h : x.Control s) (hs : IsSMulRegular W s) : x.Solid W := by
  intro n y hy
  obtain ⟨b,hb⟩ := h n
  apply isSMulRegular_iff_right_eq_zero_of_smul.mp hs
  rw [←mul_smul,hb,mul_comm,mul_smul,hy,smul_zero]

lemma Control.mod' (h : x.Control s) (hs : ModReg W s t) (n) (w y : W)
    (hy : x.u n • w = t • y) : ∃ z, x.u (n+1) • w = t • z := by
  obtain ⟨b,hb⟩ := h n
  apply hs _ (b • y)
  rw [←mul_smul,hb,mul_comm,mul_smul,hy,smul_comm]

lemma control_sum {ι : Type*} [Fintype ι] (x : ι → Sprout A p)
    (ho : ∀ i j, i ≠ j → ∀ n, (x i).u n * (x j).u n = 0) (i) :
    (x i).Control (∑ j, (x j).u 0) := by
  intro n
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · exact dvd_mul_of_dvd_left ((x i).dvd (Nat.zero_le n)) _
  · intro j _ h
    obtain ⟨b,hb⟩ := (x j).dvd (Nat.zero_le (n+1))
    rw [hb,mul_comm _ b,mul_assoc,ho j i h,mul_zero]
  simp

end Sprout

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra (PowerSeries R) A]

lemma tau_regular (w : Room (PowerSeries R) A) : IsSMulRegular w.W (tau R A) := by
  have := w.wModel.flat
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=w.W)
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R:=R)))
  intro x y he
  apply h
  dsimp only at he
  rwa [tau,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul] at he

lemma base_mod (w : Room (PowerSeries R) A) {g : R} (hg : g ≠ 0) (b : A) :
    ModReg w.W (fromBase R A g + tau R A*b) (tau R A) := by
  have := w.wModel.flat
  intro x y he
  rw [add_smul,mul_smul,←eq_sub_iff_add_eq,←smul_sub] at he
  change algebraMap (PowerSeries R) A (C g) • x = algebraMap (PowerSeries R) A X • _ at he
  rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul] at he
  obtain ⟨z,hz⟩ := var_pair (by rwa [constantCoeff_C]) he
  exact ⟨z,by rw [tau,IsScalarTower.algebraMap_smul];exact hz⟩

lemma base_regular (w : Room (PowerSeries R) A) {g : R} (hg : g ≠ 0) (b : A) :
    IsSMulRegular w.W (fromBase R A g + tau R A*b) := by
  apply mod_regular (base_mod w hg b) (tau_regular w)
  intro y hy
  have := w.wModel.complete
  apply IsHausdorff.haus' (I:=maximalIdeal (PowerSeries R))
  intro n
  obtain ⟨z,hz⟩ := hy n
  rw [SModEq.zero,hz,tau,←map_pow,IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ps_X_mem_max n) Submodule.mem_top

lemma finite_test [IsHausdorff (maximalIdeal R) R] {g : R} (hg : g ≠ 0) :
    ∃ I : Ideal (PowerSeries R), IsFiniteLength (PowerSeries R) ((PowerSeries R) ⧸ I) ∧ C g ∉ I ∧ (X:(PowerSeries R)) ∈ I := by
  obtain ⟨n,hn⟩ := not_forall.mp (mt (adic_zero (maximalIdeal R) (x:=g)) hg)
  let I := (maximalIdeal R ^ n).comap constantCoeff
  have hi : maximalIdeal (PowerSeries R) ^ n ≤ I := by
    rw [show maximalIdeal (PowerSeries R) = (maximalIdeal R).comap constantCoeff from Ideal.ext mem_ps_max]
    exact Ideal.le_comap_pow (constantCoeff : (PowerSeries R) →+* R) n
  exact ⟨I,finite_quotient hi,by simpa [I] using hn,by simp [I]⟩

end Serre
end
end

section
open Function IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {p : ℕ} [hp : Fact p.Prime]

structure Piece [Algebra R A] (w : Room R A) (p : ℕ) [Fact p.Prime] where
  x : Sprout A p
  solid : x.Solid w.W
  pos : mass w.v (maximalIdeal R) (x.Ray w.W) ≠ 0

namespace Piece
variable [Algebra R A] {w : Room R A} (e : Piece w p)

abbrev V := ↥(e.x.Ray w.W)
instance flat [IsNoetherianRing R] : Module.Flat R e.V :=
  letI := w.wModel.flat
  Sprout.flat R e.solid

lemma finite : mass w.v (maximalIdeal R) e.V ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [w.unit];exact ENNReal.one_ne_top)
    (e.x.mass_le w.v (maximalIdeal R))

lemma positive : 0 < (mass w.v (maximalIdeal R) e.V).toReal :=
  ENNReal.toReal_pos e.pos e.finite

end Piece

namespace Wt.Ladder
variable {ι : Type u} [IsDomain R] [IsNoetherianRing R] [Finite ι] {L : Ladder R ι p}
    [Algebra (PowerSeries R) A] (w : L.Output A) (i : ι)

structure Branch extends Piece w.space p where
  lift : ∀ n, drop R A (x.u n) = w.val n i
  pure : ∀ z : x.Ray w.space.W, (∃ y, z.val = tau R A • y) → ∃ y : x.Ray w.space.W, z = tau R A • y

set_option synthInstance.maxHeartbeats 100000 in
lemma choose_branch [IsHausdorff (maximalIdeal R) R] (hm : (p:R) ∈ maximalIdeal R)
    {J : Type*} [Fintype J] (c : J → ι)
    (ho : ∀ i j, i ≠ j → IsNilpotent ((L.atN 0).val (c i)*(L.atN 0).val (c j)))
    {g : R} (hg : g ≠ 0) (he : ∑ j, (L.atN 0).val (c j) = algebraMap R (L.A 0) g) :
    ∃ j, Nonempty (Branch w (c j)) := by
  choose f hf ht using fun j => w.lift hm (c j)
  let u := fun j => (⟨f j,ht j⟩ : Sprout A p)
  let s := ∑ j, (u j).u 0
  have h : tau R A ∣ s - fromBase R A g := by
    rw [←drop_zero,map_sub,sub_eq_zero]
    unfold s
    rw [map_sum,show drop R A (fromBase R A g) = faceBase R A g from rfl,←w.coeff,←he,map_sum (w.map 0)]
    exact Finset.sum_congr rfl fun j _ => hf j 0
  obtain ⟨b,hb⟩ := h
  have hs : s = fromBase R A g + tau R A*b := sub_eq_iff_eq_add'.mp hb
  have hc (j) : (u j).Control s := by
    apply Sprout.control_sum
    intro i j hij n
    have := w.complete
    refine orth_sharp (I:=origin (PowerSeries R) A) (drop R A) drop_ker
      (u i).step (u j).step (fun m => ?_) n
    change drop R A (f i m)*drop R A (f j m) = 0
    rw [hf,hf,w.orth hm (ho i j hij)]
  have hd (j) : (u j).Solid w.space.W :=
    (hc j).solid (by rw [hs];exact base_regular w.space hg b)
  obtain ⟨I,hi,hn,hx⟩ := finite_test hg
  obtain ⟨j,hj⟩ := Sprout.some_pos w.space u hd hi hn hx b hs
  exact ⟨j,⟨⟨⟨u j,hd j,hj⟩,hf j,
    Sprout.pure ((hc j).mod' (by rw [hs];exact base_mod w.space hg b))⟩⟩⟩

namespace Branch
variable {w i} (e : Branch w i)
lemma kill (hm : (p:R) ∈ maximalIdeal R) {y : L.A 0}
    (hy : IsNilpotent (y*(L.atN 0).val i)) (n) :
    w.map 0 y * drop R A (e.x.u n) = 0 := by
  rw [e.lift,Output.val,←w.transit (Nat.zero_le n) y,←map_mul]
  exact w.zero hm (van_times i hy)

lemma regular : IsSMulRegular e.V (tau R A) :=
  fun _ _ h => Subtype.ext ((tau_regular w.space) (congrArg Subtype.val h))

end Branch
end Wt.Ladder
end Serre
end
end

section
open Function IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
open scoped Conv
namespace Sprout
variable {R A W D : Type u} [CommRing A] [AddCommGroup W] [Module A W]
    {p : ℕ} [hp : Fact p.Prime] (x : Sprout A p)

abbrev series := x.map C
abbrev stream (W : Type u) [AddCommGroup W] [Module A W] := ↥(x.series.Ray (ℕ → W))

lemma acts (n) (f : ℕ → W) : x.series.u n • f = x.u n • f :=
  funext fun i => Conv.const _ f i

lemma series_solid (h : x.Solid W) : x.series.Solid (ℕ → W) := by
  intro n f he
  rw [x.acts] at he ⊢
  exact funext fun i => h n _ (congrFun he i)

lemma at_coeff (f : x.stream W) (m) : f.val m ∈ x.Ray W := by
  obtain ⟨n,y,hy⟩ := f.property
  rw [hy,x.acts]
  exact x.mem n (y m)

lemma head (z : x.Ray W) : Conv.head z.val ∈ x.series.Ray (ℕ → W) := by
  obtain ⟨n,y,hy⟩ := z.property
  refine ⟨n,Conv.head y,?_⟩
  rw [hy,x.acts]
  funext i;cases i <;> simp [Conv.head]

variable [Ring D] [Module D W] [SMulCommClass A D W]
def bottom (D : Type u) [Ring D] [Module D W] [SMulCommClass A D W] :
    x.stream W →ₗ[D] x.Ray W where
  toFun f := ⟨_,x.at_coeff f 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CommRing R] [IsLocalRing R] [Algebra R A] [Module R W] [IsScalarTower R A W]
    [SMulCommClass R D W]

lemma mass_series (v : Density D) :
    letI := seriesAlg R A
    letI : IsScalarTower (PowerSeries R) (PowerSeries A) (ℕ → W) :=
      ⟨fun a b f => by
        change Conv.act ((PowerSeries.map (algebraMap R A) a)*b) f = Conv.act a (Conv.act b f)
        rw [Conv.assoc,Conv.map_smul]⟩
    mass v (maximalIdeal (PowerSeries R)) (x.stream W) =
      mass v (maximalIdeal R) (x.Ray W) := by
  letI := seriesAlg R A
  letI : IsScalarTower (PowerSeries R) (PowerSeries A) (ℕ → W) :=
      ⟨fun a b f => by
        change Conv.act ((PowerSeries.map (algebraMap R A) a)*b) f = Conv.act a (Conv.act b f)
        rw [Conv.assoc,Conv.map_smul]⟩
  apply mass_change v (x.bottom D) (fun z => ⟨⟨_,x.head z⟩,rfl⟩)
  · intro a ha f
    refine ⟨constantCoeff a,(mem_ps_max _).mp ha,Subtype.ext ?_⟩
    change Conv.act a f.val 0 = constantCoeff a • f.val 0
    simp [Conv.act,coeff_zero_eq_constantCoeff]
  · intro b hb
    exact ⟨C b,(mem_ps_max _).mpr (by rwa [constantCoeff_C]),fun f => Subtype.ext (Conv.const b f.val 0)⟩
  intro f hf
  obtain ⟨n,y,hy⟩ := f.property
  let t : x.stream W := ⟨fun i => f.val (i+1),n,fun i => y (i+1),by
    rw [hy,x.acts,x.acts];rfl⟩
  have he : f = (X:PowerSeries R) • t := by
    apply Subtype.ext
    funext i
    change f.val i = Conv.act X t.val i
    cases i with
    | zero => rw [Conv.var_zero];exact congrArg Subtype.val hf
    | succ i => rw [Conv.var_succ]
  rw [he];exact Submodule.smul_mem_smul ps_X_mem_max Submodule.mem_top

end Sprout
namespace Piece
variable {R A : Type u} [CommRing A] [CommRing R] [IsLocalRing R] [Algebra R A]
    {w : Room R A} {p : ℕ} [hp : Fact p.Prime] (e : Piece w p)

def series : letI := seriesAlg R A
    Piece w.series p := by
  letI := seriesAlg R A
  exact ⟨e.x.series,e.x.series_solid e.solid,
    (e.x.mass_series (R:=R) (W:=w.W) w.v).symm ▸ e.pos⟩

end Piece
end Serre
end
end

section
open Function IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
open scoped Conv
namespace Sprout
variable {A W D : Type u} [CommRing A] [AddCommGroup W] [Module A W]
    {p : ℕ} [hp : Fact p.Prime] (x : Sprout A p)
    {I : Ideal A} [IsAdicComplete I W] {a : A} (h : a ∈ I.radical)

lemma value_mem (z : x.stream W) : Conv.value h z.val ∈ x.Ray W := by
  obtain ⟨n,y,hy⟩ := z.property
  rw [hy,x.acts,Conv.value_smul]
  exact x.mem _ _

def point (D : Type u) [Ring D] [Module D W] [SMulCommClass A D W] :
    x.stream W →ₗ[D] x.Ray W where
  toFun z := ⟨_,x.value_mem h z⟩
  map_add' _ _ := Subtype.ext (Conv.value_add h _ _)
  map_smul' _ _ := Subtype.ext (Conv.value_smul h _ _)

variable [Ring D] [Module D W] [SMulCommClass A D W]

lemma point_sur : Surjective (x.point (W:=W) h D) :=
  fun z => ⟨⟨_,x.head z⟩,Subtype.ext (Conv.value_head h z.val)⟩

lemma point_ker (hs : x.Solid W) (z : x.stream W) :
    x.point h D z = 0 ↔ ∃ y, z = Conv.delta a • y := by
  have ev : x.point h D z = 0 ↔ Conv.value h z.val = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [ev,Conv.value_zero]
  constructor
  · apply Sprout.pure _ z
    intro n w y hy
    rw [←Conv.value_zero h,x.acts,Conv.value_smul]
    apply hs
    rw [←Conv.value_smul,←x.acts,Conv.value_zero]
    exact ⟨y,hy⟩
  rintro ⟨y,rfl⟩
  exact ⟨y.val,rfl⟩

lemma point_action [IsAdicComplete I A] (z : x.stream W) (f : PowerSeries A) :
    x.point h D (f • z) = Conv.point h f • x.point h D z :=
  Subtype.ext (Conv.point_smul h f z.val)

include h in
lemma point_regular : IsSMulRegular (x.stream W) (Conv.delta a) :=
  fun _ _ he => Subtype.ext (Conv.regular h (congrArg Subtype.val he))

end Sprout
end Serre
end
end

section
open Function
universe u
noncomputable section
namespace Serre.Plain
variable {R : Type u} [Ring R] {X Y Z U : Plain R}

lemma Map.up {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) : X.up.Map Y.up f := by
  constructor
  · rintro (_|i) x hx
    · rw [← show 0 = x from hx,map_zero]
      exact Y.up.at_zero _
    exact h.deg i x hx
  · intro x
    rw [up_d,up_d,h.comm,map_neg]

namespace Map
variable {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
lemma cone_boundary (n : ℕ) (u : X.H n) :
    hf.cone_seq.delta n (X.upH n u) = hf.onH n u := by
  obtain ⟨x,rfl⟩ := X.cl_surj _ u
  rw [upH_cl,onH_cl]
  apply hf.cone_seq.delta_eq _ _ (0,x.val) rfl
  change (f x.val,(0:X.V)) = (Y.d 0 + f x.val,-X.d x.val)
  rw [map_zero,zero_add,cyc_d,neg_zero]

lemma cone_exact (n : ℕ) : Exact (hf.onH n) (hf.cone_seq.F.onH n) := by
  intro y
  rw [hf.cone_seq.ex_left n y]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x',rfl⟩ := (X.upH n).surjective x
    exact ⟨x',(hf.cone_boundary n x').symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,hf.cone_boundary n x⟩

lemma cone_surjective (hi : ∀ n, Injective (hf.onH n)) (n : ℕ) :
    Surjective (hf.cone_seq.F.onH n) := by
  intro u
  apply (hf.cone_seq.ex_mid n u).mp
  cases n with
  | zero => have := X.up_sub; exact Subsingleton.elim _ _
  | succ n =>
    have hv := (hf.cone_seq.ex_right n _).mpr (show ∃ z, hf.cone_seq.G.onH (n+1) z =
        hf.cone_seq.G.onH (n+1) u from ⟨u,rfl⟩)
    generalize he : hf.cone_seq.G.onH (n+1) u = v at hv ⊢
    obtain ⟨x,rfl⟩ := (X.upH n).surjective v
    rw [hf.cone_boundary] at hv
    rw [hi n (hv.trans (map_zero _).symm),map_zero]

lemma cone_vanish (hi : ∀ n, Injective (hf.onH n)) {n : ℕ} (hs : Surjective (hf.onH n)) :
    Subsingleton (hf.cone.H n) := by
  refine (subsingleton_iff_forall_eq 0).mpr ?_
  intro u
  obtain ⟨y,rfl⟩ := hf.cone_surjective hi n u
  exact (hf.cone_exact n y).mpr (hs y)

lemma bij_of_cone (hc : hf.cone.Acyclic) (n) : Bijective (hf.onH n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [←hf.cone_boundary,hf.cone_seq.ex_right] at hx
    obtain ⟨v,hv⟩ := hx
    have : X.upH n x = 0 :=
      hv.symm.trans ((congrArg _ (@Subsingleton.elim _ (hc _) v 0)).trans (map_zero _))
    exact (X.upH n).injective (this.trans (map_zero _).symm)
  intro y
  exact (hf.cone_exact n y).mp (@Subsingleton.elim _ (hc _) _ _)

end Map
abbrev duo (X Y : Plain R) : Plain R where
  V := X.V × Y.V
  top := max X.top Y.top
  p n := (X.p n).prodMap (Y.p n)
  d := X.d.prodMap Y.d
  pp i j x := by simp only [LinearMap.prodMap_apply,pp];split <;> rfl
  total x := by
    apply Prod.ext
    · simp only [Prod.fst_sum,LinearMap.prodMap_apply]; exact X.large_sum (le_max_left _ _) _
    · simp only [Prod.snd_sum,LinearMap.prodMap_apply]; exact Y.large_sum (le_max_right _ _) _
  dd _ := Prod.ext (X.dd _) (Y.dd _)
  dz _ := Prod.ext (X.dz _) (Y.dz _)
  ds i _ := Prod.ext (X.ds i _) (Y.ds i _)

lemma duo_at {n x y} : (duo X Y).At n (x,y) ↔ X.At n x ∧ Y.At n y := Prod.mk.injEq .. |>.to_iff
lemma duo_d (x y) : (duo X Y).d (x,y) = (X.d x,Y.d y) := rfl
lemma duo_p (n x y) : (duo X Y).p n (x,y) = (X.p n x,Y.p n y) := rfl
lemma inl (X Y : Plain R) : X.Map (duo X Y) (LinearMap.inl _ _ _) :=
  ⟨fun _ _ h => duo_at.mpr ⟨h,Y.at_zero _⟩,fun _ => Prod.ext rfl (map_zero Y.d)⟩
lemma inr (X Y : Plain R) : Y.Map (duo X Y) (LinearMap.inr _ _ _) :=
  ⟨fun _ _ h => duo_at.mpr ⟨X.at_zero _,h⟩,fun _ => Prod.ext (map_zero X.d) rfl⟩
lemma fst (X Y : Plain R) : (duo X Y).Map X (LinearMap.fst _ _ _) :=
  ⟨fun _ _ h => (duo_at.mp h).1,fun _ => rfl⟩
lemma snd (X Y : Plain R) : (duo X Y).Map Y (LinearMap.snd _ _ _) :=
  ⟨fun _ _ h => (duo_at.mp h).2,fun _ => rfl⟩
lemma duo_seq (X Y : Plain R) :
    SE X (duo X Y) Y (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) where
  F := inl X Y
  G := snd X Y
  inj _ _ h := congrArg Prod.fst h
  sur y := ⟨(0,y),rfl⟩
  ex := by
    rintro ⟨x,y⟩
    change y = 0 ↔ ∃ z, (z,(0:Y.V)) = (x,y)
    simp [eq_comm]

lemma Map.cone_acyclic {f : X.V →ₗ[R] Y.V} (h : X.Map Y f)
    (he : ∀ n, Bijective (h.onH n)) : h.cone.Acyclic :=
  fun n => h.cone_vanish (fun i => (he i).1) (he n).2

lemma Map.cone_bij {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) (he : Bijective f) :
    h.cone.Acyclic := by
  let e : X.Iso Y := ⟨LinearEquiv.ofBijective _ he,h⟩
  exact h.cone_acyclic fun i => (e.onH i).bijective

lemma Acyclic.up (h : X.Acyclic) : X.up.Acyclic := by
  rintro (_|i)
  · exact X.up_sub
  have := h i
  exact (X.upH i).symm.toEquiv.subsingleton

lemma Acyclic.down (h : X.up.Acyclic) : X.Acyclic := by
  intro i
  have := h (i+1)
  exact (X.upH i).toEquiv.subsingleton

namespace Map
variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (h : X.Map Y f) (k : Y.Map Z g)
def octIn (h : X.Map Y f) (k : Y.Map Z g) :
    h.cone.V →ₗ[R] (duo (k.comp h).cone (Map.id Y).cone).V where
  toFun x := ((g x.1,x.2),(x.1,f x.2))
  map_add' _ _ := Prod.ext (Prod.ext (map_add g _ _) rfl) (Prod.ext rfl (map_add f _ _))
  map_smul' _ _ := Prod.ext (Prod.ext (map_smul g _ _) rfl) (Prod.ext rfl (map_smul f _ _))

def octOut (h : X.Map Y f) (k : Y.Map Z g) :
    (duo (k.comp h).cone (Map.id Y).cone).V →ₗ[R] k.cone.V where
  toFun x := (x.1.1 - g x.2.1, f x.1.2 - x.2.2)
  map_add' := by
    rintro ⟨⟨_,_⟩,_,_⟩ ⟨⟨_,_⟩,_,_⟩
    simp only [Prod.mk_add_mk,map_add,Prod.mk.injEq]
    constructor <;> abel
  map_smul' := by
    rintro r ⟨⟨_,_⟩,_,_⟩
    simp only [Prod.smul_mk,map_smul,smul_sub,RingHom.id_apply]

lemma oct_seq : SE h.cone (duo (k.comp h).cone (Map.id Y).cone) k.cone
    (octIn h k) (octOut h k) where
  F := by
    constructor
    · intro i x hx
      have hy : Y.At i x.1 := congrArg Prod.fst (show h.cone.p i x = x from hx)
      have ht : X.up.At i x.2 := congrArg Prod.snd (show h.cone.p i x = x from hx)
      exact duo_at.mpr ⟨Prod.ext (k.deg _ _ hy) ht,Prod.ext hy (h.up.deg _ _ ht)⟩
    rintro ⟨y,x⟩
    change ((Z.d (g y) + g (f x), -X.d x),(Y.d y + f x, -Y.d (f x))) =
      ((g (Y.d y + f x),-X.d x),(Y.d y + f x, f (-X.d x)))
    rw [map_add,k.comm,h.comm,map_neg]
  G := by
    constructor
    · intro i x hx
      obtain ⟨a,b⟩ := duo_at.mp hx
      have hz : Z.At i x.1.1 := congrArg Prod.fst (show (k.comp h).cone.p i x.1 = _ from a)
      have ht : X.up.At i x.1.2 := congrArg Prod.snd (show (k.comp h).cone.p i x.1 = _ from a)
      have hy : Y.At i x.2.1 := congrArg Prod.fst (show (Map.id Y).cone.p i x.2 = _ from b)
      have hu : Y.up.At i x.2.2 := congrArg Prod.snd (show (Map.id Y).cone.p i x.2 = _ from b)
      exact Prod.ext (hz.sub (k.deg _ _ hy)) ((h.up.deg _ _ ht).sub hu)
    rintro ⟨⟨z,x⟩,y,t⟩
    change (Z.d (z - g y) + g (f x - t), -Y.d (f x - t)) =
      ((Z.d z + g (f x)) - g (Y.d y + t), f (-X.d x) - (-Y.d t))
    rw [map_sub,map_sub,map_sub,map_add,h.comm,k.comm,map_neg]
    apply Prod.ext <;> dsimp <;> abel
  inj x y e := Prod.ext (congrArg (fun t => t.2.1) e) (congrArg (fun t => t.1.2) e)
  sur := by
    rintro ⟨z,y⟩
    refine ⟨((z,0),(0,-y)),?_⟩
    change (z - g 0,f 0 - -y) = _
    simp
  ex := by
    rintro ⟨⟨z,x⟩,y,t⟩
    change (z - g y, f x - t) = (0,0) ↔ ∃ s : Y.V × X.V, ((g s.1,s.2),(s.1,f s.2)) = _
    constructor
    · intro e
      rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at e
      exact ⟨(y,x),by rw [e.1,e.2]⟩
    rintro ⟨⟨w,u⟩,e⟩
    simp only [Prod.mk.injEq] at e
    rw [←e.1.1,←e.1.2,←e.2.1,←e.2.2,sub_self,sub_self]

end Map
end Serre.Plain
end
end

section
open Function
universe u
noncomputable section
namespace Serre

structure Act (A D : Type u) [CommRing A] [Ring D] where
  c : Plain D
  [space : Module A c.V]
  [commute : SMulCommClass A D c.V]
  grade : ∀ a : A, ∀ i x, c.At i x → c.At i (a • x)
  diff : ∀ a : A, ∀ x, c.d (a • x) = a • c.d x

instance Act.instSpace {A D : Type u} [CommRing A] [Ring D] (obj : Act A D) : Module A obj.c.V := obj.space
instance Act.instCommute {A D : Type u} [CommRing A] [Ring D] (obj : Act A D) : SMulCommClass A D obj.c.V := obj.commute

namespace Act
variable {A B D : Type u} [CommRing A] [CommRing B] [Ring D]
    (X : Act A D) (Y : Act B D)

def m (a : A) : Module.End D X.c.V where
  toFun x := a • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

lemma mult (a : A) : X.c.Map X.c (X.m a) := ⟨X.grade a,X.diff a⟩

abbrev cut (a : A) : Act A D where
  c := (X.mult a).cone
  grade b := by
    intro i z hz
    have h1 : X.c.At i z.1 := congrArg Prod.fst hz
    have h2 : X.c.up.At i z.2 := congrArg Prod.snd hz
    exact Prod.ext (X.grade b i _ h1) ((X.mult b).up.deg _ _ h2)
  diff b z := by
    change (X.c.d (b • z.1) + a • b • z.2,-X.c.d (b • z.2)) =
      (b • (X.c.d z.1 + a • z.2),b • -X.c.d z.2)
    rw [X.diff,X.diff,smul_add,smul_neg,smul_comm a]

def K (X : Act A D) : List A → Act A D
  | [] => X
  | a::xs => (X.cut a).K xs

lemma top (xs : List A) : (X.K xs).c.top = X.c.top + xs.length := by
  induction xs generalizing X with
  | nil => rfl
  | cons a xs ih =>
    rw [K,ih,List.length_cons]
    change max X.c.top (X.c.top+1) + xs.length = _
    omega

structure Map (σ : A →+* B) (f : X.c.V →ₗ[D] Y.c.V) : Prop where
  hom : X.c.Map Y.c f
  lin : ∀ a : A, ∀ x, f (a • x) = σ a • f x

variable {X Y} {σ : A →+* B} {f : X.c.V →ₗ[D] Y.c.V}

lemma Map.cut (h : X.Map Y σ f) (a : A) :
    (X.cut a).Map (Y.cut (σ a)) σ (f.prodMap f) where
  hom := by
    constructor
    · intro i z hz
      exact Prod.ext (h.hom.deg _ z.1 (congrArg Prod.fst hz))
        (h.hom.up.deg _ z.2 (congrArg Prod.snd hz))
    rintro ⟨x,y⟩
    change (Y.c.d (f x)+σ a • f y,-Y.c.d (f y)) =
      (f (X.c.d x + a • y),f (-X.c.d y))
    rw [map_add,map_neg,h.lin,h.hom.comm,h.hom.comm]
  lin _ _ := Prod.ext (h.lin _ _) (h.lin _ _)

def listMap {X : Act A D} {Y : Act B D} {f : X.c.V →ₗ[D] Y.c.V} (h : X.Map Y σ f) (xs : List A) :
    (X.K xs).c.V →ₗ[D] (Y.K (xs.map σ)).c.V := match xs with
  | [] => f
  | a::xs => listMap (h.cut a) xs

lemma Map.list (h : X.Map Y σ f) (xs : List A) :
    (X.K xs).Map (Y.K (xs.map σ)) σ (listMap h xs) := by
  induction xs generalizing X Y with
  | nil => exact h
  | cons a xs ih => exact ih (h.cut a)

variable {Z U : Act A D} {l : X.c.V →ₗ[D] Z.c.V} {r : Z.c.V →ₗ[D] U.c.V}

def same {X Z : Act A D} {l : X.c.V →ₗ[D] Z.c.V} (h : X.Map Z (RingHom.id A) l) (xs : List A) :
    (X.K xs).c.V →ₗ[D] (Z.K xs).c.V := match xs with
  | [] => l
  | a::xs => same (h.cut a) xs

lemma Map.same (h : X.Map Z (RingHom.id A) l) (xs : List A) :
    (X.K xs).Map (Z.K xs) (RingHom.id A) (Act.same h xs) := by
  induction xs generalizing X Z with
  | nil => exact h
  | cons a xs ih => exact ih (h.cut a)

structure Seq (X Z U : Act A D) (l : X.c.V →ₗ[D] Z.c.V) (r : Z.c.V →ₗ[D] U.c.V) : Prop where
  F : X.Map Z (RingHom.id A) l
  G : Z.Map U (RingHom.id A) r
  seq : Plain.SE X.c Z.c U.c l r

lemma Seq.cut (h : Seq X Z U l r) (a : A) :
    Seq (X.cut a) (Z.cut a) (U.cut a) (l.prodMap l) (r.prodMap r) := by
  refine ⟨h.F.cut a,h.G.cut a,(h.F.cut a).hom,(h.G.cut a).hom,
    fun x y e => Prod.ext (h.seq.inj (congrArg Prod.fst e)) (h.seq.inj (congrArg Prod.snd e)),?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨z,rfl⟩ := h.seq.sur x
    obtain ⟨t,rfl⟩ := h.seq.sur y
    exact ⟨(z,t),rfl⟩
  rintro ⟨x,y⟩
  change (r x,r y) = (0,0) ↔ ∃ z : X.c.V × X.c.V, (l z.1,l z.2) = (x,y)
  rw [Prod.mk.injEq,h.seq.ex,h.seq.ex]
  simp only [Prod.exists,Prod.mk.injEq]
  exact ⟨by rintro ⟨⟨a,ha⟩,b,hb⟩;exact ⟨a,b,ha,hb⟩,by
    rintro ⟨a,b,ha,hb⟩;exact ⟨⟨a,ha⟩,b,hb⟩⟩

lemma Seq.list (h : Seq X Z U l r) (xs : List A) :
    Plain.SE (X.K xs).c (Z.K xs).c (U.K xs).c (same h.F xs) (same h.G xs) := by
  induction xs generalizing X Z U with
  | nil => exact h.seq
  | cons a xs ih => exact ih (h.cut a)

end Act
end Serre
end
end

section
open Function
universe u
noncomputable section
namespace Serre
variable {A B D : Type u} [CommRing A] [CommRing B] [Ring D]

namespace Plain
variable {X Y Z : Plain D}

def Match (X Y : Plain D) := ∀ i, Nonempty (X.H i ≃ₗ[D] Y.H i)
lemma Match.refl (X : Plain D) : X.Match X := fun _ => ⟨.refl _ _⟩
lemma Match.symm (e : X.Match Y) : Y.Match X := fun i => ⟨(e i).some.symm⟩
lemma Match.trans (e : X.Match Y) (l : Y.Match Z) : X.Match Z :=
  fun i => ⟨(e i).some.trans (l i).some⟩
lemma Match.closed (e : X.Match Y) {v : Density D} (h : X.Closed v) : Y.Closed v := by
  intro i;rw [←v.at_iso (e i).some];exact h i
lemma Match.euler (e : X.Match Y) (v : Density D) : X.euler v = Y.euler v := by
  unfold Plain.euler
  congr 1
  ext i;rw [Density.amt,Density.amt,v.at_iso (e i).some]

lemma Acyclic.solve (h : X.Acyclic) (x : X.V) (hx : X.d x = 0) :
    ∃ y, X.d y = x := by
  have he (i) : ∃ y, X.d y = X.p i x := by
    apply (X.H_subsingleton_iff i).mp (h i) _ (X.at_p _ _)
    cases i with
    | zero => exact X.dz _
    | succ i => rw [X.ds,hx,map_zero]
  choose f hf using he
  refine ⟨∑ i ∈ Finset.range (X.top+1), f i,?_⟩
  rw [map_sum];simp only [hf,X.total]

lemma Map.cmp {f : X.V →ₗ[D] Y.V} (h : X.Map Y f) (hc : h.cone.Acyclic) :
    X.Match Y := fun i => ⟨LinearEquiv.ofBijective _ (h.bij_of_cone hc i)⟩

end Plain

namespace Act
variable {X : Act A D} {Y : Act B D} {σ : A →+* B} {f : X.c.V →ₗ[D] Y.c.V}

lemma Map.cut_quasi (h : X.Map Y σ f) (q : h.hom.cone.Acyclic) (a : A) :
    (h.cut a).hom.cone.Acyclic := by
  intro n
  apply (Plain.H_subsingleton_iff _ _).mpr
  rintro ⟨⟨y,v⟩,x,u⟩ _ hd
  change ((Y.c.d y+σ a • v + f x,-Y.c.d v + f u),
    (-(X.c.d x + a • u), - -X.c.d u)) = ((0,0),0,0) at hd
  simp only [Prod.mk.injEq,neg_eq_zero,neg_neg] at hd
  have hu : h.hom.cone.d (v,-u) = 0 := by
    rw [h.hom.cone_d]
    simp only [map_neg,neg_neg,hd.2.2]
    refine Prod.ext ?_ rfl
    change Y.c.d v + -f u = 0
    rw [show (0:Y.c.V) = -(-Y.c.d v + f u) from by rw [hd.1.2,neg_zero]]
    abel
  obtain ⟨⟨z,t⟩,ht⟩ := q.solve _ hu
  rw [h.hom.cone_d] at ht
  simp only [Prod.mk.injEq,neg_inj] at ht
  have hk : h.hom.cone.d (y+σ a • z,x+a • t) = 0 := by
    rw [h.hom.cone_d]
    simp only [map_add,Y.diff,X.diff,h.lin,ht.2,hd.2.1,neg_zero]
    refine Prod.ext ?_ rfl
    change Y.c.d y + σ a • Y.c.d z + (f x + σ a • f t) = 0
    rw [←hd.1.1,←ht.1,smul_add]
    abel
  obtain ⟨⟨r,s⟩,he⟩ := q.solve _ hk
  rw [h.hom.cone_d] at he
  simp only [Prod.mk.injEq] at he
  refine ⟨((r,-z),(s,t)),?_⟩
  change ((Y.c.d r+σ a • -z+f s,-Y.c.d (-z)+f t),
    (-(X.c.d s + a • t),- -X.c.d t)) = _
  rw [smul_neg,map_neg,neg_neg,neg_neg,ht.1,ht.2]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rw [eq_sub_iff_add_eq.mpr he.1];abel
  rw [neg_add,he.2];abel

lemma Map.compare (h : X.Map Y σ f) (q : h.hom.cone.Acyclic)
    (xs : List A) : (X.K xs).c.Match (Y.K (xs.map σ)).c := by
  induction xs generalizing X Y with
  | nil => exact h.hom.cmp q
  | cons a xs ih => exact ih (h.cut a) (h.cut_quasi q a)

lemma Map.compare_id {Y : Act A D} {f : X.c.V →ₗ[D] Y.c.V} (h : X.Map Y (RingHom.id A) f)
    (q : h.hom.cone.Acyclic) (xs : List A) : (X.K xs).c.Match (Y.K xs).c := by
  simpa using h.compare q xs

end Act
end Serre
end
end

section
open Function
universe u
noncomputable section
namespace Serre.Act
variable {A B D : Type u} [CommRing A] [CommRing B] [Ring D]
    {X : Act A D} {Y : Act B D} {σ : A →+* B} {f : X.c.V →ₗ[D] Y.c.V}
    {a : A}

structure Reduction (X : Act A D) (Y : Act B D) (σ : A →+* B)
    (f : X.c.V →ₗ[D] Y.c.V) (a : A) : Prop extends X.Map Y σ f where
  reg : IsSMulRegular X.c.V a
  sur : Surjective f
  ker : ∀ z, f z = 0 ↔ ∃ y, z = a • y

namespace Reduction
variable (e : X.Reduction Y σ f a)
include e

lemma collapse : (X.cut a).Map Y σ (f.comp (LinearMap.fst _ _ _)) where
  hom := by
    constructor
    · intro i z hz
      exact e.hom.deg i z.1 (congrArg Prod.fst hz)
    rintro ⟨v,w⟩
    change Y.c.d (f v) = f (X.c.d v + a • w)
    rw [e.hom.comm,map_add,(e.ker _).mpr ⟨w,rfl⟩,add_zero]
  lin _ _ := e.lin _ _

lemma acyclic : e.collapse.hom.cone.Acyclic := by
  intro n
  apply (Plain.H_subsingleton_iff _ _).mpr
  rintro ⟨y,x,u⟩ _ hd
  change (Y.c.d y + f x, -(X.c.d x + a • u), - -X.c.d u) = (0,0,0) at hd
  simp only [Prod.mk.injEq,neg_eq_zero,neg_neg] at hd
  obtain ⟨v,rfl⟩ := e.sur y
  obtain ⟨w,hw⟩ := (e.ker (X.c.d v+x)).mp (by rw [map_add,←e.hom.comm];exact hd.1)
  have hu : -X.c.d w = u := by
    apply e.reg
    change a • -X.c.d w = a • u
    rw [smul_neg,←X.diff,←hw,map_add,X.c.dd,zero_add]
    exact (neg_eq_of_add_eq_zero_right hd.2.1)
  refine ⟨(0,v,-w),?_⟩
  change (Y.c.d 0 + f v, -(X.c.d v + a • -w), - -X.c.d (-w)) = _
  rw [map_zero,zero_add,smul_neg,←hw,neg_neg,map_neg,hu]
  simp only [Prod.mk.injEq,true_and,and_true]
  abel

lemma list (xs : List A) : (X.K (a::xs)).c.Match (Y.K (xs.map σ)).c :=
  e.collapse.compare e.acyclic xs

end Reduction

lemma acyclic (h : X.c.Acyclic) (xs : List A) : (X.K xs).c.Acyclic := by
  induction xs generalizing X with
  | nil => exact h
  | cons a xs ih => exact ih ((X.mult a).cone_seq.acyclic h h.up)

lemma closed_of_finite (X : Act A D) {v : Density D} (hf : v.val X.c.V ≠ ⊤) :
    X.c.Closed v := fun n => ne_top_of_le_ne_top hf
      ((v.factor (X.c.cl n) (X.c.cl_surj n)).trans
        (v.bound (X.c.cycles n).subtype (Submodule.subtype_injective _)))

lemma finite_K (X : Act A D) (v : Density D) (xs : List A) :
    v.val (X.K xs).c.V = 2^xs.length * v.val X.c.V := by
  induction xs generalizing X with
  | nil => rw [K,List.length_nil,pow_zero,one_mul]
  | cons a xs ih =>
    rw [K,ih,List.length_cons,pow_succ,mul_assoc,two_mul]
    exact congrArg (_ * ·) (v.prod _ _)

end Serre.Act
end
end

section
open Function
universe u
noncomputable section
namespace Serre.Act
variable {A D : Type u} [CommRing A] [Ring D]
    {X : Act A D} {r : A}

def Null (X : Act A D) (r : A) :=
  ∃ l : X.c.V →ₗ[A] X.c.V, ∀ z, X.c.d (l z) + l (X.c.d z) = r • z

lemma Null.cut (h : X.Null r) (a : A) : (X.cut a).Null r := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.prodMap (-l),?_⟩
  rintro ⟨z,t⟩
  change (X.c.d (l z)+a • -l t + l (X.c.d z+a • t),-X.c.d (-l t)+ -l (-X.c.d t)) =
    (r • z,r • t)
  rw [map_add,map_smul,map_neg,map_neg,neg_neg,neg_neg,smul_neg,hl]
  exact Prod.ext (by dsimp only;rw [←hl z];abel) rfl

lemma null_cut (X : Act A D) (a : A) : (X.cut a).Null a := by
  let l : X.c.V × X.c.V →ₗ[A] X.c.V × X.c.V :=
    (LinearMap.inr _ _ _).comp (LinearMap.fst _ _ _)
  refine ⟨l,?_⟩
  rintro ⟨z,t⟩
  change (X.c.d 0+a • z+0,-X.c.d z+(X.c.d z+a • t)) = (a • z,a • t)
  rw [map_zero,zero_add,add_zero,neg_add_cancel_left]

lemma Null.list (h : X.Null r) (xs : List A) : (X.K xs).Null r := by
  induction xs generalizing X with
  | nil => exact h
  | cons a xs ih => exact ih (h.cut a)

lemma null_mem (X : Act A D) {xs : List A} (h : r ∈ xs) : (X.K xs).Null r := by
  induction xs generalizing X with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact (X.null_cut _).list xs
    exact ih (X.cut a) h

def kills (X : Act A D) : Ideal A :=
  { carrier := {r | ∀ z, X.c.d z = 0 → ∃ y, X.c.d y = r • z}
    zero_mem' := fun z _ => ⟨0,by rw [map_zero,zero_smul]⟩, add_mem' := by
      intro a b ha hb z hz
      obtain ⟨y,hy⟩ := ha z hz
      obtain ⟨t,ht⟩ := hb z hz
      exact ⟨y+t,by rw [map_add,hy,ht,add_smul]⟩
    smul_mem' := by
      intro a b hb z hz
      obtain ⟨y,hy⟩ := hb z hz
      exact ⟨a • y,by rw [X.diff,hy];exact (mul_smul a b z).symm⟩ }

lemma Null.kill (h : X.Null r) : r ∈ X.kills := by
  obtain ⟨l,hl⟩ := h
  intro z hz
  exact ⟨l z,by simpa only [hz,map_zero,add_zero] using hl z⟩

lemma kills_K (X : Act A D) (xs : List A) :
    Ideal.ofList xs ⊔ Module.annihilator A X.c.V ≤ (X.K xs).kills := by
  classical
  apply sup_le
  · rw [Ideal.ofList,Ideal.span_le]
    intro a ha
    exact (X.null_mem (show a ∈ xs from ha)).kill
  intro a ha
  exact (Null.list (X:=X) (r:=a) ⟨0,fun y => by
    rw [LinearMap.zero_apply,map_zero,LinearMap.zero_apply,zero_add,Module.mem_annihilator.mp ha]⟩ xs).kill

lemma kill_onH (h : r ∈ X.kills) (i) (z : X.c.H i) : (X.mult r).onH i z = 0 := by
  obtain ⟨z,rfl⟩ := X.c.cl_surj i z
  rw [Plain.Map.onH_cl,Plain.cl_zero]
  exact h z.val (Plain.cyc_d z)

end Serre.Act
end
end

section
open Function
universe u
noncomputable section
namespace Serre.Act
variable {A D : Type u} [CommRing A] [Ring D]
  {X : Act A D} {v : Density D}

abbrev pair (X Y : Act A D) : Act A D where
  c := Plain.duo X.c Y.c
  grade a i x hx := Prod.ext (X.grade a i x.1 (congrArg Prod.fst hx))
    (Y.grade a i x.2 (congrArg Prod.snd hx))
  diff a x := Prod.ext (X.diff a x.1) (Y.diff a x.2)

lemma pair_seq (X Y : Act A D) :
    Seq X (X.pair Y) Y (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) :=
  ⟨⟨(Plain.duo_seq _ _).F,fun a x => Prod.ext rfl (smul_zero a).symm⟩,
    ⟨(Plain.duo_seq _ _).G,fun _ _ => rfl⟩,Plain.duo_seq _ _⟩

abbrev twist {f : X.c.V →ₗ[D] X.c.V} (h : X.Map X (RingHom.id A) f) : Act A D where
  c := h.hom.cone
  grade b i z hz := Prod.ext (X.grade b i z.1 (congrArg Prod.fst hz))
    ((X.mult b).up.deg i z.2 (congrArg Prod.snd hz))
  diff b z := by
    change (X.c.d (b • z.1) + f (b • z.2),-X.c.d (b • z.2)) =
      (b • (X.c.d z.1 + f z.2),b • -X.c.d z.2)
    rw [X.diff,X.diff,smul_add,smul_neg,h.lin];rfl

lemma scalar (X : Act A D) (a : A) : X.Map X (RingHom.id A) (X.m a) :=
  ⟨X.mult a,fun b z => smul_comm _ _ _⟩

lemma twist_eq {f g : X.c.V →ₗ[D] X.c.V}
    (h : X.Map X (RingHom.id A) f) (k : X.Map X (RingHom.id A) g) (he : f = g) :
    twist h = twist k := by subst g;rfl

lemma prod_seq (X : Act A D) (a b : A) :
    ∃ L : Act A D, ∃ i j, Seq (X.cut a) ((X.cut (b*a)).pair L) (X.cut b) i j ∧ L.c.Acyclic := by
  have h : X.Map X (RingHom.id A) ((X.m b).comp (X.m a)) :=
    ⟨(X.mult b).comp (X.mult a),fun r z => by
      rw [LinearMap.comp_apply,(X.scalar a).lin,(X.scalar b).lin];rfl⟩
  have l : X.Map X (RingHom.id A) LinearMap.id := ⟨Plain.Map.id _,fun _ _ => rfl⟩
  let Q := (twist h).pair (twist l)
  have o := (X.mult a).oct_seq (X.mult b)
  have s : Seq (X.cut a) Q (X.cut b) (Plain.Map.octIn (X.mult a) (X.mult b))
      (Plain.Map.octOut (X.mult a) (X.mult b)) := by
    refine ⟨⟨o.F,fun r z => ?_⟩,⟨o.G,fun r z => ?_⟩,o⟩
    · exact Prod.ext (Prod.ext ((X.scalar b).lin _ _) rfl) (Prod.ext rfl ((X.scalar a).lin _ _))
    change (r • z.1.1 - X.m b (r • z.2.1),X.m a (r • z.1.2) - r • z.2.2) =
      (r • (z.1.1 - X.m b z.2.1),r • (X.m a z.1.2 - z.2.2))
    rw [smul_sub,smul_sub,(X.scalar a).lin,(X.scalar b).lin];rfl
  have eq : twist h = X.cut (b*a) := twist_eq h (X.scalar (b*a))
    (LinearMap.ext fun z => (mul_smul b a z).symm)
  rw [←eq]
  exact ⟨twist l,_,_,s,(Plain.Map.id X.c).cone_bij bijective_id⟩

lemma mul_euler (X : Act A D) (a b : A) (xs : List A)
    (ha : (X.K (a::xs)).c.Closed v) (hb : (X.K (b::xs)).c.Closed v) :
    (X.K (b*a::xs)).c.Closed v ∧
    (X.K (b*a::xs)).c.euler v = (X.K (a::xs)).c.euler v + (X.K (b::xs)).c.euler v := by
  obtain ⟨L,i,j,s,hl⟩ := X.prod_seq a b
  have c := (s.list xs).closed ha hb
  have t := (pair_seq (X.cut (b*a)) L).list xs
  have u := acyclic hl xs
  have d := t.closed_left c (u.closed v)
  have q := (s.list xs).euler ha hb
  rw [t.euler d (u.closed v),u.euler,add_zero] at q
  exact ⟨d,q⟩

lemma first_power (X : Act A D) (a : A) (xs : List A)
    (h : (X.K (a::xs)).c.Closed v) (n : ℕ) (hn : 0 < n) :
    (X.K (a^n::xs)).c.Closed v ∧
    (X.K (a^n::xs)).c.euler v = n * (X.K (a::xs)).c.euler v := by
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    rw [pow_succ]
    obtain ⟨c,d⟩ := X.mul_euler a (a^n) xs h ih.1
    exact ⟨c,by rw [d,ih.2,Nat.cast_succ];ring⟩

lemma power (X : Act A D) (xs : List A) (h : (X.K xs).c.Closed v) (n : ℕ) (hn : 0 < n) :
    (X.K (xs.map (·^n))).c.Closed v ∧
    (X.K (xs.map (·^n))).c.euler v = (n:ℝ)^xs.length * (X.K xs).c.euler v := by
  induction xs generalizing X with
  | nil => simpa
  | cons a xs ih =>
    have e := X.first_power a xs h n hn
    have k := ih (X.cut (a^n)) e.1
    rw [List.map_cons,K,List.length_cons]
    exact ⟨k.1,by rw [k.2,←K,e.2,pow_succ,mul_assoc]⟩

end Serre.Act
end
end

section
open Function Module
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {A D W : Type u} [CommRing A] [Ring D] [AddCommGroup W] [Module D W]

lemma Density.nil_bound (v : Density D) (f : Module.End D W) {k : ℕ}
    (h : ∀ z, (f^k) z = 0) :
    v.val W ≤ k * v.val (LinearMap.ker f) := by
  have le (n : ℕ) : v.val (LinearMap.ker (f^n)) ≤ n * v.val (LinearMap.ker f) := by
    induction n with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_mul]
      change v.val (LinearMap.ker (LinearMap.id (M:=W) (R:=D))) ≤ _
      rw [LinearMap.ker_id,v.zero]
    | succ n ih =>
      let p := LinearMap.ker (f^(n+1))
      let q := LinearMap.ker (f^n)
      have inc : LinearMap.ker f ≤ p := fun x hx => by
        change (f^(n+1)) x = 0;rw [pow_succ,Module.End.mul_apply,show f x = 0 from hx,map_zero]
      let g : p →ₗ[D] q := (f.comp p.subtype).codRestrict q fun x => by
        change (f^n) (f x.val) = 0
        rw [←Module.End.mul_apply,←pow_succ];exact x.property
      have e : Exact (Submodule.inclusion inc) g := by
        intro z
        rw [show g z = 0 ↔ f z.val = 0 from
          ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩]
        exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨x,rfl⟩;exact x.property⟩
      apply (v.middle_le _ _ e).trans
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add ih le_rfl
  have e : LinearMap.ker (f^k) = ⊤ := top_unique fun x _ => h x
  rw [←v.at_top W,←e];exact le k

namespace Act
variable {X Y : Act A D}

lemma scalar_list (X : Act A D) (a : A) (xs : List A) :
    same (X.scalar a) xs = (X.K xs).m a := by
  induction xs generalizing X with
  | nil => rfl
  | cons b xs ih => exact ih (X.cut b)

lemma hom_pow (X : Act A D) (a : A) (n i) (z : X.c.H i) :
    (((X.mult a).onH i)^n) z = (X.mult (a^n)).onH i z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ((Plain.Map.onH_congr (X.mult 1) (Plain.Map.id X.c) (fun _ => one_smul _ _) i z).trans
      (Plain.Map.onH_id _ _ _)).symm
  | succ n ih =>
    rw [pow_succ,pow_succ,Module.End.mul_apply,ih,←Plain.Map.onH_comp]
    exact Plain.Map.onH_congr _ _ (fun x => (mul_smul _ _ x).symm) _ _

lemma length_step (v : Density D) {a : A} {f : X.c.V →ₗ[D] Y.c.V}
    (h : Seq X X Y (X.m a) f) (xs : List A) {k : ℕ} (hk : a^k ∈ (X.K xs).kills) (i : ℕ) :
    v.val ((X.K xs).c.H i) ≤ k * v.val ((Y.K xs).c.H (i+1)) := by
  have e := h.list xs
  rw [scalar_list X a xs] at e
  have he := e.ex_left i
  refine (v.nil_bound ((X.K xs).mult a |>.onH i) (k:=k) ?_).trans (mul_le_mul_right ?_ _)
  · intro z;rw [hom_pow,kill_onH hk]
  change v.val (LinearMap.ker (e.F.onH i)) ≤ _
  rw [LinearMap.exact_iff.mp he]
  exact v.lower _

lemma list_power (xs : List A) (n : ℕ) (hn : 0 < n) :
    Ideal.ofList xs ^ ((xs.length+1)*n) ≤ Ideal.ofList (xs.map (·^n)) := by
  induction xs with
  | nil => simp [ne_of_gt hn]
  | cons a xs ih =>
    rw [List.length_cons,add_mul,one_mul,add_comm,List.map_cons,Ideal.ofList_cons,Ideal.ofList_cons]
    exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup
      (by rw [Ideal.span_singleton_pow]) ih)

lemma killing_power {a : A} {xs : List A}
    (h : a ∈ (Ideal.ofList xs ⊔ Module.annihilator A X.c.V).radical) :
    ∃ c : ℕ, ∀ n : ℕ, 0 < n → a^(c*n) ∈ (X.K (xs.map (·^n))).kills := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*((xs.length+1)+1),fun n hn => ?_⟩
  apply X.kills_K
  rw [mul_assoc,add_mul,one_mul,pow_mul]
  exact ((Ideal.sup_pow_add_le_pow_sup_pow).trans (sup_le_sup
    (list_power xs n hn) (Ideal.pow_le_self (by omega)))) (Ideal.pow_mem_pow hk _)

end Act
end Serre
end
end

section
open Function Module TensorProduct
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Act
variable (A D : Type u) [CommRing A] [Ring D] (M : Type u) [AddCommGroup M]
    [Module A M] [Module D M] [SMulCommClass A D M]

abbrev single : Act A D where
  c := {
    V := M
    top := 0
    p
      | 0 => LinearMap.id
      | _+1 => 0
    d := 0
    pp i j x := by cases i <;> cases j <;> simp
    total x := by simp
    dd x := rfl
    dz x := rfl
    ds i x := (map_zero _).symm }
  grade a i x hx := by
    cases i with
    | zero => rfl
    | succ i => rw [←show 0 = x from hx,smul_zero];rfl
  diff a _ := (smul_zero a).symm

variable {A D M} {X : Act A D}
lemma onto_zero (v : Density D) (f : X.c.V →ₗ[D] M)
    (hs : Surjective f) (hd : ∀ z, f (X.c.d z) = 0) (hp : ∀ z, f (X.c.p 0 z) = f z) :
    v.val M ≤ v.val (X.c.H 0) := by
  let g := f.comp (X.c.cycles 0).subtype
  have hk : LinearMap.ker (X.c.cl 0) ≤ LinearMap.ker g := by
    intro z hz
    obtain ⟨t,ht⟩ := (Plain.cl_zero z).mp hz
    change f z.val = 0
    rw [←ht,hd]
  let l := LinearMap.liftOfSurjective (X.c.cl_surj 0) ⟨g,hk⟩
  apply v.factor l
  intro y
  obtain ⟨z,rfl⟩ := hs y
  let x : X.c.cycles 0 := ⟨_,Plain.mem_cycles.mpr ⟨X.c.at_p 0 z,X.c.dz z⟩⟩
  exact ⟨X.c.cl 0 x,(show l (X.c.cl 0 x) = g x from LinearMap.equivOfSurjective_apply
    (X.c.cl_surj 0) _).trans (hp z)⟩

lemma onto_list (v : Density D) {xs : List A} (h : ∀ a ∈ xs, ∀ y : M, a • y = 0)
    (f : X.c.V →ₗ[D] M) (hs : Surjective f) (hl : ∀ a : A, ∀ z, f (a • z) = a • f z)
    (hd : ∀ z, f (X.c.d z) = 0) (hp : ∀ z, f (X.c.p 0 z) = f z) :
    v.val M ≤ v.val ((X.K xs).c.H 0) := by
  induction xs generalizing X with
  | nil => exact onto_zero v f hs hd hp
  | cons a xs ih =>
    refine ih (X:=X.cut a) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (f.comp (LinearMap.fst _ _ _)) (hs.comp LinearMap.fst_surjective)
      (fun _ z => hl _ z.1) ?_ (fun z => hp z.1)
    intro z
    change f (X.c.d z.1 + a • z.2) = 0
    rw [map_add,hd,hl,h a (by simp),add_zero]

variable {R : Type u} [CommRing R] [Algebra R A]
    (A D) (W : Type u) [AddCommGroup W] [Module R W] [Module A W]
    [Module D W] [IsScalarTower R A W] [SMulCommClass R D W] [SMulCommClass A D W]
    (L : Type u) [AddCommGroup L] [Module R L]

abbrev start := single A D (W ⊗[R] L)

variable {L} {N O : Type u} [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O]

lemma extend_action (f : L →ₗ[R] N) (a : A) (x : W ⊗[R] L) :
    Plain.extend D W f (a • x) = a • Plain.extend D W f x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [smul_add,map_add,map_add,smul_add,hx,hy]

lemma start_map (f : L →ₗ[R] N) : (start A D W L).Map (start A D W N)
    (RingHom.id A) (Plain.extend D W f) := by
  refine ⟨⟨?_,fun _ => (map_zero _).symm⟩,extend_action A D W f⟩
  rintro (_|i) x hx
  · rfl
  rw [←show 0 = x from hx,map_zero];rfl

lemma start_seq [Module.Flat R W] (f : L →ₗ[R] N) (g : N →ₗ[R] O)
    (hi : Injective f) (hs : Surjective g) (he : Exact f g) :
    Seq (start A D W L) (start A D W N) (start A D W O)
      (Plain.extend D W f) (Plain.extend D W g) :=
  ⟨start_map _ _ _ _,start_map _ _ _ _,(start_map _ _ _ _).hom,(start_map _ _ _ _).hom,
    Module.Flat.lTensor_preserves_injective_linearMap _ hi,LinearMap.lTensor_surjective _ hs,
    Module.Flat.lTensor_exact W he⟩

lemma start_equiv (e : L ≃ₗ[R] N) (xs : List A) :
    ((start (R:=R) A D W L).K xs).c.Match ((start (R:=R) A D W N).K xs).c :=
  (start_map A D W e.toLinearMap).compare_id
    ((start_map _ _ _ _).hom.cone_bij (Plain.extendEquiv (D:=D) W e).bijective) xs

lemma start_scalar (r : R) :
    Plain.extend D W (r • LinearMap.id (R:=R) (M:=L)) =
      (start A D W L).m (algebraMap R A r) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul w l =>
    change w ⊗ₜ[R] (r • l) = ((algebraMap R A r) • w) ⊗ₜ[R] l
    rw [IsScalarTower.algebraMap_smul,smul_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end Serre.Act
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre
variable {A D R W : Type u} [CommRing A] [Ring D] [AddCommGroup W] [Module A W]

def divided (W : Type u) [AddCommGroup W] [Module A W] (c : A) : Ideal A :=
  { carrier := {b | ∀ w : W, ∃ y : W, b • w = c • y}
    zero_mem' w := ⟨0,by rw [zero_smul,smul_zero]⟩, add_mem' := by
      intro a b ha hb w
      obtain ⟨x,hx⟩ := ha w
      obtain ⟨y,hy⟩ := hb w
      exact ⟨x+y,by rw [add_smul,hx,hy,smul_add]⟩
    smul_mem' := by
      intro a b h w
      obtain ⟨x,hx⟩ := h w
      exact ⟨a • x,by rw [smul_eq_mul,mul_smul,hx,smul_comm]⟩ }

lemma division {b c : A} (h : b ∈ divided W c) (hc : IsSMulRegular W c) :
    ∃ k : W →ₗ[A] W, ∀ w, b • w = c • k w := by
  choose k hk using (show ∀ w : W, ∃ y : W, b • w = c • y from h)
  exact ⟨⟨⟨k,fun x y => hc (show c • k (x+y) = c • (k x+k y) from
    by rw [←hk,smul_add,smul_add,hk x,hk y])⟩,fun a x =>
      hc (show c • k (a • x) = c • a • k x from
        by rw [←hk,smul_comm c,←hk,smul_comm])⟩,hk⟩

namespace Act
variable {X : Act A D} {b c : A}

def Factors (X : Act A D) (b c : A) :=
  ∃ l : X.c.V →ₗ[A] X.c.V, (∀ z, b • z = c • l z) ∧ ∀ z, X.c.d (l z) = l (X.c.d z)

lemma Factors.cut (h : X.Factors b c) (a : A) : (X.cut a).Factors b c := by
  obtain ⟨l,hl,hd⟩ := h
  refine ⟨l.prodMap l,fun z => Prod.ext (hl z.1) (hl z.2),?_⟩
  rintro ⟨y,x⟩
  change (X.c.d (l y) + a • l x,-X.c.d (l x)) =
    (l (X.c.d y+a • x),l (-X.c.d x))
  rw [map_add,map_smul,map_neg,hd,hd]

lemma Factors.list (h : X.Factors b c) (xs : List A) : (X.K xs).Factors b c := by
  induction xs generalizing X with
  | nil => exact h
  | cons a xs ih => exact ih (h.cut a)

lemma Factors.pow (h : X.Factors b c) (n : ℕ) : X.Factors (b^n) (c^n) := by
  obtain ⟨l,hl,hd⟩ := h
  induction n with
  | zero => exact ⟨LinearMap.id,by simp,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,hd'⟩ := ih
    refine ⟨k.comp l,fun x => ?_,fun x => by rw [LinearMap.comp_apply,hd',hd];rfl⟩
    rw [pow_succ,pow_succ',mul_smul,hl,smul_comm (b^n),hk,mul_smul];rfl

lemma Factors.kills (h : X.Factors b c) (hc : c ∈ X.kills) : b ∈ X.kills := by
  obtain ⟨l,hl,hd⟩ := h
  intro z hz
  rw [hl]
  exact hc _ (by rw [hd,hz,map_zero])

variable [CommRing R] [Algebra R A] [Module R W] [IsScalarTower R A W]
    [Module D W] [SMulCommClass R D W] [SMulCommClass A D W]

lemma factor_fibre (D : Type u) [Ring D] [Module D W] [SMulCommClass R D W] [SMulCommClass A D W]
    (h : b ∈ divided W c) (hc : IsSMulRegular W c) (P : Ideal R) :
    (start (R:=R) A D W (R ⧸ P)).Factors b c := by
  obtain ⟨k,hk⟩ := division h hc
  let l := k.restrictScalars R
  let g : Fibre W P →ₗ[A] Fibre W P := {
    toFun := l.rTensor _
    map_add' := map_add _
    map_smul' := by
      intro a z
      obtain ⟨w,rfl⟩ := fibre_sur R W P z
      change k (a • w) ⊗ₜ[R] (1:R ⧸ P) = (a • k w) ⊗ₜ[R] (1:R ⧸ P)
      rw [map_smul] }
  refine ⟨g,fun z => ?_,fun _ => (map_zero g).symm⟩
  obtain ⟨w,rfl⟩ := fibre_sur R W P z
  change (b • w) ⊗ₜ[R] (1:R ⧸ P) = (c • k w) ⊗ₜ[R] (1:R ⧸ P)
  rw [hk]

lemma extended_power {a : A} {xs : List A} (hc : c ∈ (Ideal.ofList xs ⊔ Module.annihilator A X.c.V))
    (J : Ideal A) (hJ : ∀ b ∈ J, X.Factors b c)
    (h : a ∈ (Ideal.ofList xs ⊔ Module.annihilator A X.c.V ⊔ J).radical) :
    ∃ k : ℕ, ∀ n : ℕ, 0 < n → a^(k*n) ∈ (X.K (xs.map (·^n))).kills := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp hk
  obtain ⟨l,hl⟩ := killing_power (X:=X) (xs:=xs) (Ideal.le_radical hx)
  obtain ⟨m,hm⟩ := killing_power (X:=X) (xs:=xs) (Ideal.le_radical hc)
  refine ⟨k*(l+m),fun n hn => ?_⟩
  rw [mul_assoc,add_mul,pow_mul,←e]
  have hl' := hl n hn
  have hm' := ((hJ _ hy).list _).pow (m*n) |>.kills (hm n hn)
  have hv : x+y ∈ Ideal.span {x} ⊔ Ideal.span {y} := Submodule.mem_sup.mpr
    ⟨x,Ideal.subset_span rfl,y,Ideal.subset_span rfl,rfl⟩
  apply ((Ideal.sup_pow_add_le_pow_sup_pow).trans ?_) (Ideal.pow_mem_pow hv (l*n+m*n))
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hl') ((Ideal.span_singleton_le_iff_mem _).mpr hm')

end Act
end Serre
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Act
variable {R A D : Type u} [CommRing R] [CommRing A] [Ring D] [Algebra R A]
    (v : Density D) (W : Type u) [AddCommGroup W] [Module R W] [Module A W]
    [Module D W] [IsScalarTower R A W] [SMulCommClass R D W] [SMulCommClass A D W]
    (xs : List A) (M : Type u) [AddCommGroup M] [Module R M]

def Bill (R : Type u) [CommRing R] [Algebra R A] [Module R W] [IsScalarTower R A W]
    [SMulCommClass R D W] [Module R M] (t b i : ℕ) :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    (n:ℝ≥0∞)^b * v.val (((start (R:=R) A D W M).K (xs.map (·^n))).c.H i) ≤
      C*(n:ℝ≥0∞)^t

variable [Module.Flat R W] [IsNoetherianRing R] [IsLocalRing R]

lemma bill_primes [Module.Finite R M] (t b i : ℕ)
    (h : ∀ P : Ideal R, ∀ [P.IsPrime], Module.annihilator R M ≤ P →
      Bill v W xs (R ⧸ P) R t b i) : Bill v W xs M R t b i := by
  refine induction_prime_support (A:=R) (M:=M) (fun N _ _ => Bill v W xs N R t b i) ?_ ?_ ?_ ?_
  · rintro X Y _ _ _ _ e ⟨C,hC⟩
    refine ⟨C,fun n hn => ?_⟩
    rw [←v.at_iso (start_equiv A D W e (xs.map (·^n)) i).some]
    exact hC n hn
  · intro X _ _ _
    refine ⟨0,fun n hn => ?_⟩
    have ha : (start (R:=R) A D W X).c.Acyclic := by
      intro j
      refine (Plain.H_subsingleton_iff _ _).mpr (fun z _ _ => ⟨0,?_⟩)
      exact (show (0 : W ⊗[R] X) = z from Subsingleton.elim _ _)
    have := acyclic ha (xs.map (·^n)) i
    rw [v.zero,mul_zero,Nat.cast_zero,zero_mul]
  · intro P _ hp;exact h P hp
  rintro X Y Z _ _ _ _ _ _ f g hi hs he _ _ _ _ _ _ ⟨C,hC⟩ ⟨B,hB⟩
  let e := start_seq A D W f g hi hs (LinearMap.exact_iff.mpr he.symm)
  refine ⟨C+B,fun n hn => ?_⟩
  have h' := (e.list (xs.map (·^n))).ex_mid i
  refine (mul_le_mul_right (v.middle_le _ _ h') _).trans ?_
  rw [mul_add,Nat.cast_add,add_mul]
  exact add_le_add (hC n hn) (hB n hn)

def Meet (I : Ideal R) := ∃ c : A, IsSMulRegular W c ∧
  c ∈ Ideal.ofList xs ⊔ Module.annihilator A (Fibre W I) ∧
  ∀ y ∈ maximalIdeal R, algebraMap R A y ∈
    (Ideal.ofList xs ⊔ Module.annihilator A (Fibre W I) ⊔ divided W c).radical

lemma Meet.mono {W : Type u} [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
    {xs : List A} {P Q : Ideal R} (h : Meet W xs P) (hle : P ≤ Q) : Meet W xs Q := by
  obtain ⟨c,hr,hc,hm⟩ := h
  suffices he : Module.annihilator A (Fibre W P) ≤ Module.annihilator A (Fibre W Q) from
    ⟨c,hr,sup_le_sup_left he _ hc,fun y hy =>
      Ideal.radical_mono (sup_le_sup_right (sup_le_sup_left he _) _) (hm y hy)⟩
  intro a ha
  apply Module.mem_annihilator.mpr
  intro x
  let f := Submodule.factor hle
  have hs := LinearMap.lTensor_surjective W (show Surjective f from Ideal.Quotient.factor_surjective hle)
  obtain ⟨z,rfl⟩ := hs x
  have he := extend_action A R W f a z
  rw [Module.mem_annihilator.mp ha,map_zero] at he
  exact he.symm

lemma bill_residue (hw : mass v (maximalIdeal R) W ≤ 1) (t b i : ℕ)
    (hb : b ≤ 1) (hi : xs.length + b ≤ i+t) :
    Bill v W xs (R ⧸ maximalIdeal R) R t b i := by
  refine ⟨2^xs.length,fun n hn => ?_⟩
  let X := start (R:=R) A D W (R ⧸ maximalIdeal R)
  let ys := xs.map (·^n)
  by_cases ht : t < b
  · have : Subsingleton ((X.K ys).c.H i) := (X.K ys).c.H_high (by
      rw [top,show X.c.top = 0 from rfl,zero_add,List.length_map];omega)
    rw [v.zero,mul_zero]
    exact zero_le
  have h : v.val ((X.K ys).c.H i) ≤ (2:ℝ≥0∞)^xs.length := by
    apply (v.factor _ ((X.K ys).c.cl_surj i)).trans
    apply (v.bound _ (Submodule.subtype_injective _)).trans
    rw [finite_K,show ys.length = xs.length from List.length_map _]
    exact mul_le_of_le_one_right' hw
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  exact mul_le_mul' h (pow_le_pow_right₀ (by exact_mod_cast hn) (le_of_not_gt ht))

end Serre.Act
end
end

section
open Function Module IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Act
variable {R A D : Type u} [CommRing R] [CommRing A] [Ring D] [Algebra R A]
    (v : Density D) (W : Type u) [AddCommGroup W] [Module R W] [Module A W]
    [Module D W] [IsScalarTower R A W] [SMulCommClass R D W] [SMulCommClass A D W]
    (xs : List A) [Module.Flat R W] [IsNoetherianRing R] [IsLocalRing R]

lemma bill_step (P : Ideal R) [P.IsPrime] (h : Meet W xs P)
    (t b i : ℕ) {y : R} (hy : y ∈ maximalIdeal R) (hn : y ∉ P)
    (ih : ∀ J : Ideal R, ∀ [J.IsPrime], P < J → Bill v W xs (R ⧸ J) R t b (i+1)) :
    Bill v W xs (R ⧸ P) R (t+1) b i := by
  let f := y • LinearMap.id (R:=R) (M:=R ⧸ P)
  let N := LinearMap.range f
  have hi : Injective f := by
    intro x z e
    change y • x = y • z at e
    rw [Algebra.smul_def,Algebra.smul_def] at e
    exact mul_left_cancel₀ (show algebraMap R (R ⧸ P) y ≠ 0 from mt
      Ideal.Quotient.eq_zero_iff_mem.mp hn) e
  have ht : Bill v W xs ((R ⧸ P) ⧸ N) R t b (i+1) := by
    apply bill_primes
    intro J _ hJ
    apply ih
    apply lt_of_le_of_ne
    · intro a ha
      apply hJ
      apply Module.mem_annihilator.mpr
      intro z
      obtain ⟨x,rfl⟩ := N.mkQ_surjective z
      rw [←map_smul,Module.mem_annihilator.mp (show a ∈ Module.annihilator R (R ⧸ P)
        by rwa [Ideal.annihilator_quotient]) x,map_zero]
    intro e
    apply hn
    rw [e];apply hJ
    apply Module.mem_annihilator.mpr
    intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    rw [←map_smul];exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  obtain ⟨C,hC⟩ := ht
  let X := start (R:=R) A D W (R ⧸ P)
  obtain ⟨c,hr,hc,hm⟩ := h
  obtain ⟨k,hk⟩ := extended_power (X:=X) (xs:=xs) hc (divided W c)
    (fun _ hb => factor_fibre D hb hr P) (hm y hy)
  have e := start_seq A D W f N.mkQ hi N.mkQ_surjective
    (by rw [LinearMap.exact_iff,Submodule.ker_mkQ])
  unfold f at e
  rw [start_scalar (L:=R ⧸ P) A D W y] at e
  refine ⟨k*C,fun n hn => ?_⟩
  have hl := length_step v e (xs.map (·^n)) (hk n hn) i
  apply (mul_le_mul_right hl ((n:ℝ≥0∞)^b)).trans
  rw [Nat.cast_mul,Nat.cast_mul,pow_succ]
  refine (le_of_eq (show _ = (k:ℝ≥0∞)*n*((n:ℝ≥0∞)^b * _) from mul_left_comm _ _ _)).trans ?_
  apply (mul_le_mul_right (hC n hn) ((k:ℝ≥0∞)*n)).trans
  exact le_of_eq (by ring)

lemma bill (hw : mass v (maximalIdeal R) W ≤ 1) (t b i : ℕ)
    (hb : b ≤ 1) (hi : xs.length + b ≤ i+t)
    (P : Ideal R) [hp : P.IsPrime] (h : Meet W xs P)
    (hd : ringKrullDim (R ⧸ P) ≤ (t:WithBot ℕ∞)) :
    Bill v W xs (R ⧸ P) R t b i := by
  induction t generalizing i P with
  | zero =>
    have hm : P = maximalIdeal R := by
      by_contra e
      have hl := (dim_lt_of_lt_prime (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) e)).trans_le hd
      exact hl.not_ge (by simpa using (ringKrullDim_nonneg_of_nontrivial (R:=R ⧸ maximalIdeal R)))
    rw [hm];exact bill_residue v W xs hw _ _ _ hb hi
  | succ t ih =>
    by_cases e : P = maximalIdeal R
    · rw [e];exact bill_residue v W xs hw _ _ _ hb hi
    obtain ⟨y,hy,hn⟩ := Set.exists_of_ssubset
      (show (P:Set R) ⊂ maximalIdeal R from (show P < maximalIdeal R from lt_of_le_of_ne (le_maximalIdeal hp.ne_top) e))
    apply bill_step v W xs P h t b i hy hn
    intro J hJ hj
    apply ih (i+1) (by omega) J (h.mono hj.le)
    have hl := (dim_lt_of_lt_prime hj).trans_le hd
    obtain ⟨m,hm⟩ := ringKrullDim_quotient_eq_natCast J hJ.ne_top
    rw [hm] at hl ⊢
    exact_mod_cast Nat.le_of_lt_succ (show m<t+1 by exact_mod_cast hl)

end Serre.Act
end
end

section
open IsLocalRing Ideal Function
universe u
namespace Serre
variable {R : Type u} [CommRing R]

lemma length_quotient_le {I J : Ideal R} (h : I ≤ J) :
    Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ I) :=
  Module.length_le_of_surjective (Submodule.factor h) (Ideal.Quotient.factor_surjective h)

lemma prime_step {d : ℕ} (h : ((d+1:ℕ) : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ P : Ideal R, P.IsPrime ∧ P ≠ ⊥ ∧ (d:WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  obtain ⟨⟨n, f, hf⟩, hn⟩ := Order.le_krullDim_iff.mp h
  change n = d+1 at hn
  subst n
  let P := (f (Fin.succ 0)).asIdeal
  have hs : StrictMono f := LTSeries.strictMono (⟨_, f, hf⟩ : LTSeries (PrimeSpectrum R))
  have hl : (f 0).asIdeal < P := hs (show (0:Fin (d+1+1)) < Fin.succ 0 by simp)
  refine ⟨P, inferInstance, ne_bot_of_gt hl, ?_⟩
  rw [ringKrullDim_quotient]
  let g (i : Fin (d+1)) : PrimeSpectrum.zeroLocus (P : Set R) :=
    ⟨f i.succ,(PrimeSpectrum.mem_zeroLocus _ _).mpr
      (show P ≤ (f i.succ).asIdeal from hs.monotone (by simp [Fin.le_def]))⟩
  exact Order.le_krullDim_iff.mpr
    ⟨⟨d,g,fun i => hs (show i.castSucc.succ < i.succ.succ by simp [Fin.lt_def])⟩,rfl⟩

variable [IsLocalRing R]
noncomputable def volume (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :=
  Module.length R (R ⧸ (maximalIdeal R)^n)

lemma volume_quot (P : Ideal R) [IsLocalRing (R ⧸ P)] (n : ℕ) :
    volume (R ⧸ P) n = Module.length R (R ⧸ (P ⊔ maximalIdeal R ^ n)) := by
  unfold volume
  rw [← Module.length_eq_of_surjective (S := R) (R := R ⧸ P) Ideal.Quotient.mk_surjective,
    ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow]
  exact (DoubleQuot.quotQuotEquivQuotSupₐ R P _).toLinearEquiv.length_eq

lemma volume_monotone (R : Type u) [CommRing R] [IsLocalRing R] : Monotone (volume R) :=
  fun _ _ h => length_quotient_le (pow_le_pow_right h)

variable [IsNoetherianRing R]

lemma volume_step [IsDomain R] (P : Ideal R) [IsLocalRing (R ⧸ P)] (hp : P ≠ ⊥) :
    ∃ k : ℕ, ∀ n : ℕ, volume R n + volume (R ⧸ P) n ≤ volume R (n+k) := by
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  let m := maximalIdeal R
  obtain ⟨k,hk⟩ := m.exists_pow_inf_eq_pow_smul (span {x})
  refine ⟨k,fun n => ?_⟩
  let I := m ^ (n+k)
  let J := I ⊔ span {x}
  let f : R →ₗ[R] R ⧸ I := x • I.mkQ
  let g := Submodule.factor (show I ≤ J from le_sup_left)
  have he : Function.Exact f g := by
    intro u
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective u
    change Ideal.Quotient.mk J r = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Submodule.mem_sup]
    constructor
    · rintro ⟨i,hi,j,hj,rfl⟩
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hj
      refine ⟨a,?_⟩
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hi,zero_add,map_mul]
      rfl
    · rintro ⟨a,h⟩
      exact ⟨r-x*a,Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,← h,sub_eq_zero];rfl),
        x*a,mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩
  have hker : LinearMap.ker f ≤ m^n := by
    intro a ha
    have hax : a*x ∈ I ⊓ span {x} := by
      refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp ?_,mem_span_singleton.mpr (dvd_mul_left _ _)⟩
      rw [mul_comm,map_mul]
      exact ha
    have hc := hk (n+k) (Nat.le_add_left _ _)
    simp only [smul_eq_mul,mul_top,Nat.add_sub_cancel] at hc
    have hu : a*x ∈ m^n * span {x} :=
      (show m^n * (m^k ⊓ span {x}) ≤ m^n * span {x} by gcongr; exact inf_le_right)
        (hc ▸ (show a*x ∈ m^(n+k) ⊓ span {x} from hax))
    obtain ⟨b,hb,heq⟩ := mem_mul_span_singleton.mp hu
    exact (mul_right_cancel₀ hx0 heq : b = a) ▸ hb
  have hs : Surjective g := Ideal.Quotient.factor_surjective (show I ≤ J from le_sup_left)
  have hlen := Module.length_eq_add_of_exact
    (LinearMap.range f).subtype g (Submodule.subtype_injective _) hs
    (LinearMap.exact_iff.mpr ((LinearMap.exact_iff.mp he).trans (Submodule.range_subtype _).symm))
  rw [volume_quot]
  unfold volume
  rw [hlen,← f.quotKerEquivRange.length_eq]
  exact add_le_add (length_quotient_le hker) (length_quotient_le
    (sup_le (le_sup_of_le_right (pow_le_pow_right (Nat.le_add_right _ _)))
      (le_sup_of_le_left ((span_singleton_le_iff_mem _).mpr hx))))

lemma volume_base [Nontrivial R] :
    1 ≤ volume R 1 := by
  unfold volume
  rw [pow_one,ENat.one_le_iff_ne_zero]
  exact ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr
    (maximalIdeal.isMaximal R).ne_top))

theorem volume_lower [IsDomain R] {d : ℕ} (h : (d : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, (n:ℕ∞)^d ≤ volume R (K*n+1) := by
  induction d generalizing R with
  | zero =>
    refine ⟨1,one_pos,fun n => ?_⟩
    rw [pow_zero]
    exact volume_base.trans (volume_monotone _ (by omega))
  | succ d ih =>
    obtain ⟨P,hp,hn,hl⟩ := prime_step h
    have : IsLocalRing (R ⧸ P) := local_quot P
    obtain ⟨c,hc,hc'⟩ := ih hl
    obtain ⟨k,hk⟩ := volume_step P hn
    refine ⟨c+k,by omega,fun n => ?_⟩
    have hb (t : ℕ) : (n:ℕ∞)^d*t ≤ volume R (c*n+1+k*t) := by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.cast_succ,mul_add,mul_one,Nat.mul_succ,← add_assoc]
        exact (add_le_add iht ((hc' n).trans (volume_monotone _ (Nat.le_add_right _ _)))).trans
          (hk (c*n+1+k*t))
    rw [add_mul,add_right_comm,pow_succ]
    exact hb n

end Serre
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R A D : Type u} [CommRing R] [CommRing A] [Ring D] [Algebra R A]
    (v : Density D) (W : Type u) [AddCommGroup W] [Module R W] [Module A W]
    [Module D W] [IsScalarTower R A W] [SMulCommClass R D W] [SMulCommClass A D W]

lemma fibre_kill (I : Ideal R) : I.map (algebraMap R A) ≤ Module.annihilator A (Fibre W I) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  apply Module.mem_annihilator.mpr
  intro z
  obtain ⟨w,rfl⟩ := fibre_sur R W I z
  change ((algebraMap R A a) • w) ⊗ₜ[R] (1:R ⧸ I) = 0
  rw [IsScalarTower.algebraMap_smul,smul_tmul,Algebra.smul_def,mul_one]
  exact (congrArg _ (show algebraMap R (R ⧸ I) a = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (tmul_zero _ _)

lemma simultaneous {I : Ideal A} (xs : List A) (h : ∀ x ∈ xs, x ∈ I.radical) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ xs, x^k ∈ I := by
  induction xs with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons a xs ih =>
    obtain ⟨k,hk,hk'⟩ := ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    obtain ⟨l,hl⟩ := h a (by simp)
    refine ⟨k+l,by omega,fun x hx => ?_⟩
    rw [pow_add]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Ideal.mul_mem_left _ _ hl
    exact Ideal.mul_mem_right _ _ (hk' x hx)

namespace Act
variable [IsLocalRing R] [IsNoetherianRing R] [Module.Flat R W]
    (xs : List A) (P : Ideal R)

lemma bottom_bound {m n : ℕ} (h : ∀ x ∈ xs, x^n ∈ origin R A ^ m) :
    mass v (maximalIdeal R) W * (Module.length R (R ⧸ (P ⊔ maximalIdeal R ^ m)) : ℝ≥0∞) ≤
    v.val (((start (R:=R) A D W (R ⧸ P)).K (xs.map (·^n))).c.H 0) := by
  let J := P ⊔ maximalIdeal R ^ m
  have hf := finite_quotient (show maximalIdeal R ^ m ≤ J from le_sup_right)
  rw [←tensor_mass v W hf]
  let l := Submodule.factor (show P ≤ J from le_sup_left)
  refine onto_list (X:=start (R:=R) A D W (R ⧸ P)) v ?_ (Plain.extend D W l)
    (LinearMap.lTensor_surjective _ (show Surjective l from Ideal.Quotient.factor_surjective (show P ≤ J from le_sup_left)))
    (extend_action _ _ _ _) (fun _ => map_zero _) (fun _ => rfl)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  apply Module.mem_annihilator.mp
  apply fibre_kill W J
  apply Ideal.map_mono (show maximalIdeal R ^ m ≤ J from le_sup_right)
  rw [Ideal.map_pow]
  exact h x hx

lemma volume_bound [P.IsPrime] {t : ℕ} (hd : (t:WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P))
    (h : ∀ x ∈ xs, x ∈ (origin R A).radical) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, 0 < k →
      mass v (maximalIdeal R) W * (k:ℝ≥0∞)^t ≤
        v.val (((start (R:=R) A D W (R ⧸ P)).K (xs.map (·^(L*k)))).c.H 0) := by
  have : IsLocalRing (R ⧸ P) := local_quot P
  obtain ⟨K,hK,hv⟩ := volume_lower hd
  obtain ⟨m,hm,hm'⟩ := simultaneous xs h
  refine ⟨m*(K+1),by positivity,fun k hk => ?_⟩
  have he := ENat.toENNReal_strictMono.monotone (hv k)
  rw [volume_quot] at he
  simp only [ENat.toENNReal_pow,ENat.toENNReal_coe] at he
  refine (mul_le_mul_right he _).trans (bottom_bound v W xs P ?_)
  intro x hx
  rw [mul_assoc,pow_mul]
  apply Ideal.pow_le_pow_right (show K*k+1 ≤ (K+1)*k from by rw [add_mul,one_mul];omega)
  exact Ideal.pow_mem_pow (hm' _ hx) _

end Act
end Serre
end
end

section
open Function Module IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {A D : Type u} [CommRing A] [Ring D]

lemma Plain.strict {X : Plain D} (v : Density D)
    (h : ∑ i ∈ Finset.range X.top, v.amt (X.H (i+1)) < v.amt (X.H 0)) : 0 < X.euler v := by
  rw [X.euler_range v _ le_rfl,Finset.sum_range_succ',pow_zero,one_mul]
  have he : -(∑ i ∈ Finset.range X.top, v.amt (X.H (i+1))) ≤
      ∑ i ∈ Finset.range X.top, (-1 : ℝ)^(i+1) * v.amt (X.H (i+1)) := by
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases neg_one_pow_eq_or ℝ (i+1) with e|e
    · rw [e,one_mul];exact neg_le_self ENNReal.toReal_nonneg
    rw [e,neg_one_mul]
  linarith

namespace Act
variable (X : Act A D) (v : Density D) (xs : List A)

lemma strict_of_bounds (hc : (X.K xs).c.Closed v) (t : ℕ) {L : ℕ} (hL : 0 < L)
    {c : ℝ≥0∞} (hc' : 0 < c.toReal)
    (hl : ∀ k : ℕ, 0 < k → c * (k:ℝ≥0∞)^t ≤ v.val ((X.K (xs.map (·^(L*k)))).c.H 0))
    (hu : ∀ i, ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      (n:ℝ≥0∞)^1 * v.val ((X.K (xs.map (·^n))).c.H (i+1)) ≤ C*(n:ℝ≥0∞)^t) :
    0 < (X.K xs).c.euler v := by
  choose C hC using hu
  let d := X.c.top + xs.length
  let b := ∑ i ∈ Finset.range d, (C i:ℝ)
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  obtain ⟨k,hk⟩ := exists_nat_gt (b * (L:ℝ)^t / (L*c.toReal))
  have hk0 : 0 < k := by
    have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ b * (L:ℝ)^t / (L*c.toReal)) hk)
  let n := L*k
  have hn : 0 < n := Nat.mul_pos hL hk0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : b * (n:ℝ)^t < n * (c.toReal * (k:ℝ)^t) := by
    rw [div_lt_iff₀ (by positivity)] at hk
    have hh := mul_lt_mul_of_pos_right hk (show 0 < (k:ℝ)^t by positivity)
    dsimp [n]
    rw [Nat.cast_mul,mul_pow]
    convert hh using 1 <;> ring
  let Y := (X.K (xs.map (·^n))).c
  obtain ⟨hy,ey⟩ := X.power xs hc n hn
  have h0 : c.toReal * (k:ℝ)^t ≤ v.amt (Y.H 0) := by
    have e := ENNReal.toReal_mono (hy 0) (hl k hk0)
    simpa [ENNReal.toReal_mul,ENNReal.toReal_pow] using e
  have h1 : (n:ℝ) * ∑ i ∈ Finset.range d, v.amt (Y.H (i+1)) ≤ b * (n:ℝ)^t := by
    dsimp only [b]
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h' := ENNReal.toReal_mono (by finiteness) (hC i n hn)
    simpa [ENNReal.toReal_mul,ENNReal.toReal_pow] using h'
  have hg : 0 < Y.euler v := by
    apply Plain.strict
    rw [show Y.top = d by dsimp only [Y,d];rw [top,List.length_map]]
    exact lt_of_mul_lt_mul_left (h1.trans_lt (hb.trans_le
      (mul_le_mul_of_nonneg_left h0 hn'.le))) hn'.le
  exact pos_of_mul_pos_right (ey ▸ hg : 0 < (n:ℝ)^xs.length * (X.K xs).c.euler v)
    (by positivity)

variable {R : Type u} [CommRing R] [Algebra R A]
    (W : Type u) [AddCommGroup W] [Module R W] [Module A W]
    [Module D W] [IsScalarTower R A W] [SMulCommClass R D W] [SMulCommClass A D W]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Flat R W]

theorem positive (P : Ideal R) [P.IsPrime]
    (hw : mass v (maximalIdeal R) W ≤ 1) (hp : mass v (maximalIdeal R) W ≠ 0)
    (hd : (xs.length:WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P))
    (hr : ∀ x ∈ xs, x ∈ (origin R A).radical) (h : Meet W xs P) :
    let Y := ((start (R:=R) A D W (R ⧸ P)).K xs).c
    Y.Closed v ∧ 0 < Y.euler v := by
  let X := start (R:=R) A D W (R ⧸ P)
  obtain ⟨t,ht⟩ := ringKrullDim_quotient_eq_natCast P (Ideal.IsPrime.ne_top inferInstance)
  rw [ht] at hd
  have hd' : xs.length ≤ t := by exact_mod_cast hd
  have hc : (X.K xs).c.Closed v := by
    intro i
    obtain ⟨C,hC⟩ := bill v W xs hw t 0 i (by omega) (by omega) P h ht.le
    have h1 := hC 1 one_pos
    have e : xs.map (·^(1:ℕ)) = xs := by simp
    rw [e] at h1
    have hb : v.val ((X.K xs).c.H i) ≤ C := by simpa using h1
    exact ne_top_of_le_ne_top (by simp) hb
  obtain ⟨L,hL,hl⟩ := volume_bound v W xs P ht.ge hr
  exact ⟨hc,strict_of_bounds X v xs hc t hL
    (ENNReal.toReal_pos hp (ne_top_of_le_ne_top ENNReal.one_ne_top hw)) hl
    (fun i => bill v W xs hw t 1 (i+1) le_rfl (by omega) P h ht.le)⟩

end Act
end Serre
end
end

end SerrePositiveModulesAux
