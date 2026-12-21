import Conjectures.Cuts.Refute7e056058e0767656293a7779.P002
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P007

/-! A one-future trial is copied conditionally on the old tuple. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def res₀ (O : Finset I) (y : I) (Q : Prob (I → V)) : ℝ :=
  Q.avg (fun x => Real.log (Q.w x / Fitting.graph Q ∅ (pairs (insert y O)) x))

def res₁ (O : Finset I) (y : I) (Q : Prob (I → V)) : ℝ :=
  Q.avg (fun x => Real.log (Q.w x / Fitting.graph Q (univ.erase y) (arms O y) x))

structure CloneInput (p : ℕ) (A : OptProblem I V) (y : I) (Q : Prob (I → V)) : Prop where
  mem : y ∈ A.future
  size : Fintype.card I + 1 ≤ A.t
  fut : 2 ≤ A.future.card
  t : A.t = Params.t p
  be : A.β = Params.beta p
  gap : A.g = Params.gap p
  eta : A.η = Params.eta p
  rates : ∀ i, 0 < A.α i ∧ A.α i < A.β/2
  same : ∀ j ∈ A.future, A.α j = A.α y
  Lold : ∀ e ∈ pairs A.old, A.L e = Params.oldCap p
  Larm : ∀ i ∈ A.old, ∀ j ∈ A.future, 0 ≤ A.L {i,j} ∧ A.L {i,j} = A.L {i,y}
  oldPrior : ∀ i ∈ A.old, A.π i = Q.marg i
  newPrior : ∀ j ∈ A.future, A.π j = Q.marg y
  dummy : ∀ j ∈ A.future, j ≠ y → ∀ x z, 0 < Q.w x → 0 < Q.w z → x j = z j
  support : ∀ x, 0 < Q.w x → ∃ z, A.hard z ∧ ∀ i ∈ insert y A.old, z i = x i
  swap : interchangeable A
  cap : Q.dom (sc p 420) (Prob.pi Q.marg)
  power : ∀ e ∈ pairs (insert y A.old),
    PairPower Q e (fun i => (A.α i / (A.t : ℝ)^2) / sc p 610) (1 + 1/(10*sc p 175))
  ku : ∀ e ∈ pairs (insert y A.old),
    KU Q.marg (kernel Q) e (1+1/sc p 175) (sc p 600)
  trunc : ∀ e ∈ pairs (insert y A.old),
    Q.avg (fun x => max 0 (Real.log (kernel Q e x) - A.L e)) ≤ 1/sc p 175

structure Cloned {p : ℕ} {A : OptProblem I V} {y : I} {Q : Prob (I → V)}
    (_ : CloneInput p A y Q) (S : OptTrial A) : Prop where
  marg : ∀ j ∈ A.future, ∀ i ∈ A.old, sep S.Q j i = sep Q y i
  cost : A.energy S.Q S.M ≤ res₀ A.old y Q + (A.future.card-1:ℝ) * res₁ A.old y Q +
    A.g * (∑ e ∈ pairs A.old, mutInfo Q e) + (sc p 162)⁻¹

end R3.Transfer

end

/-!
Draw all new coordinates independently given the old coordinates.
All identities below allow zero masses. We use the original probability as
the conditional law on a null fibre.
-/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Clone
open Opt
variable {I V : Type}

def same (O : Finset I) (x z : I → V) := ∀ i ∈ O, x i = z i

lemma same_symm {O : Finset I} {x z : I → V} (h : same O x z) : same O z x :=
  fun i hi => (h i hi).symm

lemma same_trans {O : Finset I} {x z u : I → V} (h : same O x z) (k : same O z u) :
    same O x u := fun i hi => (h i hi).trans (k i hi)

variable [Fintype I] [DecidableEq I] [Fintype V]

def fibre (Q : Prob (I → V)) (O : Finset I) (x : I → V) : Prob (I → V) :=
  if h : 0 < Q.within O x then
    { w := fun z => (if same O z x then Q.w z else 0) / Q.within O x
      nn := fun z => div_nonneg (by split;exact Q.nn _;exact le_rfl) h.le
      total := by
        rw [← sum_div]
        have hq : (∑ z, if same O z x then Q.w z else 0) = Q.within O x := by
          simp only [Prob.within,Prob.mass,Prob.avg,mul_ite,mul_one,mul_zero]
          exact sum_congr rfl fun z _ => by unfold same; congr 1
        rw [hq,div_self h.ne'] }
  else Q

lemma fw {Q : Prob (I → V)} {x : I → V} (O : Finset I) (hx : 0 < Q.w x) (z : I → V) :
    (fibre Q O x).w z = (if same O z x then Q.w z else 0) / Q.within O x := by
  rw [fibre,dite_eq_left (Q.within_pos O hx)]

lemma fibre_dep (Q : Prob (I → V)) (O : Finset I) : Depends O (fibre Q O) := by
  intro x z hxz
  apply prob_ext
  funext w
  have e : same O w x ↔ same O w z :=
    ⟨fun h => same_trans h hxz,fun h => same_trans h (same_symm hxz)⟩
  simp only [fibre,within_dep Q O _ _ hxz]
  split <;> simp [e]

lemma fibre_marginal (Q : Prob (I → V)) (O : Finset I) (z : I → V) :
    Q.avg (fun x => (fibre Q O x).w z) = Q.w z := by
  by_cases hz : 0 < Q.w z
  · have he : Q.avg (fun x => (fibre Q O x).w z)
        = Q.avg (fun x => (if same O x z then 1 else 0) * (Q.w z / Q.within O z)) := by
      apply Q.avg_congr_w
      intro x hx
      rw [fw O hx]
      have h : same O z x ↔ same O x z := ⟨same_symm,same_symm⟩
      by_cases h' : same O x z
      · rw [ite_eq_left (h.mpr h'),ite_eq_left h',one_mul,within_dep Q O _ _ h']
      · rw [ite_eq_right (mt h.mp h'),ite_eq_right h',zero_mul,zero_div]
    rw [he,Prob.avg_mul]
    change Q.within O z * (Q.w z / Q.within O z) = _
    exact mul_div_cancel₀ _ (Q.within_pos O hz).ne'
  · have he : Q.w z = 0 := (Q.nn z).eq_or_lt.resolve_right hz |>.symm
    rw [he,← Q.avg_zero]
    exact Q.avg_congr_w fun x hx => by simp [fw O hx,he]

lemma fibre_avg (Q : Prob (I → V)) (O : Finset I) (f : (I → V) → ℝ) :
    Q.avg (fun x => (fibre Q O x).avg f) = Q.avg f := by
  change Q.avg (fun x => ∑ z, (fibre Q O x).w z * f z) = _
  rw [Q.avg_sum univ (fun z x => (fibre Q O x).w z * f z)]
  simp only [Prob.avg_mul,fibre_marginal]
  rfl

def atom (v : V) : Prob V where
  w z := if z = v then 1 else 0
  nn z := by split <;> norm_num
  total := by simp

def row (Q : Prob (I → V)) (O : Finset I) (y : I) (x : I → V) (i : I) : Prob V :=
  if i ∈ O then atom (x i) else (fibre Q O x).marg y

def repeatLaw (Q : Prob (I → V)) (O : Finset I) (y : I) : Prob (I → V) where
  w z := Q.avg (fun x => (Prob.pi (row Q O y x)).w z)
  nn z := Q.avg_nonneg fun x => (Prob.pi _).nn _
  total := by
    rw [← Prob.avg_sum Q univ (fun z x => (Prob.pi (row Q O y x)).w z)]
    simp only [Prob.total, Prob.avg_one]

lemma repeat_avg (Q : Prob (I → V)) (O : Finset I) (y : I) (f : (I → V) → ℝ) :
    (repeatLaw Q O y).avg f = Q.avg (fun x => (Prob.pi (row Q O y x)).avg f) := by
  simp only [Prob.avg,repeatLaw,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_assoc ..

lemma repeat_w (Q : Prob (I → V)) (O : Finset I) (y : I) (z : I → V) :
    (repeatLaw Q O y).w z =
      Q.within O z * ∏ j ∈ univ \ O, ((fibre Q O z).marg y).w (z j) := by
  change Q.avg _ = Q.avg (fun x => if same O x z then 1 else 0) * _
  rw [← Prob.avg_mul]
  apply Q.avg_congr_w
  intro x _
  change (∏ i, (row Q O y x i).w (z i)) = _
  by_cases h : same O x z
  · rw [ite_eq_left h,one_mul,← prod_sdiff (subset_univ O)]
    have hold : (∏ i ∈ O, (row Q O y x i).w (z i)) = 1 :=
      prod_eq_one fun i hi => by simp [row,hi,atom,h i hi]
    rw [hold,mul_one]
    exact prod_congr rfl fun j hj => by simp only [row,ite_eq_right (mem_sdiff.mp hj).2,
      fibre_dep Q O _ _ h]
  · rw [ite_eq_right h,zero_mul]
    unfold same at h
    push Not at h
    obtain ⟨j,hj,hne⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [row,hj,atom,Ne.symm hne])

lemma repeat_one (Q : Prob (I → V)) (O : Finset I) (y j : I) (hj : j ∉ O)
    {f : (I → V) → ℝ} (hf : Depends (insert j O) f) :
    (repeatLaw Q O y).avg f =
    Q.avg (fun z => f (Function.update z j (z y))) := by
  rw [repeat_avg, ← fibre_avg Q O (fun z => f (Function.update z j (z y)))]
  apply Q.avg_congr_w
  intro x hx
  calc
    _ = (Prob.pi (row Q O y x)).avg (fun z => f (Function.update x j (z j))) := by
      apply Prob.avg_congr_w
      intro z hz
      apply hf
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp
      · rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]
        have hp := pi_pos hz i
        by_contra he
        simp [row,hi,atom,he] at hp
    _ = (row Q O y x j).avg (fun v => f (Function.update x j v)) :=
      Prob.avg_pi_apply _ _ (fun v => f (Function.update x j v))
    _ = _ := by
      rw [row,ite_eq_right hj,Prob.marg,Prob.avg_map]
      apply Prob.avg_congr_w
      intro z hz
      have he : same O z x := by
        by_contra hh
        rw [fw O hx,ite_eq_right hh,zero_div] at hz
        exact (lt_irrefl _ hz)
      apply hf
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hne,Function.update_of_ne hne]
        exact (he i hi).symm

lemma repeat_witness {Q : Prob (I → V)} {O : Finset I} {y j : I} (hj : j ∉ O)
    {x : I → V} (hx : 0 < (repeatLaw Q O y).w x) :
    ∃ z, 0 < Q.w z ∧ same O z x ∧ z y = x j := by
  let S := insert j O
  have hh := (repeatLaw Q O y).within_pos S hx
  unfold Prob.within Prob.mass at hh
  have hd : Depends S (fun w => if ∀ i ∈ S, w i = x i then (1:ℝ) else 0) := by
    intro u v huv
    have he : (∀ i ∈ S, u i = x i) ↔ (∀ i ∈ S, v i = x i) := by
      constructor
      · exact fun h i hi => (huv i hi).symm.trans (h i hi)
      · exact fun h i hi => (huv i hi).trans (h i hi)
    simp only [he]
  have hf : (repeatLaw Q O y).avg (fun w => if ∀ i ∈ S, w i = x i then (1:ℝ) else 0) > 0 :=
    by convert hh using 1; congr 2;funext;congr 1
  rw [repeat_one Q O y j hj hd] at hf
  by_contra h
  push Not at h
  apply not_le.mpr hf
  refine le_trans ?_ Q.avg_zero.le
  apply Q.avg_mono_w
  intro z hz
  split
  next he =>
    have hv := he j (mem_insert_self _ _)
    rw [Function.update_self] at hv
    refine (h z hz ?_ hv).elim
    intro i hi
    have hu := he i (mem_insert_of_mem hi)
    rwa [Function.update_of_ne (show i ≠ j from fun hh => hj (hh ▸ hi))] at hu
  next => norm_num

def link (O : Finset I) (y : I) (i : I) : I := if i ∈ O then i else y

lemma repeat_on (Q : Prob (I → V)) (O : Finset I) (y j : I) (hj : j ∉ O)
    {f : (I → V) → ℝ} (hf : Depends (insert j O) f) :
    (repeatLaw Q O y).avg f = Q.avg (fun x => f (x ∘ link O y)) := by
  rw [repeat_one Q O y j hj hf]
  apply Q.avg_congr_w
  intro x _
  apply hf
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simp [link,hj]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [link,hi,Function.update_of_ne hij]

lemma repeat_mass (Q : Prob (I → V)) (O : Finset I) (y j : I) (hj : j ∉ O)
    (A : (I → V) → Prop) (ha : Depends (insert j O) A) :
    (repeatLaw Q O y).mass A = Q.mass (fun z => A (z ∘ link O y)) := by
  unfold Prob.mass
  apply repeat_on Q O y j hj
  intro x z hxz
  simp only [ha x z hxz]

lemma repeat_marg (Q : Prob (I → V)) (O : Finset I) (y : I) (hy : y ∉ O) :
    (repeatLaw Q O y).marg = Q.marg ∘ link O y := by
  funext i
  apply prob_ext
  funext v
  let j := if i ∈ O then y else i
  have hj : j ∉ O := by unfold j;split <;> assumption
  have hi : i ∈ insert j O := by by_cases h : i ∈ O <;> simp [j,h]
  rw [Function.comp_apply,Prob.marg,Prob.marg,Prob.map_w,Prob.map_w]
  exact repeat_mass Q O y j hj (fun z => z i = v) (fun u w h => by simp only [h i hi])

lemma repeat_within (Q : Prob (I → V)) (O : Finset I) (y j : I) (hj : j ∉ O)
    {e : Finset I} (he : e ⊆ insert j O) (z : I → V) :
    (repeatLaw Q O y).within e (z ∘ link O y) = Q.within (e.image (link O y)) z := by
  let l := link O y
  let A := fun v : I → V => ∀ i ∈ e, v i = (z ∘ l) i
  have hd : Depends (insert j O) A := by
    intro u v huv
    exact propext ⟨fun h i hi => (huv i (he hi)).symm.trans (h i hi),
       fun h i hi => (huv i (he hi)).trans (h i hi)⟩
  have hp (x : I → V) : A (x ∘ l) ↔ ∀ i ∈ e.image l, x i = z i := by
    refine ⟨?_,fun h i hi => h _ (mem_image_of_mem l hi)⟩
    rintro h i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact h a ha
  exact (repeat_mass Q O y j hj A hd).trans (congrArg Q.mass (funext fun x => propext (hp x)))

lemma repeat_kernel (Q : Prob (I → V)) (O : Finset I) (y j : I) (hy : y ∉ O) (hj : j ∉ O)
    {e : Finset I} (he : e ⊆ insert j O) (hinj : Set.InjOn (link O y) e) (z : I → V) :
    kernel (repeatLaw Q O y) e (z ∘ link O y) = kernel Q (e.image (link O y)) z := by
  unfold kernel
  rw [repeat_within Q O y j hj he,repeat_marg Q O y hy,prod_image hinj]
  rfl

lemma repeat_sep (Q : Prob (I → V)) (O : Finset I) (y j i : I) (hj : j ∉ O) (hi : i ∈ O) :
    sep (repeatLaw Q O y) j i = sep Q y i := by
  apply prob_ext
  funext v
  rw [sep,sep,Prob.map_w,Prob.map_w]
  rw [repeat_mass Q O y j hj (fun z => (z j,z i) = v)
    (fun x z h => by simp only [h j (mem_insert_self ..),h i (mem_insert_of_mem hi)])]
  simp only [Function.comp_apply,link,ite_eq_right hj,ite_eq_left hi]


end R3.Transfer.Clone

end

noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Clone
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {A : OptProblem I V} {y j : I} {Q : Prob (I → V)}

lemma not_old (hj : j ∈ A.future) : j ∉ A.old := fun h => (mem_sdiff.mp h).2 hj

lemma is_new {j : I} (hj : j ∉ A.old) : j ∈ A.future :=
  by simpa [OptProblem.old] using hj

lemma edge_cases {e : Finset I} (he : e ∈ A.edges) :
    e ∈ pairs A.old ∨ ∃ i ∈ A.old, ∃ j ∈ A.future, e = {i,j} := by
  obtain ⟨hp,ha⟩ := mem_filter.mp he
  have h2 := (mem_powersetCard.mp hp).2
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
  by_cases hi : i ∈ A.old
  · by_cases hj : j ∈ A.old
    · left
      exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩,h2⟩
    · exact Or.inr ⟨i,hi,j,is_new hj,rfl⟩
  · by_cases hj : j ∈ A.old
    · exact Or.inr ⟨j,hj,i,is_new hi,pair_comm ..⟩
    · exact (hij (card_le_one.mp ha i (mem_inter.mpr ⟨by simp,is_new hi⟩)
        j (mem_inter.mpr ⟨by simp,is_new hj⟩))).elim

lemma edge_cover (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    ∃ j ∈ A.future, e ⊆ insert j A.old := by
  rcases edge_cases he with ho|⟨i,hi,j,hj,rfl⟩
  · exact ⟨y,h.mem,((mem_powersetCard.mp ho).1.trans (subset_insert ..))⟩
  · exact ⟨j,hj,insert_subset_iff.mpr ⟨mem_insert_of_mem hi,singleton_subset_iff.mpr (mem_insert_self ..)⟩⟩

omit [Fintype I] in
lemma link_old {O : Finset I} {i : I} (hi : i ∈ O) (y : I) : link O y i = i := by
  simp [link,hi]

lemma link_new (hj : j ∈ A.future) (y : I) : link A.old y j = y := by
  simp [link,not_old hj]

omit [Fintype I] in
lemma image_old {O e : Finset I} (he : e ⊆ O) (y : I) : e.image (link O y) = e := by
  exact (image_congr (g:=id) (s:=e) (f:=link O y) (fun _ hi => link_old (he hi) y)).trans image_id

lemma link_inj (hy : y ∈ A.future) (hj : j ∈ A.future) {e : Finset I}
    (he : e ⊆ insert j A.old) : Set.InjOn (link A.old y) e := by
  intro i hi k hk h
  obtain rfl|h₁ := mem_insert.mp (he hi)
  · obtain rfl|h₂ := mem_insert.mp (he hk)
    · rfl
    · rw [link_new hj,link_old h₂] at h
      exact (not_old hy (h.symm ▸ h₂)).elim
  · obtain rfl|h₂ := mem_insert.mp (he hk)
    · rw [link_old h₁,link_new hj] at h
      exact (not_old hy (h ▸ h₁)).elim
    · rwa [link_old h₁,link_old h₂] at h

lemma image_edge (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    (e.image (link A.old y)) ∈ pairs (insert y A.old) := by
  obtain ⟨j,hj,hs⟩ := edge_cover h he
  have hd := (mem_powersetCard.mp (mem_filter.mp he).1).2
  refine mem_powersetCard.mpr ⟨?_, (card_image_of_injOn (link_inj h.mem hj hs)).trans hd⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  by_cases hi : i ∈ A.old
  · exact mem_insert.mpr (Or.inr (by rwa [link_old hi]))
  · rw [link_new (is_new hi)]; exact mem_insert_self ..

lemma same_cap (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    A.L e = A.L (e.image (link A.old y)) ∧ 0 ≤ A.L e := by
  rcases edge_cases he with ho|⟨i,hi,j,hj,rfl⟩
  · rw [image_old (mem_powersetCard.mp ho).1, h.Lold e ho]
    exact ⟨rfl,(Params.sc_pos _ _).le⟩
  · rw [image_insert,image_singleton,link_old hi,link_new hj]
    exact ⟨(h.Larm i hi j hj).2,(h.Larm i hi j hj).1⟩

lemma repeat_prior (h : CloneInput p A y Q) : (repeatLaw Q A.old y).marg = A.π := by
  rw [repeat_marg Q A.old y (not_old h.mem)]
  funext i
  by_cases hi : i ∈ A.old
  · rw [Function.comp_apply,link_old hi,h.oldPrior i hi]
  · rw [Function.comp_apply,link_new (is_new hi),h.newPrior _ (is_new hi)]

lemma repeat_hard (h : CloneInput p A y Q) {x : I → V}
    (hx : 0 < (repeatLaw Q A.old y).w x) : A.hard x := by
  apply h.swap
  intro j hj
  obtain ⟨z,hz,ho,hjz⟩ := repeat_witness (not_old hj) hx
  obtain ⟨u,hu,huz⟩ := h.support z hz
  exact ⟨u,y,h.mem,hu,fun i hi => (huz i (mem_insert_of_mem hi)).trans (ho i hi),
    (huz y (mem_insert_self ..)).trans hjz⟩

lemma repeat_mut (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    mutInfo (repeatLaw Q A.old y) e = mutInfo Q (e.image (link A.old y)) := by
  obtain ⟨j,hj,hs⟩ := edge_cover h he
  unfold mutInfo
  refine (repeat_on _ _ _ j (not_old hj)
    (fun x z h' => congrArg Real.log (kernel_dep _ e x z (fun i hi => h' i (hs hi))))).trans ?_
  exact congrArg Q.avg (funext fun z => congrArg Real.log
    (repeat_kernel _ _ _ _ (not_old h.mem) (not_old hj) hs (link_inj h.mem hj hs) z))

lemma cap_bound {B : ℝ} (h : Q.dom B (Prob.pi Q.marg)) (e : Finset I) (x : I → V) :
    kernel Q e x ≤ exp B := by
  let R := Prob.pi Q.marg
  have hle : Q.within e x ≤ exp B * R.within e x := by
    unfold Prob.within Prob.mass Prob.avg
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h z) (by dsimp only;split <;> norm_num)
  have hh : kernel Q e x = Q.within e x / R.within e x := by rw [Prob.within_pi];rfl
  rw [hh]
  rcases (R.mass_nonneg (fun z => ∀ i ∈ e, z i = x i)).eq_or_lt with hz|hz
  · change 0=R.within e x at hz
    rw [← hz,div_zero];exact (exp_pos _).le
  · exact (div_le_iff₀ hz).mpr hle

lemma repeat_relabel [Nonempty V] (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    kernel (repeatLaw Q A.old y) e = relabelFac (link A.old y) (kernel Q) e := by
  obtain ⟨j,hj,hs⟩ := edge_cover h he
  have hinj := link_inj h.mem hj hs
  funext x
  let l := link A.old y
  let z := fillFrom l e x
  exact (kernel_dep _ e x (z ∘ l) (fun i hi => (fillFrom_apply hinj x hi).symm)).trans
    (repeat_kernel _ _ _ _ (not_old h.mem) (not_old hj) hs hinj z)

lemma repeat_cap [Nonempty V] (h : CloneInput p A y Q) :
    BoundedFac (kernel (repeatLaw Q A.old y)) A.edges (sc p 420) := by
  intro e he
  refine ⟨kernel_dep _ _,fun x => ⟨kernel_nn _ _ _,?_⟩⟩
  rw [repeat_relabel h he]
  exact cap_bound h.cap _ _

lemma repeat_ku [Nonempty V] (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    KU A.π (kernel (repeatLaw Q A.old y)) e (1+1/sc p 175) (sc p 600) := by
  obtain ⟨j,hj,hs⟩ := edge_cover h he
  have hπ : A.π = Q.marg ∘ link A.old y :=
    (repeat_prior h).symm.trans (repeat_marg _ _ _ (not_old h.mem))
  intro u hu
  rw [hπ,repeat_relabel h he]
  exact (h.ku _ (image_edge h he)).relabel (link_inj h.mem hj hs) (kernel_dep _ _) u hu

lemma repeat_power (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    PairPower (repeatLaw Q A.old y) e
      (fun i => (A.α i/(A.t:ℝ)^2)/sc p 610) (1+1/(10*sc p 175)) := by
  obtain ⟨j,hj,hs⟩ := edge_cover h he
  have hj' := not_old hj
  let l := link A.old y
  have hα (i : I) : A.α (l i) = A.α i := by
    by_cases hi : i ∈ A.old
    · rw [show l i = i from link_old hi y]
    · rw [show l i = y from link_new (is_new hi) y, h.same i (is_new hi)]
  rintro u v huv hpair C D
  have hu : u ∈ e := by simp [hpair]
  have hv : v ∈ e := by simp [hpair]
  have hie : l u ≠ l v := fun h' => huv (link_inj h.mem hj hs hu hv h')
  have hi : e.image l = {l u,l v} := by rw [hpair,image_insert,image_singleton]
  have hh := h.power _ (image_edge h he) (l u) (l v) hie hi C D
  simp only [hα] at hh
  rw [repeat_mass Q _ _ j hj' (fun z => C (z u) ∧ D (z v))
      (fun x z h' => by simp only [h' u (hs hu),h' v (hs hv)]),
    repeat_marg _ _ _ (not_old h.mem)]
  exact hh

lemma repeat_trunc (h : CloneInput p A y Q) {e : Finset I} (he : e ∈ A.edges) :
    (repeatLaw Q A.old y).avg (fun x =>
      max 0 (log (kernel (repeatLaw Q A.old y) e x)-A.L e)) ≤ 1/sc p 175 := by
  obtain ⟨j,hj,hs⟩ := edge_cover h he
  refine le_trans (le_of_eq ?_) (h.trunc _ (image_edge h he))
  refine (repeat_on _ _ _ j (not_old hj)
    (fun x z h' => congrArg (fun a : ℝ => max 0 (log a - A.L e))
      (kernel_dep _ e x z (fun i hi => h' i (hs hi))))).trans ?_
  apply Q.avg_congr_w
  intro z _
  rw [repeat_kernel _ _ _ _ (not_old h.mem) (not_old hj) hs (link_inj h.mem hj hs) z,
    (same_cap h he).1]

omit [Fintype I] [Fintype V] in
lemma arm_pair {O : Finset I} (hj : j ∉ O) {e : Finset I} (he : e ∈ arms O j) :
    e.card = 2 ∧ j ∈ e ∧ ∀ i ∈ e, i = j ∨ i ∈ O := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hh : i ≠ j := fun h => hj (h ▸ hi)
  refine ⟨by simp [hh],by simp,?_⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|h
  · exact Or.inr hi
  · exact Or.inl (mem_singleton.mp h)

omit [Fintype I] [Fintype V] in
lemma disjoint_arm {O : Finset I} (hj : j ∉ O) :
    Disjoint (pairs O) (arms O j) := by
  rw [disjoint_left]
  exact fun _ hp h => hj ((mem_powersetCard.mp hp).1 (arm_pair hj h).2.1)

omit [Fintype I] [Fintype V] in
lemma insert_pairs {O : Finset I} (hj : j ∉ O) :
    pairs (insert j O) = pairs O ∪ arms O j := by
  ext e
  rw [mem_union]
  constructor
  · intro he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    obtain ⟨i,k,hik,rfl⟩ := card_eq_two.mp hc
    have hi := mem_insert.mp (hs (mem_insert_self i _))
    have hk := mem_insert.mp (hs (mem_insert_of_mem (mem_singleton_self k)))
    rcases hi with h|h
    · subst i
      exact Or.inr (mem_image.mpr ⟨k,hk.resolve_left hik.symm,pair_comm ..⟩)
    · rcases hk with hs'|h'
      · subst k;exact Or.inr (mem_image.mpr ⟨i,h,rfl⟩)
      · exact Or.inl (mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr h'⟩,hc⟩)
  · rintro (h|h)
    · obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨hs.trans (subset_insert ..),hc⟩
    · obtain ⟨hc,_,ho⟩ := arm_pair hj h
      exact mem_powersetCard.mpr ⟨fun i hi => mem_insert.mpr (ho i hi),hc⟩

lemma old_edge {e : Finset I} (he : e ∈ pairs A.old) : e ∈ A.edges := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  apply card_le_one.mpr
  intro i hi
  exact (not_old (mem_inter.mp hi).2 (hs (mem_inter.mp hi).1)).elim

lemma arm_edge (hj : j ∈ A.future) {e : Finset I} (he : e ∈ arms A.old j) :
    e ∈ A.edges := by
  obtain ⟨hc,_,ha⟩ := arm_pair (not_old hj) he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  have only (i : I) (hi : i ∈ e ∩ A.future) : i = j :=
    (ha i (mem_inter.mp hi).1).resolve_right (not_old (mem_inter.mp hi).2)
  exact card_le_one.mpr fun i hi u hu => (only i hi).trans (only u hu).symm

lemma sum_edges (A : OptProblem I V) (f : Finset I → ℝ) :
    (∑ e ∈ A.edges, f e) = (∑ e ∈ pairs A.old, f e) +
      ∑ j ∈ A.future, ∑ e ∈ arms A.old j, f e := by
  have hD : Disjoint (pairs A.old) (A.future.biUnion (arms A.old)) := by
    apply disjoint_left.mpr
    intro e he ha
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp ha
    exact disjoint_left.mp (disjoint_arm (not_old hj)) he hh
  have hp : (A.future : Set I).PairwiseDisjoint (arms A.old) := by
    intro i hi k hk h
    apply disjoint_left.mpr
    intro e he hg
    have hke := (arm_pair (not_old hk) hg).2.1
    exact h ((arm_pair (not_old hi) he).2.2 k hke |>.resolve_right (not_old hk)).symm
  have he : A.edges = pairs A.old ∪ A.future.biUnion (arms A.old) := by
    ext e
    rw [mem_union,mem_biUnion]
    refine ⟨fun h => ?_,?_⟩
    · rcases edge_cases h with h|⟨i,hi,j,hj,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,mem_image.mpr ⟨i,hi,rfl⟩⟩
    · rintro (h|⟨j,hj,hh⟩)
      · exact old_edge h
      · exact arm_edge hj hh
  rw [he,sum_union hD,sum_biUnion hp]

lemma sum_arms (h : CloneInput p A y Q) (hj : j ∈ A.future) :
    (∑ e ∈ arms A.old j, mutInfo (repeatLaw Q A.old y) e) =
      ∑ e ∈ arms A.old y, mutInfo Q e := by
  have hinj (j : I) (hj : j ∈ A.future) :
      Set.InjOn (fun i => ({i,j}:Finset I)) A.old := by
    intro i hi k _ he
    have him : i ∈ ({k,j} : Finset I) := by
      change ({i,j}:Finset I) = {k,j} at he
      rw [← he]; exact mem_insert_self ..
    exact (mem_insert.mp him).resolve_right (fun h' =>
      not_old hj ((mem_singleton.mp h') ▸ hi))
  unfold arms
  rw [sum_image (hinj j hj),sum_image (hinj y h.mem)]
  refine sum_congr rfl fun i hi => ?_
  have hm : ({i,j}:Finset I) ∈ arms A.old j := mem_image.mpr ⟨i,hi,rfl⟩
  rw [repeat_mut h (arm_edge hj hm),image_insert,image_singleton,link_old hi,link_new hj]

lemma mutual_sum (h : CloneInput p A y Q) :
    (∑ e ∈ A.edges, mutInfo (repeatLaw Q A.old y) e) =
    (∑ e ∈ pairs A.old, mutInfo Q e) +
      A.future.card * ∑ e ∈ arms A.old y, mutInfo Q e := by
  rw [sum_edges]
  congr 1
  · exact sum_congr rfl fun e he => by
      rw [repeat_mut h (old_edge he), image_old (mem_powersetCard.mp he).1]
  · rw [sum_congr rfl (fun j hj => sum_arms h hj),sum_const,nsmul_eq_mul]

lemma charged_sum (h : CloneInput p A y Q) :
    let S := repeatLaw Q A.old y
    (∑ e ∈ A.edges, A.c e * mutInfo S e) =
      A.β * (∑ e ∈ A.edges, mutInfo S e) - A.g * (∑ e ∈ pairs A.old, mutInfo Q e) := by
  dsimp only
  rw [sum_edges, sum_edges, mul_add]
  have ho : (∑ e ∈ pairs A.old, A.c e * mutInfo (repeatLaw Q A.old y) e) =
      A.β * (∑ e ∈ pairs A.old, mutInfo (repeatLaw Q A.old y) e) -
        A.g * (∑ e ∈ pairs A.old, mutInfo Q e) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e he => by
      rw [OptProblem.c,ite_eq_left (mem_powersetCard.mp he).1,repeat_mut h (old_edge he),
        image_old (mem_powersetCard.mp he).1,sub_mul]
  rw [ho,sub_add_eq_add_sub]
  congr 1
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hn : ¬ e ⊆ A.old := fun hh => not_old hj (hh (arm_pair (not_old hj) he).2.1)
  rw [OptProblem.c,ite_eq_right hn]


end R3.Transfer.Clone

end

/-!
Conditional independence at a minimizer. Refreshing the new positions
independently given the old tuple leaves all local fields unchanged.
The residual relative entropy must vanish by optimality.
-/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.OptResult
open R3.Transfer.Clone R3.Opt
namespace Independence
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V}

def base (P : Prob (I → V)) (O : Finset I) (x : I → V) (i : I) : Prob V :=
  if i ∈ O then atom (x i) else (fibre P O x).marg i

def refresh (P : Prob (I → V)) (O : Finset I) : Prob (I → V) where
  w z := P.avg (fun x => (Prob.pi (base P O x)).w z)
  nn z := P.avg_nonneg fun x => (Prob.pi _).nn _
  total := by
    rw [← Prob.avg_sum P univ (fun z x => (Prob.pi (base P O x)).w z)]
    simp only [Prob.total, Prob.avg_one]

lemma refresh_avg (P : Prob (I → V)) (O : Finset I) (f : (I → V) → ℝ) :
    (refresh P O).avg f = P.avg (fun x => (Prob.pi (base P O x)).avg f) := by
  simp only [Prob.avg,refresh,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_assoc ..

lemma refresh_w (P : Prob (I → V)) (O : Finset I) (z : I → V) :
    (refresh P O).w z =
      P.within O z * ∏ j ∈ univ \ O, ((fibre P O z).marg j).w (z j) := by
  change P.avg _ = P.avg (fun x => if same O x z then 1 else 0) * _
  rw [← Prob.avg_mul]
  apply P.avg_congr_w
  intro x _
  change (∏ i, (base P O x i).w (z i)) = _
  by_cases h : same O x z
  · rw [ite_eq_left h,one_mul,← prod_sdiff (subset_univ O)]
    have hold : (∏ i ∈ O, (base P O x i).w (z i)) = 1 :=
      prod_eq_one fun i hi => by simp [base,hi,atom,h i hi]
    rw [hold,mul_one]
    exact prod_congr rfl fun j hj => by simp only [base,ite_eq_right (mem_sdiff.mp hj).2,
      fibre_dep P O _ _ h]
  · rw [ite_eq_right h,zero_mul]
    unfold same at h
    push Not at h
    obtain ⟨j,hj,hne⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [base,hj,atom,Ne.symm hne])

lemma refresh_one (P : Prob (I → V)) (O : Finset I) (j : I) (hj : j ∉ O)
    {f : (I → V) → ℝ} (hf : Depends (insert j O) f) :
    (refresh P O).avg f = P.avg f := by
  have hh := repeat_one P O j j hj hf
  simp only [Function.update_eq_self] at hh
  refine Eq.trans ?_ hh
  rw [refresh_avg,repeat_avg]
  apply P.avg_congr_w
  intro x _
  have hσ (σ : I → Prob V) (hold : ∀ i ∈ O, σ i = atom (x i))
      (hj' : σ j = (fibre P O x).marg j) :
      (Prob.pi σ).avg f =
        ((fibre P O x).marg j).avg (fun v => f (Function.update x j v)) := by
    rw [← hj',← Prob.avg_pi_apply σ j]
    apply Prob.avg_congr_w
    intro z hz
    apply hf
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp
    rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]
    have hp := pi_pos hz i
    by_contra he
    simp [hold i hi,atom,he] at hp
  exact (hσ _ (fun i hi => by simp [base,hi]) (by simp [base,hj])).trans
    (hσ _ (fun i hi => by simp [row,hi]) (by simp [row,hj])).symm

def T (Z : OptResult A) := refresh Z.Q A.old

variable (Z : OptResult A)

lemma mem_iff (j : I) : j ∈ A.old ↔ j ∉ A.future := by simp [OptProblem.old]

lemma notOld {j : I} (hj : j ∈ A.future) : j ∉ A.old := fun h => (mem_sdiff.mp h).2 hj

include Z in
lemma first : A.future.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) Z.good.futures)

include Z in
lemma scope_cover {S : Finset I} (hs : A.allowed S) :
    ∃ j ∈ A.future, S ⊆ insert j A.old := by
  by_cases h : (S ∩ A.future).Nonempty
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,(mem_inter.mp hj).2,fun i hi => mem_insert.mpr ?_⟩
    by_cases hn : i ∈ A.future
    · exact Or.inl (card_le_one.mp hs _ (mem_inter.mpr ⟨hi,hn⟩) _ hj)
    · exact Or.inr ((mem_iff i).mpr hn)
  · obtain ⟨j,hj⟩ := first Z
    exact ⟨j,hj,fun i hi => mem_insert_of_mem ((mem_iff i).mpr
      (fun hv => h ⟨i,mem_inter.mpr ⟨hi,hv⟩⟩))⟩

lemma sla {S : Finset I} (hs : S ∈ A.scopes) : A.allowed S := by
  rcases mem_union.mp hs with he|he
  · exact (mem_filter.mp he).2
  · obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact (card_le_card inter_subset_left).trans (card_singleton _).le

lemma one {S : Finset I} (hs : A.allowed S) {f : (I → V) → ℝ} (hf : Depends S f) :
    (T Z).avg f = Z.Q.avg f := by
  obtain ⟨j,hj,hsub⟩ := scope_cover Z hs
  exact refresh_one _ _ j (notOld hj) (fun x y h => hf x y fun i hi => h i (hsub hi))

lemma lone (i : I) : A.allowed {i} := by
  exact (card_le_card inter_subset_left).trans (card_singleton _).le

lemma old_ok : A.allowed A.old := by
  exact card_le_one.mpr fun x hx => (notOld (mem_inter.mp hx).2 (mem_inter.mp hx).1).elim

lemma room {j : I} (_hj : j ∈ A.future) : A.allowed (insert j A.old) := by
  have hh (i : I) (h : i ∈ insert j A.old ∩ A.future) : i = j :=
    (mem_insert.mp (mem_inter.mp h).1).resolve_right (notOld (mem_inter.mp h).2)
  exact card_le_one.mpr fun i hi k hk => (hh i hi).trans (hh k hk).symm

lemma witness {S : Finset I} (hs : A.allowed S) {x : I → V} (hx : 0 < (T Z).w x) :
    ∃ z, 0 < Z.Q.w z ∧ same S z x := by
  have hp := (T Z).within_pos S hx
  have eq : (T Z).within S x = Z.Q.within S x := by
    unfold Prob.within Prob.mass
    apply one Z hs
    intro u v huv
    have he : (∀ i ∈ S, u i = x i) ↔ ∀ i ∈ S, v i = x i :=
      ⟨fun h i hi => (huv i hi).symm.trans (h i hi),
       fun h i hi => (huv i hi).trans (h i hi)⟩
    simp only [he];congr 1
  rw [eq,Prob.within,Prob.mass_eq_sum] at hp
  by_contra hn
  exact not_le.mpr hp (sum_nonpos fun z hz => le_of_not_gt fun h =>
    hn ⟨z,h,(mem_filter.mp hz).2⟩)

lemma marginals : (T Z).marg = Z.Q.marg := by
  funext i
  apply prob_ext
  funext v
  rw [Prob.marg,Prob.marg,Prob.map_w,Prob.map_w]
  exact one Z (lone i) (fun u z h => by simp only [h i (mem_singleton_self ..)])

lemma on_scope {S : Finset I} (hs : A.allowed S) : (T Z).res S = Z.Q.res S := by
  apply prob_ext
  funext z
  rw [Prob.res,Prob.res,Prob.map_w,Prob.map_w]
  apply one Z hs
  intro u v huv
  have he : (fun i : S => u i) = fun i : S => v i := funext fun i => huv i i.property
  simp only [he];congr 1

lemma law_ac : (T Z).ac A.prior := by
  have h := Opt.ac_pi_marg (T Z)
  rw [marginals] at h
  exact ac_trans h (pi_ac (ac_marg Z.ac))

lemma replicated : ∀ x, 0 < (T Z).w x → A.hard x := by
  intro x hx
  refine Z.good.paste x (fun i hi => ?_)
  obtain ⟨z,hz,he⟩ := witness Z (room hi) hx
  exact ⟨z,Z.hard z hz,he⟩

lemma field_positive {f : (I → V) → ℝ} {S : Finset I} (hs : A.allowed S)
    (hf : Depends S f) (hh : ∀ x, 0 < Z.Q.w x → 0 < f x) :
    ∀ x, 0 < (T Z).w x → 0 < f x := by
  intro x hx
  obtain ⟨z,hz,he⟩ := witness Z hs hx
  exact (hh z hz).trans_eq (hf z x he)

def test : OptTrial A where
  Q := T Z
  M := Z.M
  ac := law_ac Z
  hard := replicated Z
  price := Z.price
  pos x hx e he := field_positive Z (mem_filter.mp he).2 (Z.price e he).1
    (fun u hu => Z.pos u hu e he) x hx

lemma fit_ge : A.G₀ Z.Q ≤ A.G₀ (T Z) := by
  have ht : A.admissible (T Z) Z.H := by
    refine ⟨Z.adm.1,Z.adm.2.1,fun x hx S hs => ?_⟩
    exact field_positive Z (sla hs) (Z.adm.1 S hs).1
      (fun u hu => Z.adm.2.2 u hu S hs) x hx
  apply le_trans _ (OptProblem.score_le_G₀ Z.good (law_ac Z) ht)
  rw [Z.best]
  apply le_of_eq
  unfold OptProblem.score OptProblem.logH
  rw [Z.Q.avg_sum A.scopes (fun S x => log (Z.H S x)),
    (T Z).avg_sum A.scopes (fun S x => log (Z.H S x))]
  congr 1
  exact sum_congr rfl fun S hs =>
    (one Z (sla hs) (fun x u h => congrArg log ((Z.adm.1 S hs).1 x u h))).symm

lemma charge_eq : (T Z).avg (A.charge Z.M) = Z.Q.avg (A.charge Z.M) := by
  unfold OptProblem.charge
  rw [Z.Q.avg_sum A.edges (fun e x => A.c e * log (Z.M e x)),
    (T Z).avg_sum A.edges (fun e x => A.c e * log (Z.M e x))]
  apply sum_congr rfl
  intro e he
  exact one Z (mem_filter.mp he).2
    (fun x z hh => congrArg (fun a => A.c e * log a) ((Z.price e he).1 x z hh))

lemma pen_eq : A.penalty (T Z) = A.penalty Z.Q := by
  unfold OptProblem.penalty
  congr 1
  apply sum_congr rfl
  intro e he
  rw [tv,on_scope Z (mem_filter.mp (Z.good.target_sub he)).2]
  rfl

lemma prior_D : A.D₀ Z.Q ≤ A.D₀ (T Z) := by
  have h := Z.optimal (test Z)
  change A.energy Z.Q Z.M + A.penalty Z.Q ≤ A.energy (T Z) Z.M + A.penalty (T Z) at h
  unfold OptProblem.energy OptProblem.valueAt at h
  rw [pen_eq Z,charge_eq Z,marginals Z] at h
  have hβ : 0 ≤ 1-A.β := by linarith [Z.good.beta.2]
  linarith only [h,mul_le_mul_of_nonneg_left (fit_ge Z) hβ]

lemma marg_old {x : I → V} (hx : 0 < Z.Q.within A.old x) (j : I) :
    ((fibre Z.Q A.old x).marg j).w (x j) =
      Z.Q.within (insert j A.old) x / Z.Q.within A.old x := by
  rw [Prob.marg,Prob.map_w,Prob.mass_eq_sum]
  rw [show Z.Q.within (insert j A.old) x =
      ∑ z, Z.Q.w z * (if ∀ i ∈ insert j A.old, z i = x i then (1:ℝ) else 0) by
        unfold Prob.within Prob.mass Prob.avg;apply sum_congr rfl;intro z _;dsimp only;congr 2]
  rw [sum_div,sum_filter]
  apply sum_congr rfl
  intro z _
  rw [fibre,dite_eq_left hx]
  have ht : (∀ i ∈ insert j A.old, z i = x i) ↔ z j = x j ∧ same A.old z x := by
    simp only [same,forall_mem_insert]
  simp only [ht]
  by_cases h : z j = x j <;> by_cases h₁ : same A.old z x <;> simp [h,h₁]

lemma full_w (x : I → V) :
    (T Z).w x = Z.Q.within A.old x * ∏ j ∈ A.future, Z.cond j x (x j) := by
  rw [T,refresh_w,show univ \ A.old = A.future by simp [OptProblem.old]]
  rcases (Z.Q.mass_nonneg (fun u => ∀ i ∈ A.old, u i = x i)).eq_or_lt with hz|hz
  · change 0 = Z.Q.within A.old x at hz
    rw [← hz,zero_mul,zero_mul]
  · apply congrArg (Z.Q.within A.old x * ·)
    exact prod_congr rfl fun j _ => by rw [marg_old Z hz,cond,Function.update_eq_self]

lemma full_ac : Z.Q.ac (T Z) := by
  apply ac_iff.mpr
  intro x hx
  rw [full_w]
  refine mul_pos (Z.Q.within_pos _ hx) (prod_pos fun j _ => ?_)
  rw [cond,Function.update_eq_self]
  exact div_pos (Z.Q.within_pos _ hx) (Z.Q.within_pos _ hx)

lemma wt_pos {x : I → V} (hx : 0 < (T Z).w x) :
    0 < Z.Q.within A.old x ∧ ∀ j ∈ A.future, 0 < Z.cond j x (x j) := by
  have hn (j) : 0 ≤ Z.cond j x (x j) := div_nonneg (Z.Q.mass_nonneg _) (Z.Q.mass_nonneg _)
  rw [full_w] at hx
  refine ⟨pos_of_mul_pos_left hx (prod_nonneg fun i _ => hn i),?_⟩
  intro j hj
  by_contra! hh
  rw [prod_eq_zero hj (hh.antisymm (hn j)),mul_zero] at hx
  exact lt_irrefl _ hx

def logPart (x : I → V) :=
  log (Z.Q.within A.old x) + (∑ j ∈ A.future, log (Z.cond j x (x j))) -
    ∑ i, log ((A.π i).w (x i))

lemma log_eq {x : I → V} (hx : 0 < (T Z).w x) :
    log ((T Z).w x / A.prior.w x) = logPart Z x := by
  have hm := Prob.ac_pos (law_ac Z) hx
  obtain ⟨ho,hj⟩ := wt_pos Z hx
  rw [log_div hx.ne' hm.ne',full_w,log_mul ho.ne' (prod_pos hj).ne',
    log_prod (fun j hh => (hj j hh).ne')]
  have hh (i : I) : 0 < (A.π i).w (x i) := pi_pos hm i
  unfold logPart
  rw [show A.prior.w x = ∏ i, (A.π i).w (x i) from rfl,log_prod (fun i _ => (hh i).ne')]

lemma avg_log : (T Z).avg (logPart Z) = Z.Q.avg (logPart Z) := by
  have ha : (T Z).avg (fun x => log (Z.Q.within A.old x)) =
      Z.Q.avg (fun x => log (Z.Q.within A.old x)) :=
    one Z old_ok (fun u v h => congrArg log (within_dep _ _ _ _ h))
  have hb (j : I) (hj : j ∈ A.future) :
      (T Z).avg (fun x => log (Z.cond j x (x j))) =
        Z.Q.avg (fun x => log (Z.cond j x (x j))) := by
    apply one Z (room hj)
    intro u v huv
    have he := within_dep Z.Q _ u v huv
    have ho := within_dep Z.Q A.old u v fun i hi => huv i (mem_insert_of_mem hi)
    simp only [cond,Function.update_eq_self,he,ho]
  have hc (i : I) :
      (T Z).avg (fun x => log ((A.π i).w (x i))) =
        Z.Q.avg (fun x => log ((A.π i).w (x i))) :=
    one Z (lone i) (fun x z hh => by simp only [hh i (mem_singleton_self ..)])
  let f (j : I) (x : I → V) := log (Z.cond j x (x j))
  let g (i : I) (x : I → V) := log ((A.π i).w (x i))
  unfold logPart
  rw [Prob.avg_sub,Prob.avg_sub,Prob.avg_add,Prob.avg_add,ha,
    (T Z).avg_sum A.future f,Z.Q.avg_sum A.future f,(T Z).avg_sum univ g,Z.Q.avg_sum univ g]
  exact congrArg₂ (· - ·) (congrArg (_ + ·) (sum_congr rfl hb)) (sum_congr rfl fun i _ => hc i)

lemma kl_eq : KL Z.Q (T Z) = A.D₀ Z.Q - A.D₀ (T Z) := by
  have hh : A.D₀ (T Z) = Z.Q.avg (logPart Z) :=
    ((T Z).avg_congr_w fun _ hx => log_eq Z hx).trans (avg_log Z)
  rw [hh,OptProblem.D₀,KL,KL,← Prob.avg_sub]
  apply Z.Q.avg_congr_w
  intro x hx
  have ht := Prob.ac_pos (full_ac Z) hx
  have hp := Prob.ac_pos Z.ac hx
  rw [← log_eq Z ht,log_div hx.ne' ht.ne',log_div hx.ne' hp.ne',log_div ht.ne' hp.ne']
  ring

lemma eq_full : Z.Q = T Z := by
  have h := pinsker (full_ac Z)
  rw [kl_eq] at h
  have hh : (∑ x, |Z.Q.w x - (T Z).w x|) = 0 := by
    nlinarith only [h,prior_D Z]
  apply prob_ext
  funext x
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hh x (mem_univ x)))

end Independence
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem conditional {A : OptProblem I V} (Z : OptResult A) (x : I → V) :
    Z.Q.w x = Z.Q.within A.old x * ∏ y ∈ A.future, Z.cond y x (x y) :=
  (congrArg (fun P : Prob (I → V) => P.w x) (Independence.eq_full Z)).trans
    (Independence.full_w Z x)

end R3.OptResult

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V}

def armMass (Z : OptResult A) (y : I) (U : (I → V) → Prop) : ℝ :=
  Z.Q.avg fun z => (Z.ν y).avg fun v =>
    if U (Function.update z y v) then mulF Z.K (arms A.old y) (Function.update z y v) else 0

def graphMass (Z : OptResult A) (y : I) (U : (I → V) → Prop) : ℝ :=
  (Prob.pi Z.ν).avg fun z => if U z then kg Z.K (insert y A.old) z else 0

def omitted (Z : OptResult A) (y i : I) (x : I → V) : ℝ :=
  (Z.ν y).avg fun v => mulF Z.K (arms (A.old.erase i) y) (Function.update x y v)

/-- Only the upper excess of each reference law is required. -/
structure Side (p : ℕ) (Z : OptResult A) (y : I) : Prop where
  total₀ : graphMass Z y (fun _ => True) ≤ 1 + (sc p 162)⁻¹
  total₁ : armMass Z y (fun _ => True) ≤ 1 + (sc p 162)⁻¹
  upper₀ : ∀ i ∈ A.old, ∀ U : (I → V) → Prop, Depends {i,y} U →
    graphMass Z y U ≤ Z.Q.mass U + (sc p 168)⁻¹
  upper₁ : ∀ i ∈ A.old, ∀ U : (I → V) → Prop, Depends {i,y} U →
    armMass Z y U ≤ Z.Q.mass U + (sc p 168)⁻¹
  fail : ∀ i ∈ A.old, Z.Q.mass (fun x => ¬ basic p Z y i x) ≤ (sc p 146)⁻¹
  drop : ∀ i ∈ A.old, Z.Q.mass (fun x => 2 < omitted Z y i x) ≤ (sc p 166)⁻¹

end R3.Transfer

end

/-! Selecting one future jointly for all the outgoing arms (§7.2). -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {p k : ℕ} {A : OptProblem I V}

lemma Pre.scaled {Z : OptResult A} (h : Pre p k Z) : OptScaled p k Z :=
  ⟨h.sz,h.be,h.gap,h.eta,h.ref,by rw [h.ord]; exact (inv_nonneg.mpr (Params.sc_pos _ _).le),
    h.rates.lo,h.rates.hi,h.old,h.arm,h.cost⟩

lemma nu_pos (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) (i : I) :
    0 < (Z.ν i).w (x i) := by
  have hr := Z.good.refresh_rate
  have hm := hx.trans_le (Z.Q.marg_ge i x)
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hm)
    (mul_nonneg hr.1.le ((A.π i).nn _))

lemma K_pos (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) (e : Finset I) :
    0 < Z.K e x := by
  unfold OptResult.K
  split
  next he =>
    have hr : 0 < Z.Qtilde.within e x := by
      linarith only [Z.Q.within_pos e hx, Z.smooth_le e he x]
    apply div_pos hr
    exact prod_pos fun i _ => by rw [Z.Qtilde_marg]; exact nu_pos Z hx i
  exact zero_lt_one

lemma graph_pos (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) (S : Finset I) :
    0 < Z.Γ S x :=
  mul_pos (prod_pos fun i _ => nu_pos Z hx i) (prod_pos fun e _ => K_pos Z hx e)

lemma arm_pos (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) (y : I) :
    0 < mulF Z.K (arms A.old y) x := prod_pos fun e _ => K_pos Z hx e

lemma arm_graph (Z : OptResult A) {y : I} (hy : y ∈ A.future) (x : I → V) :
    Z.Γ (insert y A.old) x =
      Z.Γ A.old x * ((Z.ν y).w (x y) * mulF Z.K (arms A.old y) x) := by
  have ho := Clone.not_old hy
  unfold OptResult.Γ kg mulF
  rw [prod_insert ho, Clone.insert_pairs ho, prod_union (Clone.disjoint_arm ho)]
  ring

lemma score_decompose (Z : OptResult A) {y : I} (hy : y ∈ A.future)
    {x : I → V} (hx : 0 < Z.Q.w x) :
    raw₀ Z y x = Real.log (Z.Q.within A.old x / Z.Γ A.old x) + raw₁ Z y x := by
  have ha := Z.Q.within_pos (insert y A.old) hx
  have hb := Z.Q.within_pos A.old hx
  have hc := graph_pos Z hx A.old
  have hd := nu_pos Z hx y
  have he := arm_pos Z hx y
  rw [raw₀,raw₁,arm_graph Z hy, Real.log_div ha.ne' (by positivity),
    Real.log_div hb.ne' hc.ne', Real.log_div ha.ne' (by positivity)]
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul hd.ne' he.ne',
    Real.log_mul (by positivity) he.ne', Real.log_mul hb.ne' hd.ne']
  ring

lemma full_graph_log (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) :
    Real.log (Z.Γ univ x) = Real.log (Z.Γ A.old x) +
      ∑ y ∈ A.future, Real.log ((Z.ν y).w (x y) * mulF Z.K (arms A.old y) x) := by
  have hg (S : Finset I) : Real.log (Z.Γ S x) =
      (∑ i ∈ S, Real.log ((Z.ν i).w (x i))) +
      ∑ e ∈ pairs S, Real.log (Z.K e x) := by
    rw [OptResult.Γ, Real.log_mul (prod_pos fun i _ => nu_pos Z hx i).ne'
      (show kg Z.K S x ≠ 0 from (prod_pos fun e _ => K_pos Z hx e).ne')]
    unfold kg mulF
    rw [Real.log_prod (fun i _ => (nu_pos Z hx i).ne'),
      Real.log_prod (fun e _ => (K_pos Z hx e).ne')]
  have hm (y : I) : Real.log ((Z.ν y).w (x y) * mulF Z.K (arms A.old y) x) =
      Real.log ((Z.ν y).w (x y)) + ∑ e ∈ arms A.old y, Real.log (Z.K e x) := by
    rw [Real.log_mul (nu_pos Z hx y).ne' (arm_pos Z hx y).ne',mulF,
      Real.log_prod (fun e _ => (K_pos Z hx e).ne')]
  have hsum : (∑ e ∈ pairs univ, Real.log (Z.K e x)) =
      ∑ e ∈ A.edges, Real.log (Z.K e x) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro e _ hn
    change e ∉ A.edges at hn
    rw [OptResult.K,ite_eq_right hn,Real.log_one]
  rw [hg,hg,hsum,Clone.sum_edges]
  simp_rw [hm]
  rw [sum_add_distrib (s := A.future), ← sum_sdiff (subset_univ A.future)]
  unfold OptProblem.old
  ring

lemma cond_pos (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) (y : I) :
    0 < Z.cond y x (x y) := by
  rw [OptResult.cond,Function.update_eq_self]
  exact div_pos (Z.Q.within_pos _ hx) (Z.Q.within_pos _ hx)

lemma full_ratio_log (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) :
    Real.log (Z.Q.w x / Z.Γ univ x) =
      Real.log (Z.Q.within A.old x / Z.Γ A.old x) + ∑ y ∈ A.future, raw₁ Z y x := by
  have ha := Z.Q.within_pos A.old hx
  have hb := graph_pos Z hx A.old
  have hr (y : I) : raw₁ Z y x =
      Real.log (Z.cond y x (x y)) -
      Real.log ((Z.ν y).w (x y) * mulF Z.K (arms A.old y) x) := by
    have h1 := nu_pos Z hx y
    have h2 := arm_pos Z hx y
    have h3 := Z.Q.within_pos (insert y A.old) hx
    rw [raw₁, OptResult.cond, Function.update_eq_self, Real.log_div h3.ne' (by positivity),
      Real.log_div h3.ne' ha.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_mul (by positivity) h2.ne', Real.log_mul ha.ne' h1.ne']
    ring
  rw [Real.log_div hx.ne' (graph_pos Z hx univ).ne', full_graph_log Z hx,
    Real.log_div ha.ne' hb.ne', Z.conditional,
    Real.log_mul ha.ne' (prod_pos fun i _ => cond_pos Z hx i).ne',
    Real.log_prod (fun i _ => (cond_pos Z hx i).ne')]
  simp_rw [hr]
  rw [sum_sub_distrib]
  ring

lemma all_scores (Z : OptResult A) {x : I → V} (hx : 0 < Z.Q.w x) :
    (∑ y ∈ A.future, J Z y x) =
      (A.future.card : ℝ) * (Real.log (Z.Q.w x / A.prior.w x) -
      Real.log (Z.Γ univ x / A.prior.w x) + A.g * oldLogs Z x) := by
  have hq := Opt.ac_iff.mp Z.ac _ hx
  have hsum : (∑ y ∈ A.future, J Z y x) =
      ∑ y ∈ A.future, (Real.log (Z.Q.within A.old x / Z.Γ A.old x) +
        (A.future.card : ℝ) * raw₁ Z y x + A.g * oldLogs Z x) := by
    apply sum_congr rfl
    intro y hy
    rw [J, score, score_decompose Z hy hx]
    ring
  rw [hsum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, Real.log_div hx.ne' hq.ne',
      Real.log_div (graph_pos Z hx univ).ne' hq.ne', sub_sub_sub_cancel_right,
      ← Real.log_div hx.ne' (graph_pos Z hx univ).ne', full_ratio_log Z hx]
  ring

end R3.Transfer

end

/-! The two comparison laws in §7.2 of Hexagon 2612.02598v2.
The upper estimate alone suffices. For the law with a fixed old sample
we first test any exceptional set of old coordinates, then use the
optimality bound to change its probability measure. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V} {Z : OptResult A} {p k : ℕ} {i y : I}
  {E D : Finset (Finset I)} {O R : Finset I} {U : (I → V) → Prop}

private def eps (p : ℕ) := (sc p 169)⁻¹
private def large (p : ℕ) := sc p 401

private lemma room (s : OptScale.Space p) {a b : ℕ} (ha : 3 ≤ a) (hb : a < b) :
    100 * sc p a ^ 3 ≤ sc p b := by
  have h₀ := sc_pos p a
  have h₁ : 4 ≤ p := by have := s.big; omega
  calc
    _ ≤ sc p a * sc p a ^ 3 := mul_le_mul_of_nonneg_right (s.hi ha) (by positivity)
    _ = sc p a ^ 4 := by ring
    _ ≤ _ := sc_pow_le s.hp hb h₁

private lemma gap_inv (s : OptScale.Space p) {a b : ℕ} (ha : 3 ≤ a) (hb : a < b) :
    100 * (sc p b)⁻¹ ≤ (sc p a)⁻¹ := by
  have h₀ := sc_pos p a
  have h₁ := sc_pos p b
  field_simp
  have h : sc p a ≤ sc p a ^ 3 := by
    simpa using pow_le_pow_right₀ (sc_one p a) (show 1 ≤ 3 by decide)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100)).trans (room s ha hb)

private lemma eps_bounds (s : OptScale.Space p) : 0 < eps p ∧ eps p ≤ 1/100 :=
  s.small_inv (by decide : 3 ≤ 169)

private lemma exp_room (s : OptScale.Space p) : exp (-large p) ≤ eps p := by
  rw [exp_neg,eps]
  exact inv_anti₀ (sc_pos p 169) ((sc_mono s.hp (by decide : 169 ≤ 401)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

private lemma edge_count (h : Pre p k Z) (he : E ⊆ A.edges) :
    (E.card:ℝ) ≤ sc p 3 ^ 2 := by
  have hc := Opt.edge_card A Z.good
  rw [h.sz,t_cast] at hc
  exact le_trans (by exact_mod_cast card_le_card he) hc

private lemma cap_cost (s : OptScale.Space p) (h : Pre p k Z) (he : E ⊆ A.edges) :
    (E.card:ℝ) * cap p ≤ large p := by
  have h₀ : 3 ≤ p := by have := s.big; omega
  have h₁ := (edge_count h he).trans
    (pow_le_pow_left₀ (sc_pos _ _).le (sc_mono s.hp (by decide : 3 ≤ 400)) 2)
  exact (mul_le_mul_of_nonneg_right h₁ (sc_pos p 400).le).trans
    (by rw [←pow_succ]; exact sc_pow_le s.hp (by decide : 400 < 401) h₀)

private lemma multiplier (s : OptScale.Space p) {d : ℕ} (hd : (d:ℝ) ≤ sc p 3 ^ 2) :
    (1+(sc p 170)⁻¹)^d ≤ 1+eps p := by
  have hδ := (s.small_inv (by decide : 3 ≤ 170)).1
  have ht := sc_pos p 169
  have ht' := sc_pos p 170
  have h₁ := hd.trans (pow_le_pow_left₀ (sc_pos _ _).le
    (sc_mono s.hp (by decide : 3 ≤ 169)) 2)
  have h₂ : 2*((d:ℝ)*(sc p 170)⁻¹) ≤ eps p := by
    unfold eps
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₁ ht.le,
      room s (by decide : 3 ≤ 169) (by decide : 169 < 170),pow_nonneg ht.le 3]
  have h₃ : 0 ≤ (d:ℝ)*(sc p 170)⁻¹ := by positivity
  have h₄ : (d:ℝ)*(sc p 170)⁻¹ ≤ 1 := by linarith only [h₂,(eps_bounds s).2]
  calc
    _ ≤ exp ((sc p 170)⁻¹)^d :=
      pow_le_pow_left₀ (by positivity) ((add_comm ..).le.trans (add_one_le_exp _)) _
    _ = exp ((d:ℝ)*(sc p 170)⁻¹) := (exp_nat_mul ..).symm
    _ ≤ _ := by
      have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
        (show |(d:ℝ)*(sc p 170)⁻¹| ≤ 1 by rw [abs_of_nonneg h₃];exact h₄))).2
      nlinarith only [he,h₂,h₃,h₄]

private lemma sharp_cost (s : OptScale.Space p) (h : Pre p k Z) (he : E ⊆ A.edges)
    {d : ℕ} (hd : d ≤ E.card) :
    (1+(sc p 170)⁻¹)^d * ((d:ℝ)*exp (E.card*cap p-sharp p)) ≤
      exp (-15*large p) := by
  have hc := cap_cost s h he
  have hX : 100 ≤ large p := s.hi (by decide : 3 ≤ 401)
  have h₀ : (E.card:ℝ) ≤ large p :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (sc_one p 400)).trans hc
  have hd' : (d:ℝ) ≤ E.card := by exact_mod_cast hd
  have hl := (multiplier s (hd'.trans (edge_count h he))).trans
    (show 1+eps p ≤ exp (large p) by linarith only [(eps_bounds s).2,hX,add_one_le_exp (large p)])
  have hd'' : (d:ℝ) ≤ exp (large p) :=
    (hd'.trans h₀).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hsharp : 20*large p ≤ sharp p := by
    have h₁ : large p ≤ large p ^ 3 := by
      simpa [large] using pow_le_pow_right₀ (sc_one p 401) (by decide : 1 ≤ 3)
    change 20*sc p 401 ≤ sc p 710
    unfold large at h₁ hX
    linarith only [h₁,hX,room s (by decide : 3 ≤ 401) (by decide : 401 < 710)]
  apply (mul_le_mul hl (mul_le_mul_of_nonneg_right hd'' (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [hc,hX,hsharp]

private lemma prod_bounds (s : OptScale.Space p) (h : Pre p k Z)
    (b : OptEstimates p k Z) (he : E ⊆ A.edges) (x : I → V) :
    0 ≤ mulF Z.K E x ∧ mulF Z.K E x ≤ exp (large p) := by
  have hn : ∀ e ∈ E, 0 ≤ Z.K e x := fun e ht => ((b.bounded _ (he ht)).2 _).1
  refine ⟨prod_nonneg hn,?_⟩
  calc
    _ ≤ ∏ _e ∈ E, exp (cap p) := prod_le_prod₀ hn fun e ht => ((b.bounded _ (he ht)).2 _).2
    _ = exp ((E.card:ℝ)*cap p) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (cap_cost s h he)

private lemma upper_mass (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z)
    (hm : (Prob.pi Z.ν).mass U ≤ exp (-14*large p)) :
    Z.Q.mass U ≤ exp (-4*large p) := by
  have hX : 100 ≤ large p := s.hi (by decide : 3 ≤ 401)
  have hcap : sc p 400 ≤ large p := sc_mono s.hp (by decide : 400 ≤ 401)
  have hv : 1+optPrec p A ≤ exp (large p) := by
    have ha := (s.to_budget hk h.scaled).prec_small.2
    linarith only [ha,hX,add_one_le_exp (large p)]
  have hW : Z.W.mass U ≤ exp (-10*large p) := by
    let w := fun x => if U x then (1:ℝ) else 0
    have hw : Mask w := by intro x;unfold w;split <;> simp
    have hu := b.upperMask w hw
    have h₁ : (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * w x) ≤
        exp (large p) * exp (-14*large p) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
      unfold Prob.mass
      rw [←Prob.avg_const_mul]
      exact Prob.avg_mono _ fun x => mul_le_mul_of_nonneg_right
        (prod_bounds s h b (Subset.refl _) x).2 (hw x).1
    have hv₀ : 0 ≤ 1+optPrec p A := by
      linarith only [(s.to_budget hk h.scaled).prec_small.1]
    have hz := (mul_le_mul_of_nonneg_left h₁ hv₀).trans
      (mul_le_mul_of_nonneg_right hv (by positivity))
    rw [←exp_add,←exp_add] at hz
    have hs : 20*large p ≤ sc p 720 := by
      have hh : large p ≤ large p ^ 3 := by
        simpa [large] using pow_le_pow_right₀ (sc_one p 401) (by decide : 1 ≤ 3)
      unfold large at *
      linarith only [hh,hX,room s (by decide : 3 ≤ 401) (by decide : 401 < 720)]
    have h₂ := add_le_add (hz.trans (show _ ≤ exp (-11*large p) from
      exp_le_exp.mpr (by linarith only [hX]))) (show exp (-(sc p 720)) ≤ exp (-11*large p)
        from exp_le_exp.mpr (by linarith only [hX,hs]))
    apply hu.trans (h₂.trans _)
    rw [←two_mul,show -10*large p = large p + -11*large p by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (large p),hX])
      (exp_pos _).le
  have hβ : 0 ≤ 1-A.β := by linarith only [Z.good.beta.2]
  apply (Z.event_upper h.scaled (s.to_budget hk h.scaled) U).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Z.W.mass_nonneg _) hW hβ)
    (exp_pos _).le).trans
  rw [←Real.exp_mul,←exp_add,exp_le_exp]
  nlinarith only [hcap,hX,Z.good.beta.2]

private lemma precise_test (h : Pre p k Z) (b : OptEstimates p k Z)
    (j : I) (e : Finset I) (he : e ∈ A.edges) :
    KU Z.ν Z.K e (1+(sc p 170)⁻¹) (sharp p) := by
  have hv : (Z.ν j).dom 0 (Z.ν j) := by intro x;simp
  have hx := b.shiftKU j 0 le_rfl (by rw [mul_zero];positivity) _ hv e he
  rw [Function.update_eq_self,optPrec,ite_eq_left h.ord] at hx
  exact hx

private def cut (Z : OptResult A) (O : Finset I) (E : Finset (Finset I))
    (U : (I → V) → Prop) (x : I → V) : ℝ :=
  (Prob.pi Z.ν).avg (fun z => if U (splice O x z) then mulF Z.K E (splice O x z) else 0)

private lemma cut_dep (Z : OptResult A) (O : Finset I) (E : Finset (Finset I))
    (U : (I → V) → Prop) : Depends O (cut Z O E U) := by
  intro x y hxy
  have hh (z : I → V) : splice O x z = splice O y z := by
    funext i
    by_cases hi : i ∈ O
    · simp [splice,hi,hxy i hi]
    simp [splice,hi]
  simp only [cut,hh]

private lemma cut_bounds (s : OptScale.Space p) (h : Pre p k Z)
    (b : OptEstimates p k Z) (he : E ⊆ A.edges) (x : I → V) :
    0 ≤ cut Z O E U x ∧ cut Z O E U x ≤ exp (large p) := by
  constructor
  · apply Prob.avg_nonneg
    intro z
    split
    · exact (prod_bounds s h b he _).1
    exact le_rfl
  apply Prob.avg_le
  intro z
  split
  · exact (prod_bounds s h b he _).2
  exact (exp_pos _).le

private def tag {X : Type} (U : X → Prop) (x : X) : ℝ := if U x then 1 else 0

private lemma tag_mask {X : Type} (U : X → Prop) : Mask (tag U) := by
  intro x
  unfold tag
  split <;> simp

omit [Fintype I] [DecidableEq I] [Fintype V] in
private lemma tag_dep (hU : Depends R U) : Depends R (tag U) := by
  intro x z hxz
  simp only [tag,hU _ _ hxz]

private lemma cut_mask {B : (I → V) → Prop} (hB : Depends O B)
    (Z : OptResult A) (E : Finset (Finset I)) (U : (I → V) → Prop) :
    (Prob.pi Z.ν).avg (fun x => mulF Z.K E x * (tag U x * tag B x)) =
    (Prob.pi Z.ν).avg (fun x => cut Z O E U x * tag B x) := by
  rw [←Prob.avg_pi_splice Z.ν O]
  apply congrArg (Prob.pi Z.ν).avg
  funext x
  rw [cut,←Prob.avg_mul]
  apply congrArg (Prob.pi Z.ν).avg
  funext z
  have hb : tag B (splice O x z) = tag B x :=
    tag_dep hB _ _ (fun j hj => by simp [splice,hj])
  rw [hb,←mul_assoc]
  by_cases hu : U (splice O x z) <;> simp [tag,hu]

private lemma cut_excess [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (y : I)
    (he : E ⊆ A.edges) (hd : D ⊆ E)
    (ho : ∀ e ∈ E \ D, ¬e ⊆ O) (hr : ∀ e ∈ E \ D, ¬e ⊆ R)
    (hu : Depends R U) :
    Z.Q.mass (fun x => (1+eps p)*cut Z O D U x + eps p < cut Z O E U x) ≤
        exp (-4*large p) ∧
    Z.Q.avg (cut Z O E U) ≤ (1+eps p) * Z.Q.avg (cut Z O D U) + 2*eps p := by
  let B := fun x => (1+eps p)*cut Z O D U x + eps p < cut Z O E U x
  have hb : Depends O B := by
    intro x z hxz
    simp only [B,cut_dep Z O D U x z hxz,cut_dep Z O E U x z hxz]
  have hq : Z.Q.mass B ≤ exp (-4*large p) := by
    apply upper_mass s hk h b
    let W : Bool → (I → V) → ℝ := fun j => cond j (tag U) (tag B)
    let S : Bool → Finset I := fun j => cond j R O
    have hw : ∀ j, Depends (S j) (W j) ∧ Mask (W j) := by
      intro j
      cases j
      · exact ⟨tag_dep hb,tag_mask _⟩
      exact ⟨tag_dep hu,tag_mask _⟩
    have hs : ∀ j, ∀ e ∈ E \ D, ¬e ⊆ S j := by
      intro j
      cases j
      · exact ho
      exact hr
    have hx := graph_delete Z.ν Z.K E D (1+(sc p 170)⁻¹) (cap p) (sharp p)
      S W hd (fun _ hx => (mem_powersetCard.mp (mem_filter.mp (he hx)).1).2)
      (fun _ hx => b.bounded _ (he hx)) (le_add_of_nonneg_right
        (inv_nonneg.mpr (sc_pos _ _).le)) (sc_pos _ _).le
      (fun _ hx => precise_test h b y _ (he (mem_sdiff.mp hx).1)) hw hs
    simp only [Fintype.prod_bool,W,cond] at hx
    rw [cut_mask hb,cut_mask hb,mul_add] at hx
    have hc : (E \ D).card ≤ E.card := card_le_card sdiff_subset
    have hc' : ((E \ D).card:ℝ) ≤ E.card := by exact_mod_cast hc
    have hm := hx.trans (add_le_add (mul_le_mul_of_nonneg_right
      (multiplier s (hc'.trans (edge_count h he)))
      ((Prob.pi Z.ν).avg_nonneg fun x => mul_nonneg
        (cut_bounds s h b (hd.trans he) x).1 (tag_mask B x).1))
      (sharp_cost s h he hc))
    have h₁ : (1+eps p)*(Prob.pi Z.ν).avg (fun x => cut Z O D U x * tag B x) +
        eps p*(Prob.pi Z.ν).mass B ≤
        (Prob.pi Z.ν).avg (fun x => cut Z O E U x * tag B x) := by
      change _ + eps p*(Prob.pi Z.ν).avg (tag B) ≤ _
      rw [←Prob.avg_const_mul,←Prob.avg_const_mul,←Prob.avg_add]
      apply Prob.avg_mono
      intro x
      by_cases hB : B x
      · simpa [tag,hB] using (show (1+eps p)*cut Z O D U x + eps p ≤ cut Z O E U x from hB.le)
      simp [tag,hB]
    have h₂ := le_of_add_le_add_left (h₁.trans hm)
    apply le_of_mul_le_mul_left _ (exp_pos (-large p))
    rw [←exp_add,show -large p + -14*large p = -15*large p by ring]
    exact (mul_le_mul_of_nonneg_right (exp_room s) ((Prob.pi Z.ν).mass_nonneg B)).trans h₂
  refine ⟨hq,?_⟩
  have hh : Z.Q.avg (cut Z O E U) ≤ Z.Q.avg (fun x =>
      (1+eps p)*cut Z O D U x + eps p + exp (large p)*tag B x) := by
    apply Prob.avg_mono
    intro x
    by_cases hx : B x
    · rw [tag,ite_eq_left hx,mul_one]
      have h₁ := (cut_bounds (O:=O) (U:=U) s h b (hd.trans he) x).1
      have h₂ := (eps_bounds s).1
      exact (cut_bounds s h b he x).2.trans (le_add_of_nonneg_left (by positivity))
    rw [tag,ite_eq_right hx,mul_zero,add_zero]
    exact le_of_not_gt hx
  rw [Prob.avg_add,Prob.avg_add,Prob.avg_const_mul,Prob.avg_const,Prob.avg_const_mul] at hh
  have h₁ : exp (large p)*Z.Q.avg (tag B) ≤ eps p := by
    apply (mul_le_mul_of_nonneg_left hq (exp_pos (large p)).le).trans
    rw [←exp_add]
    exact (exp_le_exp.mpr (by linarith only [show 0 < large p from sc_pos p 401])).trans
      (exp_room s)
  linarith only [hh,h₁]

private lemma ref_small (s : OptScale.Space p) (h : Pre p k Z) :
    A.γ ≤ eps p := h.ref.le.trans (s.ref_inv.trans (s.le_inv (by decide : 169 ≤ 174)))

private lemma smooth_event (Z : OptResult A) (hiy : i ≠ y) (hu : Depends {i,y} U) :
    Z.Qtilde.mass U ≤ Z.Q.mass U + 4*A.γ := by
  let f := fun a : V × V => U (fun j => if j = i then a.1 else a.2)
  have hm (P : Prob (I → V)) : P.mass U = (sep P i y).mass f := by
    rw [sep,Prob.mass,Prob.mass,Prob.avg_map]
    apply congrArg P.avg
    funext x
    have he : U x = f (x i,x y) := by
      apply hu
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      obtain rfl := mem_singleton.mp hj
      simp [hiy.symm]
    simp only [he]
  rw [hm,hm Z.Q,←sub_le_iff_le_add']
  apply le_trans _ (Z.smooth_pair i y hiy)
  rw [Prob.mass,Prob.avg,Prob.mass,Prob.avg,←sum_sub_distrib]
  apply sum_le_sum
  intro a _
  by_cases ha : f a
  · simp only [ha,ite_true,mul_one]
    rw [abs_sub_comm]
    exact le_abs_self _
  simp [ha,abs_nonneg]

private lemma compare_one (Z : OptResult A) (i : I) (f : (I → V) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hf : ∀ x z : I → V, x i = z i → f x = f z) :
    (1-A.γ) * Z.Q.avg f ≤ (Prob.pi Z.ν).avg f := by
  let g := fun v : V => f (fun _ => v)
  have he : f = (fun x => g (x i)) := funext fun x => hf x _ rfl
  rw [he,Prob.avg_pi_apply, ←Prob.avg_map Z.Q (fun x => x i) g]
  change (1-A.γ)*(Z.Q.marg i).avg g ≤ _
  rw [Prob.avg,mul_sum,Prob.avg]
  apply sum_le_sum
  intro v _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (show (1-A.γ)*(Z.Q.marg i).w v ≤ (Z.ν i).w v from
    le_add_of_nonneg_right (mul_nonneg Z.good.refresh_rate.1.le ((A.π i).nn _))) (hn _)

private lemma keep_pair (s : OptScale.Space p) (h : Pre p k Z)
    (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future)
    (hu : Depends {i,y} U) (ho : O ⊆ A.old) :
    Z.Q.avg (cut Z O {{i,y}} U) ≤ Z.Q.mass U + 7*eps p := by
  have he : ({i,y} : Finset I) ∈ A.edges :=
    Clone.arm_edge hy (mem_image.mpr ⟨i,hi,rfl⟩)
  have hn := Clone.not_old hy
  have hi' : i ≠ y := fun hiy => hn (hiy ▸ hi)
  have hy' : y ∉ O := fun h' => hn (ho h')
  have hf : ∀ x z : I → V, x i = z i → cut Z O {{i,y}} U x = cut Z O {{i,y}} U z := by
    intro x z hxz
    apply congrArg (Prob.pi Z.ν).avg
    funext v
    have hh : ∀ j ∈ ({i,y}:Finset I), splice O x v j = splice O z v j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [splice,hxz]
      obtain rfl := mem_singleton.mp hj
      simp [splice,hy']
    have hK := (b.bounded _ he).1 _ _ hh
    simp only [mulF,prod_singleton,hK,hu _ _ hh]
  have hc := compare_one Z i _ (fun x =>
    (cut_bounds s h b (singleton_subset_iff.mpr he) x).1) hf
  have hc' : (Prob.pi Z.ν).avg (cut Z O {{i,y}} U) = Z.Qtilde.mass U := by
    have hx := cut_mask (B:=fun _ => True) (O:=O) (fun _ _ _ => rfl) Z {{i,y}} U
    have ha := Z.K_avg _ he (tag U) (tag_dep hu)
    simp only [tag,ite_true,mul_one,mulF,prod_singleton] at hx ha
    exact hx.symm.trans ha
  have hf' := hc.trans (hc'.le.trans (smooth_event Z hi' hu))
  have hγ := Z.good.refresh_rate.2
  have h₀ := ref_small s h
  have h₁ := mul_le_mul_of_nonneg_left (Z.Q.mass_le_one U) Z.good.refresh_rate.1.le
  have h₂ := mul_le_mul_of_nonneg_right hγ.le (eps_bounds s).1.le
  exact le_of_mul_le_mul_left (hf'.trans (by linarith only [h₀,h₁,h₂,(eps_bounds s).1]))
    (show 0 < 1-A.γ by linarith only [hγ])

private lemma pair_upper [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future)
    (hu : Depends {i,y} U) (he : E ⊆ A.edges) (hd : ({i,y}:Finset I) ∈ E)
    (ho : O ⊆ A.old) (hm : ∀ e ∈ E, ¬e ⊆ O) :
    Z.Q.avg (cut Z O E U) ≤ Z.Q.mass U + (sc p 168)⁻¹ := by
  have hr (e : Finset I) (he' : e ∈ E \ {{i,y}}) : ¬e ⊆ ({i,y}:Finset I) := by
    obtain ⟨h₀,h₁⟩ := mem_sdiff.mp he'
    intro hs
    apply h₁
    rw [mem_singleton]
    exact eq_of_subset_of_card_le hs (by
      rw [(mem_powersetCard.mp (mem_filter.mp (he h₀)).1).2]
      exact card_le_two)
  have hc := (cut_excess s hk h b y he (singleton_subset_iff.mpr hd)
    (fun e hh => hm e (mem_sdiff.mp hh).1) hr hu).2
  have h₀ := (eps_bounds s).1
  have h₁ : 100*eps p ≤ (sc p 168)⁻¹ := gap_inv s (by decide) (by decide)
  have h₂ := mul_le_mul_of_nonneg_left (Z.Q.mass_le_one U) h₀.le
  have h₃ := mul_le_mul_of_nonneg_left (eps_bounds s).2 h₀.le
  apply hc.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (keep_pair s h b hi hy hu ho)
    (show 0 ≤ 1+eps p by positivity)) le_rfl).trans
  linarith only [h₀,h₁,h₂,h₃]

private lemma cut_empty [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (y : I)
    (he : E ⊆ A.edges) (hm : ∀ e ∈ E, ¬e ⊆ O) :
    Z.Q.mass (fun x => 2 < cut Z O E (fun _ => True) x) ≤ eps p ∧
    Z.Q.avg (cut Z O E (fun _ => True)) ≤ 1 + (sc p 162)⁻¹ := by
  have h' (e : Finset I) (he' : e ∈ E \ ∅) : ¬e ⊆ O := hm e (mem_sdiff.mp he').1
  have hx := cut_excess s hk h b y he (empty_subset _) h' h'
    (U:= fun _ => True) (fun _ _ _ => rfl)
  have h1 : cut Z O ∅ (fun _ => True) = fun _ => 1 := by
    funext x
    simp [cut,mulF,Prob.avg_one]
  rw [h1,Prob.avg_one] at hx
  constructor
  · apply le_trans _ (exp_room s)
    apply le_trans _ ((hx.1).trans (exp_le_exp.mpr (show -4*large p ≤ -large p by
      linarith only [show 0 < large p from sc_pos p 401])))
    exact Z.Q.mass_mono fun x hu => lt_of_le_of_lt (by linarith only [(eps_bounds s).2]) hu
  have h₂ : 100*eps p ≤ (sc p 162)⁻¹ := gap_inv s (by decide) (by decide)
  linarith only [hx.2,h₂,(eps_bounds s).1]

private lemma cut_graph (Z : OptResult A) (y : I) (U : (I → V) → Prop) :
    graphMass Z y U = Z.Q.avg (cut Z ∅ (pairs (insert y A.old)) U) := by
  have h0 (x z : I → V) : splice ∅ x z = z := by funext i;simp [splice]
  unfold cut
  simp only [h0,Prob.avg_const,graphMass,kg]

private lemma graph_edges (hy : y ∈ A.future) : pairs (insert y A.old) ⊆ A.edges := by
  rw [Clone.insert_pairs (Clone.not_old hy)]
  exact union_subset (fun _ he => Clone.old_edge he) (fun _ he => Clone.arm_edge hy he)

private lemma graph_outside (_hy : y ∈ A.future) :
    ∀ e ∈ pairs (insert y A.old), ¬e ⊆ ∅ := by
  intro e he hx
  have hc := (mem_powersetCard.mp he).2
  rw [subset_empty.mp hx,card_empty] at hc
  contradiction

private lemma cut_arms (b : OptEstimates p k Z) (hy : y ∈ A.future)
    (he : E ⊆ arms A.old y) (hu : Depends (insert y A.old) U) (x : I → V) :
    cut Z A.old E U x = (Z.ν y).avg fun v => if U (Function.update x y v) then
      mulF Z.K E (Function.update x y v) else 0 := by
  rw [cut,←Prob.avg_pi_apply Z.ν y]
  apply congrArg (Prob.pi Z.ν).avg
  funext z
  have hh : ∀ j ∈ insert y A.old, splice A.old x z j = Function.update x y (z y) j := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hm
    · simp [splice,Clone.not_old hy]
    have hjy : j ≠ y := fun ha => Clone.not_old hy (ha ▸ hm)
    simp [splice,hm,hjy]
  have hk : mulF Z.K E (splice A.old x z) = mulF Z.K E (Function.update x y (z y)) := by
    apply prod_congr rfl
    intro e ht
    exact (b.bounded _ (Clone.arm_edge hy (he ht))).1 _ _
      (fun j hj => hh j (mem_insert.mpr ((Clone.arm_pair (Clone.not_old hy) (he ht)).2.2 j hj)))
  rw [hk,hu _ _ hh]

private lemma cut_arm_mass (b : OptEstimates p k Z) (hy : y ∈ A.future)
    (hu : Depends (insert y A.old) U) :
    armMass Z y U = Z.Q.avg (cut Z A.old (arms A.old y) U) :=
  congrArg Z.Q.avg (funext fun x => (cut_arms b hy (Subset.refl _) hu x).symm)

private lemma arm_outside (hy : y ∈ A.future) :
    ∀ e ∈ arms A.old y, ¬e ⊆ A.old :=
  fun _ he hs => Clone.not_old hy (hs (Clone.arm_pair (Clone.not_old hy) he).2.1)

private lemma old_cut (Z : OptResult A) (i : I) (x : I → V) :
    cut Z {i} (pairs A.old) (fun _ => True) x =
      (Prob.pi Z.ν).avg (fun z => kg Z.K A.old (Function.update z i (x i))) := by
  have hu (z : I → V) : splice {i} x z = Function.update z i (x i) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [splice]
    simp [splice,hji]
  simp only [cut,hu,ite_true,kg]

private lemma dropped [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hy : y ∈ A.future) (i : I) :
    Z.Q.mass (fun x => 2 < omitted Z y i x) ≤ (sc p 166)⁻¹ := by
  have he : arms (A.old.erase i) y ⊆ arms A.old y :=
    image_mono (fun j => ({j,y}:Finset I)) (erase_subset _ _)
  have hx := (cut_empty s hk h b y
    (he.trans (fun _ hm => Clone.arm_edge hy hm))
    (fun e hm => arm_outside hy e (he hm))).1
  have hu (x : I → V) : cut Z A.old (arms (A.old.erase i) y) (fun _ => True) x =
      omitted Z y i x := by
    rw [cut_arms b hy he (fun _ _ _ => rfl)]
    simp only [ite_true,omitted]
  simp only [hu] at hx
  exact hx.trans (s.le_inv (by decide : 166 ≤ 169))

private lemma marginal_graph [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future)
    (hu : Depends {i,y} U) :
    graphMass Z y U ≤ Z.Q.mass U + (sc p 168)⁻¹ := by
  rw [cut_graph]
  have he : ({i,y}:Finset I) ∈ pairs (insert y A.old) := by
    rw [Clone.insert_pairs (Clone.not_old hy)]
    exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
  exact pair_upper s hk h b hi hy hu (graph_edges hy) he (empty_subset _) (graph_outside hy)

private lemma marginal_arms [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future)
    (hu : Depends {i,y} U) :
    armMass Z y U ≤ Z.Q.mass U + (sc p 168)⁻¹ := by
  have hs : ({i,y}:Finset I) ⊆ insert y A.old :=
    insert_subset_iff.mpr ⟨mem_insert_of_mem hi,singleton_subset_iff.mpr (mem_insert_self ..)⟩
  rw [cut_arm_mass b hy (fun x z hh => hu x z (fun j hj => hh j (hs hj)))]
  exact pair_upper s hk h b hi hy hu (fun _ he => Clone.arm_edge hy he)
    (mem_image.mpr ⟨i,hi,rfl⟩) (Subset.refl _) (arm_outside hy)

section
variable {X : Type} [Fintype X]

private def cells (P : Prob X) (f : X → I → V) (w : X → ℝ) (U : (I → V) → Prop) : ℝ :=
  P.avg fun z => if U (f z) then w z else 0

private def atom (P : Prob X) (f : X → I → V) (w : X → ℝ) (i y : I) (a : V × V) : ℝ :=
  cells P f w (fun z => (z i,z y) = a)

omit [Fintype I] [DecidableEq I] in
private lemma sum_atoms (P : Prob X) (f : X → I → V) (w : X → ℝ) (i y : I)
    (B : V × V → Prop) :
    cells P f w (fun z => B (z i,z y)) = ∑ a ∈ univ.filter B, atom P f w i y a := by
  unfold atom cells Prob.avg
  rw [sum_comm (s:=univ.filter B)]
  refine sum_congr rfl fun x _ => ?_
  rw [←mul_sum]
  by_cases hx : B (f x i, f x y)
  · rw [sum_eq_single_of_mem (f x i,f x y) (by simp [hx])]
    · simp [hx]
    intro a _ ha
    simp [Ne.symm ha]
  rw [sum_eq_zero]
  · simp [hx]
  intro a ha
  have hne : (f x i,f x y) ≠ a := fun he => hx (he.symm ▸ (mem_filter.mp ha).2)
  simp [hne]

omit [Fintype I] [DecidableEq I] [Fintype V] in
private lemma atom_eq (P : Prob X) (f : X → I → V) (w : X → ℝ) (i y : I) (x : I → V) :
    cells P f w (onPair i y x) = atom P f w i y (x i,x y) := by
  have he : onPair i y x = fun z => (z i,z y) = (x i,x y) := by
    funext z
    simp [onPair]
  rw [he]
  rfl

private lemma threshold (Q : Prob (I → V)) (P : Prob X) (f : X → I → V) (w : X → ℝ)
    (i y : I) {c δ u : ℝ}
    (h : ∀ U, Depends {i,y} U → cells P f w U ≤ c * Q.mass U + u) :
    δ * Q.mass (fun x => (c+δ)*Q.within {i,y} x < cells P f w (onPair i y x)) ≤ u := by
  let B := fun a => (c+δ)*(sep Q i y).w a < atom P f w i y a
  let D := fun x : I → V => B (x i,x y)
  have hd : Depends {i,y} D := by
    intro x z hz
    simp only [D,hz i (by simp),hz y (by simp)]
  have he : (fun x => (c+δ)*Q.within {i,y} x < cells P f w (onPair i y x)) = D := by
    funext x
    rw [atom_eq,←sep_within]
  have hm : Q.mass D = ∑ a ∈ univ.filter B, (sep Q i y).w a := by
    rw [←Prob.mass_eq_sum,sep,Prob.mass,Prob.mass,Prob.avg_map]
  have hl : (c+δ)*Q.mass D ≤ cells P f w D := by
    rw [hm,mul_sum]
    unfold D
    rw [sum_atoms P f w i y B]
    exact sum_le_sum fun a ha => (show B a from (mem_filter.mp ha).2).le
  rw [he]
  linarith only [hl,h D hd]

end

private lemma mass_squared (s : OptScale.Space p) {x : ℝ}
    (h : (sc p 162)⁻¹ * x ≤ (sc p 168)⁻¹) : x ≤ (sc p 162)⁻¹ := by
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (sc_pos p 162))
  rw [←sq,inv_pow]
  have h₁ : 2 ≤ p := by have := s.big; omega
  exact h.trans (inv_anti₀ (pow_pos (sc_pos _ _) _) (sc_pow_le s.hp (by decide) h₁))

private lemma screen_graph [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future) :
    Z.Q.mass (fun x => (1+(sc p 162)⁻¹) * Z.Q.within {i,y} x < base₀ Z i y x) ≤
      (sc p 162)⁻¹ := by
  apply mass_squared s
  apply threshold Z.Q (Prob.pi Z.ν) id (kg Z.K (insert y A.old)) i y (c:=1)
  intro U hu
  rw [one_mul]
  exact marginal_graph s hk h b hi hy hu

private lemma screen_arms [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future) :
    Z.Q.mass (fun x => (1+(sc p 162)⁻¹) * Z.Q.within {i,y} x < base₁ Z i y x) ≤
      (sc p 162)⁻¹ := by
  let f := fun z : (I → V) × V => Function.update z.1 y z.2
  let w := fun z => mulF Z.K (arms A.old y) (f z)
  let P := Z.Q.prod (Z.ν y)
  have he (U : (I → V) → Prop) : cells P f w U = armMass Z y U := by
    unfold cells P
    rw [Prob.avg_prod]
    rfl
  have hx := threshold Z.Q P f w i y (c:=1) (δ:=(sc p 162)⁻¹) (u:=(sc p 168)⁻¹)
    (fun U hu => by rw [he,one_mul]; exact marginal_arms s hk h b hi hy hu)
  simp only [he] at hx
  exact mass_squared s hx

private lemma screen_refresh (s : OptScale.Space p)
    (h : Pre p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future) :
    Z.Q.mass (fun x => 2 * Z.Q.within {i,y} x < Z.Qtilde.within {i,y} x) ≤
      (sc p 162)⁻¹ := by
  have hiy : i ≠ y := fun he => Clone.not_old hy (he ▸ hi)
  have hx := threshold Z.Q Z.Qtilde id (fun _ => 1) i y (c:=1) (δ:=1) (u:=4*A.γ)
    (fun U hu => by rw [one_mul];exact smooth_event Z hiy hu)
  have he (x : I → V) : cells Z.Qtilde id (fun _ => 1) (onPair i y x) =
      Z.Qtilde.within {i,y} x := by
    change Z.Qtilde.mass (onPair i y x) = _
    rw [Prob.within]
    apply congrArg Z.Qtilde.mass
    funext z
    simp [onPair]
  simp only [he,one_mul,one_add_one_eq_two] at hx
  have h₀ : 100*eps p ≤ (sc p 162)⁻¹ := gap_inv s (by decide) (by decide)
  linarith only [hx,h₀,ref_small s h,(eps_bounds s).1]

private lemma screen_caps (s : OptScale.Space p) (b : OptEstimates p k Z)
    (i : I) (hy : y ∈ A.future) :
    Z.Q.mass (fun x => (sc p 164)⁻¹*Z.Q.within {i,y} x <
      Z.Q.mass (fun z => onPair i y x z ∧ ¬ inpCaps p Z y z)) ≤ (sc p 162)⁻¹ := by
  let w := tag (fun z => ¬ inpCaps p Z y z)
  have he (U : (I → V) → Prop) : cells Z.Q id w U =
      Z.Q.mass (fun z => U z ∧ ¬ inpCaps p Z y z) := by
    apply congrArg Z.Q.avg
    funext z
    by_cases hz : U z <;> simp [hz,w,tag]
  have hu (U : (I → V) → Prop) :
      cells Z.Q id w U ≤ 0 * Z.Q.mass U + ((sc p 164)⁻¹)^2 := by
    rw [he,zero_mul,zero_add]
    apply le_trans _ b.inputcaps
    apply Prob.mass_mono
    intro z hz hcap
    exact hz.2 ⟨hcap.1,fun j hj => (hcap.2 j hj y hy).1⟩
  have hx := threshold Z.Q Z.Q id w i y (δ:=(sc p 164)⁻¹) (fun U _ => hu U)
  simp only [he,zero_add,sq] at hx
  exact (le_of_mul_le_mul_left hx (inv_pos.mpr (sc_pos _ _))).trans
    (s.le_inv (by decide : 162 ≤ 164))

private lemma screen_old [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (y i : I) :
    Z.Q.mass (fun x => 2 < (Prob.pi Z.ν).avg
        (fun z => kg Z.K A.old (Function.update z i (x i)))) ≤ (sc p 162)⁻¹ := by
  have hm : ∀ e ∈ pairs A.old, ¬e ⊆ ({i}:Finset I) := by
    intro e he hs
    have hc := card_le_card hs
    rw [card_singleton,(mem_powersetCard.mp he).2] at hc
    contradiction
  have hx := (cut_empty s hk h b y (fun _ he => Clone.old_edge he) hm).1
  simp only [old_cut] at hx
  exact hx.trans (s.le_inv (by decide : 162 ≤ 169))

private lemma union_le {X : Type} [Fintype X] (P : Prob X) (B C D E F G : X → Prop)
    (hh : ∀ x, 0 < P.w x → B x → C x ∨ D x ∨ E x ∨ F x ∨ G x) :
    P.mass B ≤ P.mass C + P.mass D + P.mass E + P.mass F + P.mass G := by
  change P.avg (tag B) ≤ P.avg (tag C) + P.avg (tag D) + P.avg (tag E) +
    P.avg (tag F) + P.avg (tag G)
  rw [←Prob.avg_add,←Prob.avg_add,←Prob.avg_add,←Prob.avg_add]
  apply P.avg_mono_w
  intro x hx
  have hC := (tag_mask C x).1
  have hD := (tag_mask D x).1
  have hE := (tag_mask E x).1
  have hF := (tag_mask F x).1
  have hG := (tag_mask G x).1
  have ho (U : X → Prop) (hu : U x) : tag U x = 1 := ite_eq_left hu
  by_cases hb : B x
  · rw [ho B hb]
    rcases hh x hx hb with hu|hu|hu|hu|hu
    · linarith only [ho C hu,hD,hE,hF,hG]
    · linarith only [ho D hu,hC,hE,hF,hG]
    · linarith only [ho E hu,hC,hD,hF,hG]
    · linarith only [ho F hu,hC,hD,hE,hG]
    · linarith only [ho G hu,hC,hD,hE,hF]
  rw [show tag B x = 0 from ite_eq_right hb]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hC hD) hE) hF) hG

private lemma screen_failure [Nonempty V] (s : OptScale.Space p) (hk : k ≤ p)
    (h : Pre p k Z) (b : OptEstimates p k Z) (hi : i ∈ A.old) (hy : y ∈ A.future) :
    Z.Q.mass (fun x => ¬ basic p Z y i x) ≤ (sc p 146)⁻¹ := by
  have h₀ := screen_graph s hk h b hi hy
  have h₁ := screen_arms s hk h b hi hy
  have h₂ := screen_refresh s h hi hy
  have h₃ := screen_caps s b i hy
  have h₄ := screen_old s hk h b y i
  have hs := add_le_add (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃) h₄
  apply le_trans _ (hs.trans (show _ ≤ (sc p 146)⁻¹ from by
    linarith only [gap_inv s (by decide : 3 ≤ 146) (by decide : 146 < 162),
      (s.small_inv (by decide : 3 ≤ 162)).1]))
  apply union_le
  intro x hx hn
  by_contra hh
  push Not at hh
  exact hn ⟨Z.Q.within_pos {i,y} hx,hh⟩

theorem side_estimates :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z → OptEstimates p k Z →
      ∀ y ∈ A.future, Side p Z y := by
  filter_upwards [OptScale.space_at] with p s k _ hk I V _ _ _ _ A Z h b y hy
  refine ⟨?_,?_,fun i hi _ hu => marginal_graph s hk.le h b hi hy hu,
    fun i hi _ hu => marginal_arms s hk.le h b hi hy hu,
    fun i hi => screen_failure s hk.le h b hi hy,fun i _ => dropped s hk.le h b hy i⟩
  · rw [cut_graph]
    exact (cut_empty s hk.le h b y (graph_edges hy) (graph_outside hy)).2
  rw [cut_arm_mass b hy (fun _ _ _ => rfl)]
  exact (cut_empty s hk.le h b y (fun _ he => Clone.arm_edge hy he) (arm_outside hy)).2

end R3.Transfer

end
