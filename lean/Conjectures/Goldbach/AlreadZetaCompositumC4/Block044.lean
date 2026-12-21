import Conjectures.Goldbach.AlreadZetaCompositumC4.Block025
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block043
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block038

section FileGBPivot
/-!
# 当前一层的额外主元

每阶先把未达到该阶的坐标清零。有限群上的反向确定性说明
降行在这次截断后保持原值。把三角条件用在截断同态的逆像，
便可在任意已知读数的加法子群中取得所需的行。
-/
noncomputable section
namespace Goldbach.Arithmetic.Mixer
open OAI.NumberTheory.Beal.Jets
open Finset
open scoped Classical BigOperators

variable {B A X : Type} [Fintype B] [AddCommGroup A] [AddCommGroup X]
  (M : Mixer B) (q : B → ℕ) (i : B)

def clearRows (q : B → ℕ) (d : ℕ) : (B → A) →+ (B → A) where
  toFun x k := if d ≤ q k then x k else 0
  map_zero' := by ext; simp
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    split <;> simp

def restrictRow (q : B → ℕ) (d : ℕ) : RowMap B A →+ RowMap B A where
  toFun f := f.comp (clearRows q d)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem selected_rows {d : ℕ} [Finite A] (hi : d ≤ M.order q i) :
    restrictRow (A := A) q d (M.reduced q i) = M.reduced q i := by
  apply AddMonoidHom.ext
  intro x
  exact (M.exact_rows q d (clearRows q d x) x).mpr (by
    intro k hk
    change (if d ≤ q k then x k else 0) = x k
    rw [if_pos hk]) i hi

theorem restrict_projection {d : ℕ} (k : B) :
    restrictRow q d (projection (F := A) k) = if d ≤ q k then projection k else 0 := by
  apply AddMonoidHom.ext
  intro x
  change (if d ≤ q k then x k else 0) = _
  split <;> rfl

theorem act_closed (H : AddSubgroup X) (x : B → X) (hx : ∀ j, x j ∈ H) (j : B) :
    M.act X x j ∈ H := by
  let f := QuotientAddGroup.mk' H
  have he : (fun k => f (x k)) = 0 :=
    funext fun k => (QuotientAddGroup.eq_zero_iff _).mpr (hx k)
  apply (QuotientAddGroup.eq_zero_iff (N := H) (M.act X x j)).mp
  change f (M.act X x j) = 0
  simp only [M.commute,he,map_zero,Pi.zero_apply]

theorem reduced_closed [Finite A] {d : ℕ} (hi : d ≤ M.order q i)
    (H : AddSubgroup (RowMap B A)) (hx : ∀ j, d ≤ q j → projection j ∈ H) :
    M.reduced q i ∈ H := by
  let S := H.comap (restrictRow q d)
  have hm (k : B) : projection k ∈ S := by
    change restrictRow q d (projection k) ∈ H
    rw [restrict_projection]
    split
    · exact hx k ‹_›
    exact H.zero_mem
  have ha := M.act_closed S projection hm
  have he : M.reduced q i - M.act (RowMap B A) projection i ∈ S :=
    M.earlier q projection S i (fun j _ => ha j)
  have hf : M.reduced q i ∈ S := by simpa only [sub_add_cancel] using S.add_mem he (ha i)
  change restrictRow q d (M.reduced q i) ∈ H at hf
  rwa [M.selected_rows q i hi] at hf

def pivot : RowMap B A := (M.reduced q i).comp (M.act A).symm.toAddMonoidHom

theorem pivot_apply (y : B → A) : M.pivot q i y = M.reduced q i ((M.act A).symm y) := rfl

theorem pivot_closed (H : AddSubgroup (RowMap B A))
    (hy : ∀ j, M.rank i < M.rank j → projection j ∈ H) :
    M.pivot q i - projection i ∈ H := by
  let F : RowMap B A →+ RowMap B A :=
    { toFun := fun g => g.comp (M.act A).symm.toAddMonoidHom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have ha (j : B) : F (M.act (RowMap B A) projection j) = projection j := by
    apply AddMonoidHom.ext
    intro y
    change M.act (RowMap B A) projection j ((M.act A).symm y) = y j
    rw [M.act_apply,AddEquiv.apply_symm_apply]
  have hb (j) (hj : M.rank i < M.rank j) : M.act (RowMap B A) projection j ∈ H.comap F := by
    change F (M.act (RowMap B A) projection j) ∈ H
    rw [ha]
    exact hy j hj
  have ht := M.earlier q projection (H.comap F) i hb
  change F (M.reduced q i - M.act (RowMap B A) projection i) ∈ H at ht
  rw [map_sub,ha] at ht
  exact ht

end Goldbach.Arithmetic.Mixer
end


/-!
# 读出额外主元与回收当前整行

同一候选的差分、储备行和达到门槛的标记给出主元。
其他候选只取已有的当前行与较早行。恢复时只用较早行。
-/
noncomputable section
namespace Goldbach.Arithmetic.Mixer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone
open scoped Classical BigOperators

variable {B A : Type} [Fintype B] [AddCommGroup A] [Finite A] (M : Mixer B)
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {I : Sector}
  (Q : Probe L I (fun _ => A)) (q : B → ℕ) (i : B)
  (x y z : B → W.Val (fun _ => A))

def driveAt (c : ℕ) (j : B) : W.Val (fun _ => A) :=
  fun k w => M.drive c (fun t => x t k w) (fun t => y t k w) (fun t => z t k w) j

def pivotAt : W.Val (fun _ => A) := feed W y (M.pivot q i)

theorem read_reduced {d : ℕ} (hi : d ≤ M.order q i) (hx : ∀ j, d ≤ q j → W.Has Q (x j)) :
    W.Has Q (feed W x (M.reduced q i)) :=
  M.reduced_closed q i hi ((known W Q).comap (feed W x)) hx

theorem read_correction (hp : ∀ j, M.rank i < M.rank j → W.Has Q (y j)) :
    W.Has Q (M.pivotAt q i y - y i) := by
  have h := M.pivot_closed q i ((known W Q).comap (feed W y)) hp
  change feed W y (M.pivot q i - projection i) ∈ known W Q at h
  rw [map_sub] at h
  exact h

theorem read_other (hy : W.Has Q (y i)) (hp : ∀ j, M.rank i < M.rank j → W.Has Q (y j)) :
    W.Has Q (M.pivotAt q i y) := by
  have h : M.pivotAt q i y - y i ∈ known W Q := M.read_correction Q q i y hp
  have h' := (known W Q).add_mem h (show y i ∈ known W Q from hy)
  rw [sub_add_cancel] at h'
  exact h'

theorem read_target (hy : W.Has Q (M.pivotAt q i y))
    (hp : ∀ j, M.rank i < M.rank j → W.Has Q (y j)) : W.Has Q (y i) := by
  have h' := (known W Q).sub_mem (show M.pivotAt q i y ∈ known W Q from hy)
    (show M.pivotAt q i y - y i ∈ known W Q from M.read_correction Q q i y hp)
  rw [sub_sub_cancel] at h'
  exact h'

theorem identify (c : ℕ) :
    feed W x (M.reduced q i) + feed W z (M.reduced q i) -
      feed W (M.driveAt x y z c) (M.reduced q i) = c • M.pivotAt q i y := by
  funext k w
  let a : B → A := fun j => x j k w
  let b : B → A := fun j => y j k w
  let e : B → A := fun j => z j k w
  change M.reduced q i a + M.reduced q i e - M.reduced q i (M.drive c a b e) =
    c • M.reduced q i ((M.act A).symm b)
  rw [drive,map_add,map_sub,map_nsmul]
  abel

theorem recover_factor {c n : ℕ} (hc : c.Coprime n) (hz : ∀ a : A, n • a = 0)
    {v : W.Val (fun _ => A)} (hv : c • v ∈ known W Q) : W.Has Q v := by
  obtain ⟨l,r,he⟩ := hc.isCoprime
  have hk : n • v = 0 := by
    funext k w
    exact hz (v k w)
  have hs : l • (c • v) = v := by
    have hh := congrArg (fun i : ℤ => i • v) he
    simpa only [add_smul,mul_smul,natCast_zsmul,hk,smul_zero,add_zero,one_smul] using hh
  have hh := (known W Q).zsmul_mem hv l
  rw [hs] at hh
  exact hh

theorem read_selected {c n d : ℕ} (hc : c.Coprime n) (hn : ∀ a : A, n • a = 0)
    (hi : d ≤ M.order q i) (hx : ∀ j, d ≤ q j → W.Has Q (x j))
    (hz : ∀ j, W.Has Q (z j)) (hd : ∀ j, W.Has Q (M.driveAt x y z c j)) :
    W.Has Q (M.pivotAt q i y) := by
  have hx' : feed W x (M.reduced q i) ∈ known W Q := M.read_reduced Q q i x hi hx
  have hz' : feed W z (M.reduced q i) ∈ known W Q := M.read_reduced Q q i z hi (fun j _ => hz j)
  have hd' : feed W (M.driveAt x y z c) (M.reduced q i) ∈ known W Q :=
    M.read_reduced Q q i _ hi (fun j _ => hd j)
  apply recover_factor Q hc hn
  rw [← M.identify q i x y z]
  exact (known W Q).sub_mem ((known W Q).add_mem hx' hz') hd'

end Goldbach.Arithmetic.Mixer
end

/-!
# 候选读数的有限平均

一张表的所有项共用同一个候选集合。每一项只有指定候选能够把它升满。
把候选逐个插入，最新候选的权为新集合大小的倒数。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Extra
open OAI.NumberTheory.Beal ProbeCalculus Cone
open Finset
open scoped Classical BigOperators

variable {J : Type} [DecidableEq J] (s : Finset J)

def fraction (s : Finset J) (i : J) := if i ∈ s then (s.card:ℝ)⁻¹ else 0

def liftAt (s : Finset J) (i : J) (a h : ℝ) := a + fraction s i * (h-a)

theorem step_range : ((s.card:ℝ)+1)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,inv_le_one_of_one_le₀ (by simp)⟩

theorem share (i : J) : fraction s i ∈ Set.Icc (0:ℝ) 1 := by
  unfold fraction
  split
  · rename_i hi
    have hs : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    exact ⟨by positivity,inv_le_one_of_one_le₀ hs⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem limits (i : J) {a h : ℝ} (ha : a ≤ h) : liftAt s i a h ∈ Set.Icc a h := by
  obtain ⟨h₀,h₁⟩ := share s i
  unfold liftAt
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg h₀ (sub_nonneg.mpr ha))
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr ha) h₁]

theorem one (i j : J) (a h : ℝ) :
    liftAt {j} i a h = if i = j then h else a := by
  by_cases he : i = j <;> simp [liftAt,fraction,he]

theorem all [Fintype J] (i : J) (a h : ℝ) :
    liftAt univ i a h = a + (h-a)/Fintype.card J := by
  simp only [liftAt,fraction,mem_univ,ite_true,card_univ,div_eq_mul_inv,mul_comm]

theorem fraction_add (hs : s.Nonempty) {j : J} (hj : j ∉ s) (i : J) :
    fraction (insert j s) i =
      (1-((s.card:ℝ)+1)⁻¹)*fraction s i + ((s.card:ℝ)+1)⁻¹*fraction {j} i := by
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  by_cases h : i = j
  · subst i
    simp [fraction,hj,card_insert_of_notMem hj]
  by_cases hi : i ∈ s
  · simp only [fraction,mem_insert,h,hi,or_true,ite_true,mem_singleton,ite_false,
      card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  simp [fraction,h,hi]

theorem affine (hs : s.Nonempty) {j : J} (hj : j ∉ s) (i : J) (a h : ℝ) :
    liftAt (insert j s) i a h = (1-((s.card:ℝ)+1)⁻¹)*liftAt s i a h +
      ((s.card:ℝ)+1)⁻¹*liftAt {j} i a h := by
  unfold liftAt
  rw [fraction_add s hs hj]
  ring

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : Type} [Finite X] [Nonempty X]
  {A : Env X}

theorem interpolate (R : Finset J → Read L (fun _ => A))
    (hi : ∀ t : Finset J, t.Nonempty → ∀ j, j ∉ t →
      Read.Interp (((t.card:ℝ)+1)⁻¹) (R t) (R {j}) (R (insert j t))) :
    (s.card:ℝ) • (R s).cost ≤ ∑ j ∈ s, (R {j}).cost := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    by_cases ht : t.Nonempty
    · have hk := (hi t ht j hj).cost (step_range t)
      have hp : 0 < (t.card:ℝ)+1 := by positivity
      have he : ((t.card:ℝ)+1)*(1-((t.card:ℝ)+1)⁻¹) = t.card := by
        rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
        ring
      rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_comm (R {j}).cost]
      refine (smul_le_smul_of_nonneg_left hk hp.le).trans ?_
      rw [smul_add,smul_smul,smul_smul,he,mul_inv_cancel₀ hp.ne',one_smul]
      exact add_le_add ih le_rfl
    rw [not_nonempty_iff_eq_empty.mp ht]
    simp

end Goldbach.Arithmetic.Terminal.Extra
end


/-!
# 同一张实际帧内的矩形插值

先在单个模商的原子环境内插值，再沿已定型的映射拉回。
各项所用的嵌入、带宽、阶数及行起点均可不同。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Extra
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Jets NumberField Finset
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {p : Nat.Primes} {b : Budget p}
  {K E J X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] [DecidableEq J]
  {P : Prism p K} {κ H : ℝ} {B : Band}
  (T : Frame L P b) (C : Chart b κ B H)

theorem chord {D : Band} (hd : D ≤ B) {t a x y : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc 0 H) (hx : x ∈ Set.Icc 0 H) (hy : y ∈ Set.Icc 0 H)
    (he : y = (1-t)*a+t*x) :
    Strip.Chord t (C.rect D a) (C.rect D x) (C.rect D y) := by
  refine ⟨ht,fun r hr => ?_⟩
  rw [(C.flat hd hy.1 hy.2).2 r hr,(C.flat hd ha.1 ha.2).2 r hr,(C.flat hd hx.1 hx.2).2 r hr]
  by_cases h : r ∈ C.rel D
  · rw [Band.up_of_mem _ _ _ h,Band.up_of_mem _ _ _ h,Band.up_of_mem _ _ _ h,
      max_eq_right hy.1,max_eq_right ha.1,max_eq_right hx.1]
    exact he
  rw [Band.up_of_notMem _ _ _ h,Band.up_of_notMem _ _ _ h,Band.up_of_notMem _ _ _ h]
  ring

def visit (A : Env X) (I : Sector) (σ : K →+* ℂ_[p]) (D : Band) (a : ℕ)
    (f : X → ModO K (p.val^b.n)) (h : ℝ) : Read L (fun _ => A) :=
  ((T.jet I (0,σ) a (C.rect D h)).pull T.lit).raw.read (fun _ => f)

variable {A : Env X} {I : Sector}

theorem visit_interp (σ : K →+* ℂ_[p]) (D : Band) (a : ℕ)
    {f : X → ModO K (p.val^b.n)} (hf : A.Typed I f)
    {t m n h : ℝ} (hc : Strip.Chord t (C.rect D m) (C.rect D n) (C.rect D h)) :
    Read.Interp t (visit T C A I σ D a f m) (visit T C A I σ D a f n)
      (visit T C A I σ D a f h) := by
  let Q := ModO K (p.val^b.n)
  have h₂ := Curved.pull (T.curved_jet I (0,σ) a) T.lit hc (fun _ => (id : Q → Q))
  have hl : ∀ᶠ _ in u.toFilter, A.Local (Env.atom I Q) f :=
    .of_forall fun _ => Env.local_atom.mpr hf
  have hi : ∀ᶠ _ in u.toFilter, (Env.atom I Q).Typed I id := .of_forall fun _ => Env.typed_atom
  have h₃ := h₂.comap hl
  rw [Read.comap_read hl hi,Read.comap_read hl hi,Read.comap_read hl hi] at h₃
  exact h₃

variable (S : Finset E) (key : E → J) (σ : E → (K →+* ℂ_[p]))
  (D : E → Band) (q : E → ℕ) (f : E → X → ModO K (p.val^b.n)) (a h : E → ℝ)

def panel (A : Env X) (I : Sector) (s : Finset J) : Read L (fun _ => A) :=
  S.sup fun e => visit T C A I (σ e) (D e) (q e) (f e) (liftAt s (key e) (a e) (h e))

theorem panel_interp (hf : ∀ e ∈ S, A.Typed I (f e)) (hd : ∀ e ∈ S, D e ≤ B)
    (ha : ∀ e ∈ S, 0 ≤ a e) (hh : ∀ e ∈ S, a e ≤ h e) (hH : ∀ e ∈ S, h e ≤ H)
    (s : Finset J) (hs : s.Nonempty) (j : J) (hj : j ∉ s) :
    Read.Interp (((s.card:ℝ)+1)⁻¹) (panel T C S key σ D q f a h A I s)
      (panel T C S key σ D q f a h A I {j}) (panel T C S key σ D q f a h A I (insert j s)) := by
  refine Read.interp_finset_sup fun e he => visit_interp T C _ _ _ (hf e he) ?_
  have good (t : Finset J) : liftAt t (key e) (a e) (h e) ∈ Set.Icc 0 H :=
    Set.Icc_subset_Icc (ha e he) (hH e he) (limits t _ (hh e he))
  exact chord C (hd e he) (step_range s) (good s) (good {j}) (good (insert j s))
    (affine s hs hj _ _ _)

theorem panel_price [Fintype J] (base : Read L (fun _ => A))
    (hf : ∀ e ∈ S, A.Typed I (f e)) (hd : ∀ e ∈ S, D e ≤ B)
    (ha : ∀ e ∈ S, 0 ≤ a e) (hh : ∀ e ∈ S, a e ≤ h e) (hH : ∀ e ∈ S, h e ≤ H) :
    (Fintype.card J:ℝ) • (base ⊔ panel T C S key σ D q f a h A I univ).cost ≤
      ∑ j : J, (base ⊔ panel T C S key σ D q f a h A I {j}).cost := by
  rw [← card_univ]
  exact interpolate univ (fun s => base ⊔ panel T C S key σ D q f a h A I s)
    fun s hs j hj => (Read.interp_refl _ _).sup
      (panel_interp T C S key σ D q f a h hf hd ha hh hH s hs j hj)

end Goldbach.Arithmetic.Terminal.Extra
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Extra
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Jets NumberField Finset
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {p : Nat.Primes} {b : Budget p}
  {K E J X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] [DecidableEq J]
  {P : Prism p K} {κ H : ℝ} {B : Band}
  (T : Frame L P b) (C : Chart b κ B H) {A : Env X} {I : Sector}
  (S : Finset E) (key : E → J) (σ : E → (K →+* ℂ_[p]))
  (D : E → Band) (q : E → ℕ) (f : E → X → ModO K (p.val^b.n)) (a h : E → ℝ)
  {W : World L} {z : W.Val (fun _ => X)}

theorem panel_iff (hf : ∀ e ∈ S, A.Typed I (f e))
    (hz : W.Assigns (fun _ => A) z) (s : Finset J) :
    W.Sees (panel T C S key σ D q f a h A I s) z ↔
      ∀ e ∈ S, W.Has (slots T C σ D q I (liftAt s (key e) (a e) (h e)) e).raw
        (fun k w => f e (z k w)) := by
  have hv (e) (he : e ∈ S) :
      W.Sees (visit T C A I (σ e) (D e) (q e) (f e) (liftAt s (key e) (a e) (h e))) z ↔
        W.Has (slots T C σ D q I (liftAt s (key e) (a e) (h e)) e).raw
          (fun k w => f e (z k w)) := by
    unfold visit
    exact (World.sees_read (.of_forall fun _ => hf e he)).trans (and_iff_right hz)
  rw [panel,World.sees_finset_sup,and_iff_right hz]
  exact forall_congr' fun e => forall_congr' (hv e)

theorem touch {y : W.Val (fun _ => 𝓞 K)} {r t : ℝ}
    (ht : 0 ≤ t) (hr : t ≤ r) (hy : W.Typed I y) (ha : W.At (up r) y) (e : E) :
    W.Has (slots T C σ D q I t e).raw (fun k w => modO (p.val^b.n) (y k w)) := by
  have hceil : (slots T C σ D q I t e).Ceil t :=
    (T.ceil_jet I _ _ (C.wants (D := D e) ht).1).pull ht _
  exact (World.has_tap.mpr ⟨hy.map (fun _ => modO _),
    (ha.cool (b := up t) (fun _ => by simpa using hr)).map (fun _ => modO _)⟩).mono hceil

end Goldbach.Arithmetic.Terminal.Extra
end

/-!
# 从实际行读数得到全部候选主元

同一个原始行组 y 用在全部候选中。只在首位与候选相符时
动用 x 标记，以及足顶的差分与储备。在其他位置只用 y 的低顶。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Extra
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Jets NumberField Finset
open scoped Classical BigOperators

variable {K B E X : Type} [Fintype B] [Field K] [NumberField K]
  (M : Mixer B) (q : E → B → ℕ) (i : B) (y : B → X → 𝓞 K)

def grade (e : E) := M.order (q e) i

def chosen (m : ℕ) (e : E) (x : X) : ModO K m :=
  M.pivot (q e) i (fun j => modO m (y j x))

theorem chosen_typed {A : Env X} {I : Sector} (m : ℕ)
    (ht : ∀ j, A.Typed I (y j)) (e : E) :
    A.Typed I (chosen M q i y m e) := by
  intro a b h
  exact congrArg (M.pivot (q e) i) (funext fun j => congrArg (modO m) (ht j h))

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {p : Nat.Primes} {b : Budget p}
  {J : Type} [Finite X] [Nonempty X] [DecidableEq J]
  {P : Prism p K} {κ H : ℝ} {U : Band}
  (T : Frame L P b) (C : Chart b κ U H)
  (S : Finset E) (key : E → J) (σ : E → (K →+* ℂ_[p]))
  (D : E → Band) (t : B → ℝ) (h : ℝ) {A : Env X} {I : Sector}

def rowRead (A : Env X) (I : Sector) (s : Finset J) :=
  panel T C S key σ D (grade M q i) (chosen M q i y (p.val^b.n))
    (fun _ => t i) (fun _ => h) A I s

theorem row_interp (ht : ∀ j, A.Typed I (y j)) (hd : ∀ e ∈ S, D e ≤ U)
    (ht₀ : 0 ≤ t i) (ht₁ : t i ≤ h) (hh : h ≤ H)
    (s : Finset J) (hs : s.Nonempty) (j : J) (hj : j ∉ s) :
    Read.Interp (((s.card:ℝ)+1)⁻¹) (rowRead M q i y T C S key σ D t h A I s)
      (rowRead M q i y T C S key σ D t h A I {j})
      (rowRead M q i y T C S key σ D t h A I (insert j s)) :=
  panel_interp T C S key σ D _ _ _ _ (fun e _ => chosen_typed M q i y _ ht e)
    hd (fun _ _ => ht₀) (fun _ _ => ht₁) (fun _ _ => hh) s hs j hj

variable {W : World L} {z : W.Val (fun _ => X)}

theorem row_iff (ht : ∀ j, A.Typed I (y j)) (hz : W.Assigns (fun _ => A) z)
    (s : Finset J) :
    W.Sees (rowRead M q i y T C S key σ D t h A I s) z ↔
      ∀ e ∈ S, W.Has (slots T C σ D (grade M q i) I (liftAt s (key e) (t i) h) e).raw
        (M.pivotAt (q e) i (fun j k w => modO (p.val^b.n) (y j (z k w)))) :=
  panel_iff T C S key σ D (grade M q i) (chosen M q i y (p.val^b.n))
    (fun _ => t i) (fun _ => h) (fun e _ => chosen_typed M q i y _ ht e) hz s

def difference (c : ℕ) (x z : B → W.Val (fun _ => 𝓞 K)) (a : W.Val (fun _ => X))
    (j : B) : W.Val (fun _ => 𝓞 K) :=
  fun k w => M.drive c (fun i => x i k w) (fun i => y i (a k w)) (fun i => z i k w) j

theorem difference_mod (m c : ℕ) (x z : B → W.Val (fun _ => 𝓞 K))
    (a : W.Val (fun _ => X)) (j : B) :
    (fun k w => modO m (difference M y c x z a j k w)) =
    M.driveAt (W := W) (fun j k w => modO m (x j k w))
      (fun j k w => modO m (y j (a k w))) (fun j k w => modO m (z j k w)) c j := by
  funext k w
  simp only [difference,Mixer.driveAt,Mixer.drive,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    map_add,map_sub,map_nsmul]
  rw [show modO m ((M.act (𝓞 K)).symm (fun i => y i (a k w)) j) =
    (M.act (ModO K m)).symm (fun i => modO m (y i (a k w))) j from
      M.commute_inv (modO m).toAddMonoidHom _ _]

end Goldbach.Arithmetic.Terminal.Extra
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Extra
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Jets NumberField Finset
open scoped Classical BigOperators

variable {K B E X : Type} [Fintype B] [Field K] [NumberField K]
  (M : Mixer B) (q : E → B → ℕ) (i : B) (y : B → X → 𝓞 K)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {p : Nat.Primes} {b : Budget p}
  {J : Type} [Finite X] [Nonempty X] [DecidableEq J]
  {P : Prism p K} {κ H : ℝ} {U : Band}
  (T : Frame L P b) (C : Chart b κ U H)
  (S : Finset E) (key : E → J) (σ : E → (K →+* ℂ_[p]))
  (D : E → Band) (t : B → ℝ) (h : ℝ) {A : Env X} {I : Sector}

variable {W : World L} {z : W.Val (fun _ => X)}

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1200000 in
theorem selected {c : ℕ} (hc : c.Coprime p.val) (j : J)
    (x v : B → W.Val (fun _ => 𝓞 K))
    (ht : ∀ k, A.Typed I (y k)) (hz : W.Assigns (fun _ => A) z)
    (ht₀ : 0 ≤ t i) (hh : t i ≤ h) (hr : ∀ k, M.rank i < M.rank k → t i ≤ t k)
    (hy : ∀ k, W.At (up (t k)) (fun a w => y k (z a w)))
    (hv : ∀ k, W.Typed I (v k) ∧ W.At (up h) (v k))
    (hd : ∀ k, W.Typed I (difference M y c x v z k) ∧
      W.At (up h) (difference M y c x v z k))
    (hx : ∀ e ∈ S, key e = j → ∀ k, grade M q i e ≤ q e k →
      W.Has (slots T C σ D (grade M q i) I h e).raw
        (fun a w => modO (p.val^b.n) (x k a w))) :
    W.Sees (rowRead M q i y T C S key σ D t h A I {j}) z := by
  refine (row_iff M q i y T C S key σ D t h ht hz {j}).mpr fun e he => ?_
  rw [one]
  by_cases hke : key e = j
  · rw [if_pos hke]
    have hp := ht₀.trans hh
    refine M.read_selected _ (q e) i (fun k a w => modO (p.val^b.n) (x k a w)) _
      (fun k a w => modO (p.val^b.n) (v k a w)) (hc.pow_right b.n)
      (fun a => ModO.smul_self a) (le_refl (grade M q i e)) (hx e he hke) ?_ ?_
    · exact fun k => touch T C σ D _ hp le_rfl (hv k).1 (hv k).2 e
    intro k
    rw [← difference_mod M y (p.val^b.n) c x v z k]
    exact touch T C σ D _ hp le_rfl (hd k).1 (hd k).2 e
  rw [if_neg hke]
  have h (k) (hk : t i ≤ t k) :
      W.Has (slots T C σ D (grade M q i) I (t i) e).raw
        (fun a w => modO (p.val^b.n) (y k (z a w))) :=
    touch T C σ D _ ht₀ hk (hz.typed (.of_forall fun _ => ht k)) (hy k) e
  exact M.read_other _ (q e) i _ (h i le_rfl) (fun k hk => h k (hr k hk))

def raised (J : Type) [Fintype J] (t h : ℝ) := t + (h-t) / Fintype.card J

theorem within [Fintype J] [Nonempty J] (ht : t i ≤ h) :
    raised J (t i) h ∈ Set.Icc (t i) h := by
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [raised,← all j (t i) h]
  exact limits _ _ ht

set_option maxRecDepth 4200 in
set_option maxHeartbeats 950000 in
theorem collect [Fintype J] [Nonempty J] (ht : ∀ k, A.Typed I (y k))
    (ht₀ : 0 ≤ t i) (hh : t i ≤ h)
    (hr : ∀ k, M.rank i < M.rank k → raised J (t i) h ≤ t k)
    (hy : ∀ k, W.At (up (t k)) (fun a w => y k (z a w)))
    (hw : W.Sees (rowRead M q i y T C S key σ D t h A I univ) z) :
    ∀ e ∈ S, W.Has (slots T C σ D (grade M q i) I (raised J (t i) h) e).raw
      (fun a w => modO (p.val^b.n) (y i (z a w))) := by
  intro e he
  have hb := (row_iff M q i y T C S key σ D t h ht hw.assigns univ).mp hw e he
  rw [all] at hb
  have hp : 0 ≤ raised J (t i) h := ht₀.trans (within i t h (J := J) hh).1
  exact M.read_target _ (q e) i (fun k a w => modO (p.val^b.n) (y k (z a w))) hb
    (fun k hk => touch T C σ D _ hp (hr k hk) (hw.assigns.typed (.of_forall fun _ => ht k)) (hy k) e)

end Goldbach.Arithmetic.Terminal.Extra
end
end FileGBPivot

section FileGBPairLift
/-!
# 在足顶储备下分出当前标记组

先按相同的顶把储备组分离，再将另两组的环境重排成乘积。
若只读到差分和低顶已经给出一份关于第二组的读数，
补上第二组的足顶后便可完整读出第一组，因而两笔费用能相加。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small
open scoped Classical BigOperators

variable {K B J D : Type} [Field K] [NumberField K] [Fintype B] [Fintype D]
  {b : ℕ} {I : Sector} (F : (B ⊕ B) × D → Pack K b I)

def splitOrder (B D : Type) : (B × D) ⊕ (B × D) ≃ (B ⊕ B) × D where
  toFun := Sum.elim (fun a => (inl a.1,a.2)) (fun a => (inr a.1,a.2))
  invFun := fun a => a.1.elim (fun i => inl (i,a.2)) (fun i => inr (i,a.2))
  left_inv := by rintro (⟨a,d⟩|⟨a,d⟩) <;> rfl
  right_inv := by rintro ⟨a|a,d⟩ <;> rfl

def currentPack (i : B × D) := F (inl i.1,i.2)
def middlePack (i : B × D) := F (inr i.1,i.2)

def regroup : Domain F ≃ Domain (currentPack F) × Domain (middlePack F) :=
  let e := splitOrder B D
  (Equiv.piCongrLeft (fun d => (F d).X) e).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => (F (e i)).X))

theorem regroup_iso :
    (env F).IsIso ((env (currentPack F)).prod (env (middlePack F))) (regroup F) := by
  intro I x y
  constructor
  · intro h
    exact ⟨fun i => h (inl i.1,i.2),fun i => h (inr i.1,i.2)⟩
  rintro ⟨h,k⟩ ⟨a|a,d⟩
  · exact h (a,d)
  exact k (a,d)

theorem get_current (z : Domain (currentPack F) × Domain (middlePack F)) (k : B) (j : D) :
    (regroup F).symm z (inl k,j) = z.1 (k,j) :=
  congrFun (congrArg Prod.fst ((regroup F).apply_symm_apply z)) (k,j)

theorem get_middle (z : Domain (currentPack F) × Domain (middlePack F)) (k : B) (j : D) :
    (regroup F).symm z (inr k,j) = z.2 (k,j) :=
  congrFun (congrArg Prod.snd ((regroup F).apply_symm_apply z)) (k,j)

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ)

theorem get_prepaid {z : W.Val (fun _ => Domain F)}
    (hz : W.Sees ((prepaid F m H).read L) z) :
    W.Sees ((prepaid (currentPack F) m H).read L) (fun i w => (regroup F (z i w)).1) ∧
    W.Sees ((prepaid (middlePack F) m H).read L) (fun i w => (regroup F (z i w)).2) := by
  have ha := World.assigns_prod.mp (hz.assigns.map (.of_forall fun _ => (regroup_iso F).local))
  constructor
  · refine Divide.gather _ L ha.1 ?_
    exact fun a => pick F L hz (inl a.1,a.2)
  refine Divide.gather _ L ha.2 ?_
  exact fun a => pick F L hz (inr a.1,a.2)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)

def foreground :=
  Join.plain ((prepaid F m H).read L) (difference M c F l) (side M c F)
    (fun a => d a.2.1+U) (fun a => d a.2.1+t a.1)

def floorRead :=
  Join.raiseBy ((prepaid R m H).read L) (line M c R)
    (fun a => d a.2.1+t a.1)

def aboveRead := paid M c R L m H (fun i => d i+U)

theorem charged_full :
    (readRows M c F R L m H d l U t (fun i => d i+U)).cost =
      (foreground M c F L m H d l U t).cost + (aboveRead M c R L m H d U).cost :=
  Join.charged _ _ _ _ _ _ _

theorem extract_middle {z : W.Val (fun _ => Domain F)}
    (hz : W.Sees (foreground M c F L m H d l U t) z) :
    W.Sees (floorRead M c (middlePack F) L m H d t) (fun i w => (regroup F (z i w)).2) := by
  obtain ⟨hp,_,hy⟩ := (Join.plain_iff _ _ _ _ _ hz.assigns).mp hz
  have hr := (get_prepaid F L m H hp).2
  exact (Join.raise_iff _ _ _ hr.assigns).mpr ⟨hr,hy⟩

theorem extract_current {z : W.Val (fun _ => Domain F)}
    (hz : W.Sees (foreground M c F L m H d l U t) z)
    (hy : W.Sees (aboveRead M c (middlePack F) L m H d U)
      (fun i w => (regroup F (z i w)).2)) :
    W.Sees (aboveRead M c (currentPack F) L m H d U) (fun i w => (regroup F (z i w)).1) := by
  obtain ⟨hp,hg,_⟩ := (Join.plain_iff _ _ _ _ _ hz.assigns).mp hz
  have hr := (get_prepaid F L m H hp).1
  refine (paid_iff _ _ _ _ _ _ _ hr.assigns).mpr ⟨hr,?_⟩
  have hf := ((paid_iff M c (middlePack F) L m H (fun i => d i+U) hy.assigns).mp hy).2
  rintro ⟨k,a⟩
  have he : W.At (up (d a.1+U)) (fun i w j => line M c F (inr j,a) (z i w)) :=
    World.at_pi.mpr fun j => hf (j,a)
  have hh := he.map (fun _ y => l • (M.act (𝓞 K)).symm y k)
  refine ((hg (k,a)).add hh).congr (.of_forall fun i => funext fun w => ?_)
  exact sub_add_cancel (line M c F (inl k,a) (z i w))
    (l • (M.act (𝓞 K)).symm (fun j => line M c F (inr j,a) (z i w)) k)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)


def captures (Y : Read L.series (fun _ => env (middlePack F))) : Prop :=
  ∀ (W : World L.series) (z : W.Val (fun _ => Domain F)),
    W.Sees (foreground M c F L m H d l U t) z →
    W.Sees Y (fun i w => (regroup F (z i w)).2)

set_option maxHeartbeats 920000 in
theorem unlock {Y : Read L.series (fun _ => env (middlePack F))}
    (hy : captures M c F L m H d l U t Y) :
    (aboveRead M c (currentPack F) L m H d U).cost + Y.cost ≤
      (foreground M c F L m H d l U t).cost := by
  let V := foreground M c F L m H d l U t
  let A := env (currentPack F)
  let B' := env (middlePack F)
  let Z : Read L.series (fun _ => A.prod B') := V.comap (fun _ => (regroup F).symm)
  let D := aboveRead M c (middlePack F) L m H d U
  have he : Z.cost = V.cost := Read.cost_comap (.of_forall fun _ => (regroup_iso F).symm) V
  refine le_trans (Read.cost_decouple (R := Z) ?_ D ?_) he.le
  · refine Read.le_iff.mpr fun W z hz => ?_
    have h := (World.sees_comap (.of_forall fun _ => (regroup_iso F).symm.local)).mp hz
    refine (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr ⟨hz.assigns,?_⟩
    simpa only [Equiv.apply_symm_apply] using hy W _ h.2
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ha,hb⟩ := World.sees_sup.mp hz
  have h := (World.sees_comap (.of_forall fun _ => (regroup_iso F).symm.local)).mp ha
  have hs := (World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hb
  have hh := extract_current M c F L m H d l U t h.2
  simp only [Equiv.apply_symm_apply] at hh
  exact (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨hz.assigns,hh hs.2⟩

theorem locked_cost {Y : Read L.series (fun _ => env (middlePack F))}
    (hy : captures M c F L m H d l U t Y) :
    (aboveRead M c (currentPack F) L m H d U).cost + Y.cost +
      (aboveRead M c R L m H d U).cost ≤
      (readRows M c F R L m H d l U t (fun i => d i+U)).cost := by
  rw [charged_full]
  exact add_le_add (unlock M c F L m H d l U t hy) le_rfl

theorem floor_earned :
    captures M c F L m H d l U t (floorRead M c (middlePack F) L m H d t) :=
  fun _ _ => extract_middle M c F L m H d l U t

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)


def byRow : Read L.series (fun _ => Env.pi fun z => env (per R z)) :=
  Read.pi fun z => (finish M c (per R z) m H (fun j => d j+t z)).read L

theorem byRow_cost :
    (byRow M c R L m H d t).cost =
      ∑ z, ((finish M c (per R z) m H (fun j => d j+t z)).read L).cost :=
  Read.cost_pi (fun z => (finish M c (per R z) m H (fun j => d j+t z)).read L)

set_option maxHeartbeats 1300000 in
theorem floor_eq :
    floorRead M c R L m H d t = (byRow M c R L m H d t).comap (fun _ => separate R) := by
  apply Read.ext
  intro W x ha
  have hb : W.Assigns (fun _ => Env.pi fun z => env (per R z))
      (fun i w => separate R (x i w)) :=
    ha.map (.of_forall fun _ => (separate_iso R).local)
  rw [floorRead,Join.raise_iff _ _ _ ha,World.sees_comap (.of_forall fun _ => (separate_iso R).local),
    and_iff_right ha,byRow,World.sees_pi]
  constructor
  · rintro ⟨ht,hv⟩ z
    have he := World.assigns_pi.mp hb z
    refine (finish_iff M c (per R z) L m H (fun j => d j+t z) he).mpr
      ⟨Divide.gather _ L he ?_,?_⟩
    · exact fun i => pick R L ht (z,i)
    · exact fun a k => hv (z,a,k)
  intro h
  have hs z := (finish_iff M c (per R z) L m H (fun j => d j+t z)
    (World.assigns_pi.mp hb z)).mp (h z)
  refine ⟨Divide.gather R L ha ?_,?_⟩
  · rintro ⟨z,i⟩
    exact pick (per R z) L (hs z).1 i
  · rintro ⟨z,a,k⟩
    exact (hs z).2 a k

theorem floor_cost :
    (floorRead M c R L m H d t).cost =
      ∑ z, ((finish M c (per R z) m H (fun j => d j+t z)).read L).cost := by
  rw [floor_eq,Read.cost_comap (.of_forall fun _ => separate_iso R),byRow_cost]

theorem above_cost :
    (aboveRead M c R L m H d U).cost =
      ∑ z, ((finish M c (per R z) m H (fun j => d j+U)).read L).cost :=
  paid_cost M c R L m H _

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBPairLift

section FileGBRowGain
/-!
# 在给定的所有旧行上同时比较候选

每个候选只改动本层的第一组和它的标记。中间组完全相同，
由候选集合决定各个新窗口的高度。插值只在这个共同环境里进行。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)
  {r : ℕ} (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  {P : Prism v.resPrime K} {b₀ : Budget v.resPrime}
  (T : Frame L.series P b₀) {V : Band} {H₀ : ℝ} (C : Chart b₀ κ V H₀)

def signalAt (a : Site B J b) (k : B) := line M c R (k,a)

def raisedLine (a : B × Site B J b) (N : Finset (Fin (r^2))) :=
  Extra.rowRead M (copies (Fin (r^2)) q) a.1 (signalAt M c R a.2)
    T C (Station.used M q r a.1) Prod.fst (Station.branchAt u v) (Station.pane u s hω)
    (fun k => d a.2.1 + t k) (d a.2.1 + U) (env R) I N

def collected (N : Finset (Fin (r^2))) :=
  floorRead M c R L m H d t ⊔ univ.sup fun a => raisedLine M c R L d U t u q s hω T C a N

theorem observed (N : Finset (Fin (r^2))) {x : W.Val (fun _ => Domain R)} :
    W.Sees (collected M c R L m H d U t u q s hω T C N) x ↔
      W.Sees (floorRead M c R L m H d t) x ∧
      ∀ a, W.Sees (raisedLine M c R L d U t u q s hω T C a N) x := by
  rw [collected,World.sees_sup,World.sees_finset_sup]
  exact ⟨fun h => ⟨h.1,fun a => h.2.2 a (mem_univ _)⟩,
    fun h => ⟨h.1,h.1.assigns,fun a _ => h.2 a⟩⟩

theorem difference_typed (a : B × Site B J b) :
    (env F).Typed I (difference M c F l a) := by
  intro x y he
  have h₀ (j : B ⊕ B) : line M c F (j,a.2) x = line M c F (j,a.2) y :=
    typed_line M c F _ he
  have hy : (fun i => line M c F (inr i,a.2) x) =
      fun i => line M c F (inr i,a.2) y := funext fun _ => h₀ _
  rw [difference,difference,h₀,hy]

def markedHere (j : Fin (r^2)) : Prop :=
  ∀ k i e, (F (inl k,i)).Gives (u e).tag (Station.pane u s hω (j,e)) (q k e) H

theorem physical_line [L.WindowLaws] (j : Fin (r^2))
    (hm : markedHere F H u q s hω j) (hr : Ready T)
    (hq : ∀ k e, 2*q k e ≤ b₀.n) (a : B × Site B J b)
    (ht : 0 ≤ d a.2.1 + U) (hh : d a.2.1 + U ≤ H)
    {x : W.Val (fun _ => Domain F)} (hx : W.Sees ((prepaid F m H).read L) x)
    (e : Station.Spots r E) (hj : e.1 = j) (k : B)
    (he : Station.orderAt M q a.1 e ≤ q k e.2) :
    W.Has (slots T C (Station.branchAt u v) (Station.pane u s hω)
      (Station.orderAt M q a.1) I (d a.2.1 + U) e).raw
      (fun i w => modO (v.resPrime.val^b₀.n) (line M c F (inl k,a.2) (x i w))) := by
  subst j
  exact band_jet M c F T C k a.2 (fun i => hm k i e.2) hx hr (hq _ _) ht hh he

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)
  {r : ℕ} (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  {P : Prism v.resPrime K} {b₀ : Budget v.resPrime}
  (T : Frame L.series P b₀) {V : Band} {H₀ : ℝ} (C : Chart b₀ κ V H₀)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6200 in
theorem coupled [L.WindowLaws] (j : Fin (r^2)) (hm : markedHere F H u q s hω j)
    (hr : Ready T) (hq : ∀ k e, 2*q k e ≤ b₀.n) (hc : l.Coprime v.resPrime.val)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ U)
    (hp : ∀ i k, M.rank i < M.rank k → t i ≤ t k)
    (hd : ∀ a, 0 ≤ d a) (hh : ∀ a, d a + U ≤ H) :
    captures M c F L m H d l U t
      (collected M c (middlePack F) L m H d U t u q s hω T C {j}) := by
  intro W z hz
  have hm' := extract_middle M c F L m H d l U t hz
  obtain ⟨ha,hdiff,hside⟩ := (Join.plain_iff _ _ _ _ _ hz.assigns).mp hz
  refine (observed M c (middlePack F) L m H d U t u q s hω T C {j}).mpr ⟨hm',?_⟩
  intro a
  let mid := fun i w => (regroup F (z i w)).2
  let x : B → W.Val (fun _ => 𝓞 K) := fun k i w => line M c F (inl k,a.2) (z i w)
  let y := signalAt M c (middlePack F) a.2
  have eq (k) : Extra.difference M y l x 0 mid k =
      fun i w => difference M c F l (k,a.2) (z i w) := by
    funext i w
    change line M c F (inl k,a.2) (z i w) -
      l • (M.act (𝓞 K)).symm (fun i' => line M c F (inr i',a.2) (z i w)) k + 0 = _
    exact add_zero _
  have hn := add_nonneg (hd a.2.1) (ht a.1)
  have ha' : d a.2.1+t a.1 ≤ d a.2.1+U := add_le_add le_rfl (hu a.1)
  refine Extra.selected M (copies (Fin (r^2)) q) a.1 y T C
    (Station.used M q r a.1) Prod.fst (Station.branchAt u v) (Station.pane u s hω)
    (fun k => d a.2.1 + t k) (d a.2.1 + U) hc j x 0
    (fun k => typed_line M c (middlePack F) (k,a.2)) hm'.assigns hn ha'
    (fun k hk => add_le_add le_rfl (hp _ _ hk)) (fun k => hside (k,a.2)) ?_ ?_ ?_
  · intro k
    exact ⟨World.typed_zero,World.at_zero⟩
  · intro k
    rw [eq k]
    exact ⟨ha.assigns.typed (.of_forall fun _ => difference_typed M c F l (k,a.2)),hdiff (k,a.2)⟩
  intro e _ he k hke
  exact physical_line M c F L m H d U u q s hω T C j hm hr hq a
    (hn.trans ha') (hh _) ha e he k hke

set_option maxHeartbeats 1350000 in
theorem charge_one [L.WindowLaws] (j : Fin (r^2)) (hm : markedHere F H u q s hω j)
    (hr : Ready T) (hq : ∀ k e, 2*q k e ≤ b₀.n) (hc : l.Coprime v.resPrime.val)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ U)
    (hp : ∀ i k, M.rank i < M.rank k → t i ≤ t k)
    (hd : ∀ a, 0 ≤ d a) (hh : ∀ a, d a + U ≤ H) :
    (aboveRead M c (currentPack F) L m H d U).cost +
      (collected M c (middlePack F) L m H d U t u q s hω T C {j}).cost +
      (aboveRead M c R L m H d U).cost ≤
      (readRows M c F R L m H d l U t (fun a => d a+U)).cost :=
  locked_cost M c F R L m H d l U t
    (coupled M c F L m H d l U t u q s hω T C j hm hr hq hc ht hu hp hd hh)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)
  {r : ℕ} (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  {P : Prism v.resPrime K} {b₀ : Budget v.resPrime}
  (T : Frame L.series P b₀) {V : Band} {H₀ : ℝ} (C : Chart b₀ κ V H₀)

variable (hn : ∀ e : Station.Spots r E, Station.pane u s hω e ≤ V)
  (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ U) (hd : ∀ a, 0 ≤ d a)
  (hh : ∀ a, d a + U ≤ H₀)

include hn ht hu hd hh in
set_option maxHeartbeats 1450000 in
theorem aggregate :
    (Fintype.card (Fin (r^2)):ℝ) •
        (collected M c R L m H d U t u q s hω T C (univ : Finset (Fin (r^2)))).cost ≤
      ∑ j : Fin (r^2), (collected M c R L m H d U t u q s hω T C {j}).cost := by
  rw [← card_univ]
  refine Extra.interpolate univ (collected M c R L m H d U t u q s hω T C)
    (fun N hN j hj => (Read.interp_refl _ _).sup ?_)
  refine Read.interp_finset_sup fun a _ => ?_
  exact Extra.row_interp M (copies (Fin (r^2)) q) a.1 (signalAt M c R a.2)
    T C (Station.used M q r a.1) Prod.fst (Station.branchAt u v) (Station.pane u s hω)
    (fun k => d a.2.1+t k) (d a.2.1+U) (fun k => typed_line M c R (k,a.2))
    (fun e _ => hn e) (add_nonneg (hd _) (ht _)) (add_le_add le_rfl (hu _)) (hh _)
    N hN j hj

def lifted (r : ℕ) (i : B) := Extra.raised (Fin (r^2)) (t i) U

theorem lifted_eq (r : ℕ) (a : J → Row B) (i : B) :
    Extra.raised (Fin (r^2)) (d a+t i) (d a+U) = d a + lifted U t r i := by
  rw [lifted,Extra.raised,Extra.raised,add_sub_add_left_eq_sub,add_assoc]

theorem lifted_le [NeZero (r^2)] (i : B) (he : t i ≤ U) :
    lifted U t r i ∈ Set.Icc (t i) U := Extra.within i t U he

variable (hp : ∀ i k, M.rank i < M.rank k → lifted U t r i ≤ t k)

include ht hu hd hp in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1450000 in
theorem collected_slots [NeZero (r^2)] (a : B × Site B J b)
    {x : W.Val (fun _ => Domain R)}
    (hx : W.Sees (collected M c R L m H d U t u q s hω T C (univ : Finset (Fin (r^2)))) x) :
    ∀ e ∈ Station.used M q r a.1,
      W.Has (slots T C (Station.branchAt u v) (Station.pane u s hω) (Station.orderAt M q a.1)
        I (d a.2.1 + lifted U t r a.1) e).raw
        (fun i w => modO (v.resPrime.val^b₀.n) (line M c R a (x i w))) := by
  obtain ⟨h₁,h₂⟩ := (observed M c R L m H d U t u q s hω T C _).mp hx
  have hy := ((Join.raise_iff _ _ _ h₁.assigns).mp h₁).2
  rw [← lifted_eq]
  refine Extra.collect M (copies (Fin (r^2)) q) a.1 (signalAt M c R a.2) T C
    (Station.used M q r a.1) Prod.fst (Station.branchAt u v) (Station.pane u s hω)
    (fun k => d a.2.1+t k) (d a.2.1+U) (fun k => typed_line M c R (k,a.2))
    (add_nonneg (hd _) (ht _)) (add_le_add le_rfl (hu _)) ?_
    (fun k => hy (k,a.2)) (h₂ a)
  intro k hk
  rw [lifted_eq]
  exact add_le_add le_rfl (hp _ _ hk)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)
  {r : ℕ} (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  {P : Prism v.resPrime K} {b₀ : Budget v.resPrime}
  (T : Frame L.series P b₀) {V : Band} {H₀ : ℝ} (C : Chart b₀ κ V H₀)

open Real (exp log)
variable {Y : Type} [Fintype Y] (β : Module.Basis Y ℤ (𝓞 K)) {Z : ℝ}
  {p : Nat.Primes} {g : Gal(K/ℚ)} {A : Type} {f : B → A → E → ℕ}
  {P₀ : LeafPeriod u f p g} (hw : P₀.Fits r)
  (hs : ∀ e, (u e).lo < (u e).hi) (hv : Period.Arch.DisjointTags u)
  (hn : ∀ e : Station.Spots r E, Station.pane u s hω e ≤ V)
  (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ U) (hd : ∀ a, 0 ≤ d a)
  (hh : ∀ a, d a + U ≤ H₀) (hh' : ∀ a, d a + U ≤ H)
  (hp : ∀ i k, M.rank i < M.rank k → lifted U t r i ≤ t k)
  (hdv : ‖(NumberField.discr K : ℂ_[v.resPrime])‖ = 1) (hb : 2*r ≤ b₀.n)
  (hq : ∀ k e, q k e ≤ r) (hc : m.Coprime v.resPrime.val)
  (hZ : log m ≤ Z) (hx : ∀ a z y, |coord β y (line M c R a z)| ≤ exp Z)
  (hz : ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (Z-log m))

def netRow (r : ℕ) (D Z : ℝ) (i : B) :=
  (lifted U t r i - t i) * (D*(Z-log m+log 7) - (Fintype.card (Fin (r^2)):ℝ)*M.dst u q i)

def whole (r : ℕ) :=
  collected M c R L m H d U t u q s hω T C (univ : Finset (Fin (r^2)))

include hw hs hv hn ht hu hd hh hh' hp hdv hb hq hc hZ hx hz

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
theorem settle_at [NeZero (r^2)] (old : Read L.series (fun _ => env R))
    (ho : whole M c R L m H d U t u q s hω T C r ≤ old) (a : B × Site B J b) :
    (old ⊔ Read.tap (up (d a.2.1 + lifted U t r a.1)) (fun _ => line M c R a)).cost ≤
      old.cost + Asymptotic.const L.U
        (I.mass * netRow M m U t u q r (Fintype.card Y) Z a.1) := by
  have he := lifted_le (r := r) U t a.1 (hu a.1)
  have h₀ : 0 ≤ d a.2.1+t a.1 := add_nonneg (hd _) (ht _)
  have h₁ : d a.2.1+t a.1 ≤ d a.2.1+lifted U t r a.1 := add_le_add le_rfl he.1
  have h₂ : d a.2.1+lifted U t r a.1 ≤ d a.2.1+U := add_le_add le_rfl he.2
  have h₃ : floorRead M c R L m H d t ≤ old := le_sup_left.trans ho
  have h₄ : Read.tap (up (d a.2.1+t a.1)) (fun _ => line M c R a) ≤ old := by
    refine Read.le_iff.mpr fun W x h => ?_
    exact World.sees_tap.mpr ⟨h.assigns,((Join.raise_iff _ _ _ h.assigns).mp (h.mono h₃)).2 a⟩
  have h₅ : Read.tap (up (d a.2.1+lifted U t r a.1))
      (fun _ y => modO m (line M c R a y)) ≤ old := by
    refine lower_tap (h₂.trans (hh' _)) (Read.le_iff.mpr fun W x h => ?_)
    have h₆ := ((Join.raise_iff _ _ _ h.assigns).mp (h.mono h₃)).1
    exact World.sees_tap.mpr ⟨h.assigns,from_raw M c R L m H h₆ a⟩
  have h₆ : 1 ≤ r := by have := hw.min; omega
  have h₇ := Terminal.row (P := m) (I := I) (R := Z)
    β old (line M c R a) T C (Station.used M q r a.1)
    (Station.branchAt u v) (Station.pane u s hω) (Station.orderAt M q a.1)
    hdv h₆ hb (fun e _ => Station.order_le M q hq _ e) (fun e _ => hn e)
    (Station.pane_apart s hω hs hw hv v _) h₀ h₁ (h₂.trans (hh _))
    (NeZero.pos m) hc hZ (typed_line M c R a) (hx a) hz h₄ h₅
    (fun W x hx' => collected_slots M c R L m H d U t u q s hω T C ht hu hd hp a (hx'.mono ho))
  rw [Station.earned s hω hs M q,add_sub_add_left_eq_sub,mul_assoc I.mass] at h₇
  exact h₇

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1650000 in
theorem settle_all [NeZero (r^2)] :
    (floorRead M c R L m H d (lifted U t r)).cost ≤
      (whole M c R L m H d U t u q s hω T C r).cost + Asymptotic.const L.U
        (∑ a : B × Site B J b, I.mass * netRow M m U t u q r (Fintype.card Y) Z a.1) := by
  let base := whole M c R L m H d U t u q s hω T C r
  let top (a : B × Site B J b) : Read L.series (fun _ => env R) :=
    Read.tap (up (d a.2.1 + lifted U t r a.1)) (fun _ => line M c R a)
  have hf : (prepaid R m H).read L ≤ base := le_sup_left.trans le_sup_left
  refine (Read.cost_mono (sup_le_sup hf (le_refl (univ.sup top)))).trans ?_
  exact read_all base top (fun _ => 0) _ (fun old ho a _ =>
    settle_at M c R L m H d U t u q s hω T C β hw hs hv hn ht hu hd hh hh'
      hp hdv hb hq hc hZ hx hz old ho a)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)
  {r : ℕ} (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  {P : Prism v.resPrime K} {b₀ : Budget v.resPrime}
  (T : Frame L.series P b₀) {V : Band} {H₀ : ℝ} (C : Chart b₀ κ V H₀)

theorem average_compare {ι : Type} {w : Ultrafilter ι} {Z : Type} [Fintype Z]
    (x y p : Z → Asymptotic w) (z b a fee : Asymptotic w)
    (h : ∀ j, x j + y j + z ≤ p j)
    (hm : (Fintype.card Z:ℝ) • a ≤ ∑ j, y j)
    (hf : b ≤ a + fee) :
    (∑ j, (x j + b + z)) ≤ ∑ j, (p j + fee) := by
  have he : (∑ _ : Z, a) ≤ ∑ j, y j := by
    simpa only [sum_const,card_univ,Nat.cast_smul_eq_nsmul] using hm
  calc
    _ ≤ ∑ j, (x j + (a + fee) + z) :=
      sum_le_sum fun j _ => add_le_add (add_le_add le_rfl hf) le_rfl
    _ = ∑ j, (x j + a + z + fee) := sum_congr rfl fun j _ => by abel
    _ ≤ ∑ j, (x j + y j + z + fee) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add le_rfl he) le_rfl) le_rfl
    _ ≤ _ := sum_le_sum fun j _ => add_le_add (h j) le_rfl

open Real (log exp)

def rowBill (r : ℕ) (D Z : ℝ) (i : B) :=
  (lifted U t r i-t i) * (D*(Z-log m+log 7)) - (U-t i)*M.dst u q i

theorem row_balance [NeZero (r^2)] (D Z : ℝ) (i : B) :
    netRow M m U t u q r D Z i = rowBill M m U t u q r D Z i := by
  have hc : (Fintype.card (Fin (r^2)):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold netRow rowBill lifted Extra.raised
  rw [add_sub_cancel_left,mul_sub,← mul_assoc ((U - t i) / _) (Fintype.card (Fin (r^2)):ℝ),div_mul_cancel₀ _ hc]

def totalBill (r : ℕ) (D Z : ℝ) :=
  (Fintype.card (Site B J b) : ℝ) * I.mass * ∑ i, rowBill M m U t u q r D Z i

theorem bill_sum [NeZero (r^2)] (D Z : ℝ) :
    (∑ a : B × Site B J b, I.mass * netRow M m U t u q r D Z a.1) =
      totalBill (I := I) (J := J) (b := b) M m U t u q r D Z := by
  rw [totalBill,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ _ : Site B J b, I.mass * netRow M m U t u q r D Z i) = _
  rw [sum_const,card_univ,nsmul_eq_mul,row_balance,mul_assoc]

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ)
  {r : ℕ} (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  {P : Prism v.resPrime K} {b₀ : Budget v.resPrime}
  (T : Frame L.series P b₀) {V : Band} {H₀ : ℝ} (C : Chart b₀ κ V H₀)

open Real (exp log)
variable {Y : Type} [Fintype Y] (β : Module.Basis Y ℤ (𝓞 K)) {Z : ℝ}
  {p : Nat.Primes} {g : Gal(K/ℚ)} {A : Type} {f : B → A → E → ℕ}
  {P₀ : LeafPeriod u f p g} (hw : P₀.Fits r)
  (hs : ∀ e, (u e).lo < (u e).hi) (hv : Period.Arch.DisjointTags u)
  (hn : ∀ e : Station.Spots r E, Station.pane u s hω e ≤ V)
  (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ U) (hd : ∀ a, 0 ≤ d a)
  (hh : ∀ a, d a + U ≤ H₀) (hh' : ∀ a, d a + U ≤ H)
  (hp : ∀ i k, M.rank i < M.rank k → lifted U t r i ≤ t k)
  (hdv : ‖(NumberField.discr K : ℂ_[v.resPrime])‖ = 1) (hb : 2*r ≤ b₀.n)
  (hq : ∀ k e, q k e ≤ r) (hc : m.Coprime v.resPrime.val)
  (hZ : log m ≤ Z) (hx : ∀ a z y, |coord β y (line M c R a z)| ≤ exp Z)
  (hz : ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (Z-log m))

include C hw hs hv hn ht hu hd hh hh' hp hdv hb hq hc hZ hx hz in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 7600 in
theorem batch_price [L.WindowLaws] [NeZero (r^2)]
    (G : Fin (r^2) → (B ⊕ B) × (J → Row B) → Pack K b I)
    (he : ∀ j, middlePack (G j) = R) (hmark : ∀ j, markedHere (G j) H u q s hω j)
    (hr : Ready T) (hl : l.Coprime v.resPrime.val) :
    (∑ j : Fin (r^2), ((aboveRead M c (currentPack (G j)) L m H d U).cost +
      (floorRead M c R L m H d (lifted U t r)).cost + (aboveRead M c R L m H d U).cost)) ≤
      ∑ j : Fin (r^2), ((readRows M c (G j) R L m H d l U t (fun a => d a+U)).cost +
        Asymptotic.const L.U (totalBill (I := I) (J := J) (b := b) M m U t u q r (Fintype.card Y) Z)) := by
  have ha := aggregate M c R L m H d U t u q s hω T C hn ht hu hd hh
  have hf := settle_all M c R L m H d U t u q s hω T C β hw hs hv hn ht hu hd hh hh'
    hp hdv hb hq hc hZ hx hz
  rw [bill_sum] at hf
  refine average_compare _ _ _ _ _ _ _ ?_ ha hf
  intro j
  have ho (i k) (hik : M.rank i < M.rank k) : t i ≤ t k :=
    (lifted_le (r := r) U t i (hu i)).1.trans (hp i k hik)
  have hc' := charge_one M c (G j) R L m H d l U t u q s hω T C j (hmark j) hr
    (fun k e => (Nat.mul_le_mul_left 2 (hq k e)).trans hb) hl ht hu ho hd hh'
  rw [he j] at hc'
  exact hc'

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBRowGain

section FileGBMelt
/-!
# 通过纯试验返回同一冷价

只在真实模型内部比较额外读数。跨模型转移的两侧都是预先固定的纯试验，
因而乘积公式单处界足以使尺度误差趋于零。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open scoped Classical BigOperators Topology

variable {K : Type} [Field K] [NumberField K]

structure Priced (f : TestPrice K → ℝ) : Prop where
  linear : TestPrice.Aff f
  limit (P : PriceSystem K) (v : FinPlace K) :
    Tendsto (fun κ => f (P.W v κ)) (𝓝[>] (0:ℝ)) (𝓝 (f P.C))

namespace Priced
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {f g : TestPrice K → ℝ}

theorem cost {t : Test K A} (ht : t.Pure) : Priced (fun Ξ => Ξ.cost t) := by
  refine ⟨.cost t,fun P v => ?_⟩
  have hc : Continuous (fun κ : ℝ => P.C.cost t - κ*(t.fee / v.place.weight)) := by fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_mul,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact sub_le_comm.mp (P.pf_single v hκ ht)
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact P.dom v hκ ht

theorem fixed (a : ℝ) : Priced (K := K) (fun _ => a) :=
  ⟨.const a,fun _ _ => tendsto_const_nhds⟩

theorem combine (hf : Priced f) (hg : Priced g) :
    Priced (fun Ξ => f Ξ + g Ξ) :=
  ⟨hf.linear.add hg.linear,fun P v => (hf.limit P v).add (hg.limit P v)⟩

theorem total {Z : Type} (s : Finset Z) (f : Z → TestPrice K → ℝ)
    (h : ∀ i ∈ s, Priced (f i)) : Priced (fun Ξ => ∑ i ∈ s, f i Ξ) :=
  ⟨TestPrice.Aff.sum s (f := fun Ξ i => f i Ξ) (fun i hi => (h i hi).linear),
    fun P v => tendsto_finsetSum s fun i hi => (h i hi).limit P v⟩

theorem close (hf : Priced f) (hg : Priced g) (P : PriceSystem K) (v : FinPlace K)
    (h : ∀ κ : ℝ, 0 < κ → ∀ L : ScaledModel v κ, f L.testPrice ≤ g L.testPrice) :
    f P.C ≤ g P.C := by
  apply le_of_tendsto_of_tendsto (hf.limit P v) (hg.limit P v)
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact (P.W_transfer v hκ).le hf.linear hg.linear (h κ hκ)

end Priced
end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum Divide
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators Topology

variable {K B J J' Z : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Fintype Z]
  {b : ℕ} {I : Sector} (M : Mixer B) (c : J → ℕ)
  (R : B × (J → Row B) → Pack K b I) (m : ℕ) [NeZero m] (H : ℝ)
  (d : (J → Row B) → ℝ) (t : B → ℝ)
  (v : FinPlace K) {κ : ℝ} (L : ScaledModel v κ)

def rowCost (Ξ : TestPrice K) :=
  ∑ z, Ξ.cost (finish M c (per R z) m H (fun i => d i+t z))

theorem rowCost_priced (h : ∀ z, (R z).all.Pure) :
    Priced (rowCost M c R m H d t) :=
  Priced.total univ (fun z Ξ => Ξ.cost (finish M c (per R z) m H (fun i => d i+t z)))
    (fun z _ => Priced.cost (finish_pure M c (per R z) m H _ (fun i => h (z,i))))

theorem const_rows :
    Asymptotic.const L.U (rowCost M c R m H d t L.testPrice) =
      (floorRead M c R L m H d t).cost := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  rw [floor_cost,rowCost,map_sum]
  exact sum_congr rfl fun z _ => L.const_testPrice _

theorem const_above (U : ℝ) :
    Asymptotic.const L.U (rowCost M c R m H d (fun _ => U) L.testPrice) =
      (aboveRead M c R L m H d U).cost := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  rw [above_cost,rowCost,map_sum]
  exact sum_congr rfl fun z _ => L.const_testPrice _

variable (e : Row B × (J → Row B) ≃ (J' → Row B))
  (F : Z → (J' → Row B) → Pack K b I) (c' : Z → J' → ℕ) (l : Z → ℕ)
  (U : ℝ) (a : B → ℝ) (g : (J' → Row B) → ℝ) (fee : ℝ)

def frontCost (j : Z) (Ξ : TestPrice K) :=
  rowCost M c (currentPack (first e (F j))) m H d (fun _ => U) Ξ +
    rowCost M c R m H d a Ξ + rowCost M c R m H d (fun _ => U) Ξ

def grossCost (j : Z) (Ξ : TestPrice K) := Ξ.cost (finish M (c' j) (F j) m H g) + fee

theorem quote_front (hf : ∀ j k, (F j k).all.Pure) (hr : ∀ k, (R k).all.Pure) (j : Z) :
    Priced (frontCost M c R m H d e F U a j) :=
  ((rowCost_priced M c (currentPack (first e (F j))) m H d (fun _ => U)
    (fun k => hf j (e (inl k.1,k.2)))).combine (rowCost_priced M c R m H d a hr)).combine
    (rowCost_priced M c R m H d (fun _ => U) hr)

theorem quote_gross (hf : ∀ j k, (F j k).all.Pure) (j : Z) :
    Priced (grossCost M m H F c' g fee j) :=
  (Priced.cost (finish_pure M (c' j) (F j) m H g (hf j))).combine (.fixed fee)

theorem transfer_sum (Ω : PriceSystem K)
    (hf : ∀ j k, (F j k).all.Pure) (hr : ∀ k, (R k).all.Pure)
    (hv : ∀ j, last e (F j) = R)
    (hc : ∀ j, Applied (K := K) M c e (c' j) (l j))
    (hg : ∀ y i, g (e (y,i)) = topAt d U t (fun k => d k+U) i y)
    (h : ∀ {κ : ℝ}, 0 < κ → ∀ (L : ScaledModel v κ) [L.WindowLaws],
      (∑ j, ((aboveRead M c (currentPack (first e (F j))) L m H d U).cost +
        (floorRead M c R L m H d a).cost + (aboveRead M c R L m H d U).cost)) ≤
        ∑ j, ((readRows M c (first e (F j)) R L m H d (l j) U t (fun i => d i+U)).cost +
          Asymptotic.const L.U fee)) :
    (∑ j, frontCost M c R m H d e F U a j Ω.C) ≤ ∑ j, grossCost M m H F c' g fee j Ω.C := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine Priced.close (Priced.total univ _ (fun j _ => quote_front M c R m H d e F U a hf hr j))
    (Priced.total univ _ (fun j _ => quote_gross M m H F c' g fee hf j)) Ω v ?_
  intro κ hκ A
  rw [← Asymptotic.const_le (u := A.U),map_sum,map_sum]
  refine le_trans ?_ ((h hκ A).trans ?_)
  · refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [frontCost,map_add,map_add,const_above,const_rows,const_above]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  have he := real_cost M c e (F j) (c' j) A m H d (l j) U t (fun i => d i+U) (hc j) g hg
  rw [hv j] at he
  rw [grossCost,map_add,A.const_testPrice,he]

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum Divide
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators Topology

open Goldbach.Cubic Goldbach.Cubic.Period.Family
open Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open Real (exp log)

variable {K B E J J' Y A : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  [Fintype Y] {b : ℕ} {I : Sector} {r : ℕ} [NeZero (r^2)]
  {p : Nat.Primes} {σ : Gal(K/ℚ)} {f : B → A → E → ℕ}
  (M : Mixer B) (c : J → ℕ) (R : B × (J → Row B) → Pack K b I)
  (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ) (t : B → ℝ)
  (v : FinPlace K) (e : Row B × (J → Row B) ≃ (J' → Row B))
  (F : Fin (r^2) → (J' → Row B) → Pack K b I) (c' : Fin (r^2) → J' → ℕ)
  (l : ℕ) (U : ℝ) (g : (J' → Row B) → ℝ)
  (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ) (s : ℕ) {ω : ℝ} (hω : 0 < ω)
  (β : Module.Basis Y ℤ (𝓞 K)) {Z : ℝ} {P₀ : LeafPeriod u f p σ}

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8200 in
theorem joint_gain (Ω : PriceSystem K)
    (hf : ∀ j k, (F j k).all.Pure) (hr : ∀ k, (R k).all.Pure)
    (hv : ∀ j, last e (F j) = R) (hmid : ∀ j, middlePack (first e (F j)) = R)
    (hmark : ∀ j, markedHere (first e (F j)) H u q s hω j)
    (hc : ∀ j, Applied (K := K) M c e (c' j) l)
    (hg : ∀ y i, g (e (y,i)) = topAt d U t (fun k => d k+U) i y)
    (hw : P₀.Fits r) (hs : ∀ i, (u i).lo < (u i).hi) (htags : Period.Arch.DisjointTags u)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ U) (hd : ∀ a, 0 ≤ d a)
    (hh : ∀ a, d a + U ≤ H)
    (hp : ∀ i k, M.rank i < M.rank k → lifted U t r i ≤ t k)
    (hdv : ‖(NumberField.discr K : ℂ_[v.resPrime])‖ = 1) (hq : ∀ k i, q k i ≤ r)
    (hcop : m.Coprime v.resPrime.val) (hlcop : l.Coprime v.resPrime.val)
    (hZ : log m ≤ Z) (hx : ∀ a z y, |coord β y (line M c R a z)| ≤ exp Z)
    (hz : ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (Z-log m))
    (hprime : exp ((r:ℝ)^7) ≤ v.resPrime.val) (hH : 0 ≤ H) :
    (∑ j, frontCost M c R m H d e F U (lifted U t r) j Ω.C) ≤
      ∑ j, grossCost M m H F c' g
        (totalBill (I := I) (J := J) (b := b) M m U t u q r (Fintype.card Y) Z) j Ω.C := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine transfer_sum M c R m H d t v e F c' (fun _ => l) U (lifted U t r) g _
    Ω hf hr hv hc hg ?_
  intro κ hk L hL
  let V := (P₀.hull r).scale (Station.anchor r s ω) (Station.anchor_pos r s hω)
  have hn : ∀ i : Station.Spots r E, Station.pane u s hω i ≤ V :=
    Station.pane_below s hω hs hw
  obtain ⟨labs,av⟩ := Jets.all_places K
  obtain ⟨b₀,T,hT,he,_,hb⟩ := Jets.available (av v) L hk (need κ V H) 0 (2*r)
  let C : Chart b₀ κ V H :=
    ⟨hk,hw.fits_hull (Station.anchor_pos r s hω) hprime,hH,he⟩
  exact batch_price M c R L m H d l U t u q s hω T C β hw hs htags hn ht hu hd hh hh
    hp hdv hb hq hcop hZ hx hz (fun j => first e (F j)) hmid hmark hT hlcop

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBMelt

section FileGBSharedRead
/-!
# 成对延长整批前缀

逐个底行用同一组前缀和同一批混合读数。每个补充探针只需
在该行同时看到两个储备，无须另设行之间的独立性条件。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (n : ℕ) [NeZero n] {E : Type} [Fintype E] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {r j : ℕ} {ρ : ℝ} {δ : B → ℝ}
  (G : Schedule.Layout M ρ r j δ)
  (u : Site B J b → E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (hk : 0 < κ) (a : Site B J b → ℝ)
  (P : ∀ i, Schedule.Both M G (u i) q L hk (.full I) (d i.1) H 2 m n (a i))
open Goldbach.Cubic.Period.Family

set_option maxHeartbeats 1100000 in
theorem grab_one (hu : 0 ≤ G.U)
    (x : W.Val (fun _ => Domain F × Domain R)) (y : W.Val (fun _ => Domain R))
    (hx : W.Sees (readRows M c F R L m H d (2^j) G.U G.t d) x)
    (hy : W.Sees (paid M c R L m H d) y)
    (hm : ∀ i k, markedOn (u i) (q k) L W (.full I) hk H (sourceRows M c F R L W x i (inl k))) (i : Site B J b) :
    FlagOverlap.Gets W (.full I) (d i.1) (P i).probe
      (FlagOverlap.reduceTuple n W (storeRows M c F R L W x y i)) := by
  obtain ⟨hf,hz,_,_⟩ := observations M c F R L m H d (2^j) G.U G.t d hx
  obtain ⟨hp,hb⟩ := (paid_iff M c R L m H d hz.assigns).mp hz
  obtain ⟨hq,hr⟩ := (paid_iff M c R L m H d hy.assigns).mp hy
  refine (P i).supplied (x := sourceRows M c F R L W x i)
    (y := storeRows M c F R L W x y i) ?_ ?_ ?_ ?_ (hm i)
    (test_rows M c F R L m H d (2^j) G.U G.t hx y i)
  · intro k
    exact exact_tap L (typed_line M c F (k,i)) hf.assigns
      (front_base M c F R L m H d (2^j) G.U G.t G.bot hu hx i k)
  · rintro (k|k)
    · exact exact_tap L (typed_line M c R (k,i)) hp.assigns (hb (k,i))
    · exact exact_tap L (typed_line M c R (k,i)) hq.assigns (hr (k,i))
  · exact fun k => prior_tap M c L m H F hf (k,i)
  · rintro (k|k)
    · exact prior_tap M c L m H R hp (k,i)
    · exact prior_tap M c L m H R hq (k,i)


set_option maxHeartbeats 1100000 in
theorem grab (hu : 0 ≤ G.U)
    (x : W.Val (fun _ => Domain F × Domain R)) (y : W.Val (fun _ => Domain R))
    (hx : W.Sees (readRows M c F R L m H d (2^j) G.U G.t d) x)
    (hy : W.Sees (paid M c R L m H d) y)
    (hm : ∀ i k, markedOn (u i) (q k) L W (.full I) hk H (sourceRows M c F R L W x i (inl k))) :
    W.Sees (listenAll (fun i => (P i).probe) (twins M c R n)
      ((env R).prod (env R)) (fun i => d i.1)) (fun i w => ((x i w).2,y i w)) := by
  obtain ⟨hf,hz,_,_⟩ := observations M c F R L m H d (2^j) G.U G.t d hx
  have hw : W.Assigns (fun _ => (env R).prod (env R)) (fun i w => ((x i w).2,y i w)) :=
    World.assigns_prod.mpr ⟨hz.assigns,hy.assigns⟩
  refine (listenAll_iff (E := (env R).prod (env R)) (L := L.series)
    (K := K) (X := Domain R × Domain R) (B := B ⊕ B) (D := Site B J b)
    (I := I) (z := n) (P := fun i => (P i).probe)
    (d := fun i => d i.1) (f := twins M c R n) (twins_typed M c R n) hw).mpr fun i => ?_
  have he : (fun s w => twins M c R n i ((x s w).2,y s w)) =
      FlagOverlap.reduceTuple n W (storeRows M c F R L W x y i) := by
    funext s w k
    cases k <;> rfl
  rw [he]
  exact grab_one M c F R L m H d n G u q hk a P hu x y hx hy hm i

include P in
set_option maxHeartbeats 1450000 in
theorem debit (hu : 0 ≤ G.U) (hh : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ H)
    (hz : m ∣ n)
    (hm : ∀ {W : World L.series} (x : W.Val (fun _ => Domain F × Domain R)),
      W.Sees (readRows M c F R L m H d (2^j) G.U G.t d) x →
      ∀ i k, markedOn (u i) (q k) L W (.full I) hk H (sourceRows M c F R L W x i (inl k))) :
    (readRows M c F R L m H d (2^j) G.U G.t (fun i => d i + G.U)).cost +
        ((paid M c R L n H d).cost + (paid M c R L n H d).cost) ≤
      (readRows M c F R L m H d (2^j) G.U G.t d).cost + (paid M c R L m H d).cost +
        (paid M c R L m H (fun i => d i+G.U)).cost +
          Asymptotic.const L.U (I.mass*
            (Fintype.card (Site B J b)*Small.extra K (B ⊕ B) H m n - ∑ i, a i)) := by
  have hf := double_price M c R L m H d n (fun i => (P i).probe) a hh hd
    (fun i => (P i).ceil) hz (fun i => (P i).gain)
  refine Join.separate ((prepaid F m H).read L) ((prepaid R m H).read L)
    (difference M c F (2^j)) (side M c F) (line M c R)
    (fun a => d a.2.1+G.U) (fun a => d a.2.1+G.t a.1) (fun a => d a.2.1)
    ?_ hf
  intro W s hs hy
  let x := fun i w => ((s i w).1,(s i w).2.1)
  exact grab M c F R L m H d n G u q hk a P hu x (fun i w => (s i w).2.2) hs hy (hm x hs)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBSharedRead

section FileGBShareFee
/-!
# 保留前缀可见的共同底

不同张量行可以有不同底高。保留它们的公共下界 D₀，
使两份储备在相邻模数间的差价只按 H−D₀ 计算。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open FlagOverlap (Gets)
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X A : Type} [Finite X] [Nonempty X] [Finite A] [AddCommGroup A]
  {E : Env X} {I : Sector} {d H : ℝ}

variable {K B : Type} [Field K] [NumberField K] [Fintype B]
  {m z : ℕ} [NeZero m] [NeZero z] {a : ℝ}


theorem complete_floor {D₀ : ℝ} (P : BProbe L I (fun _ => B → ModO K z)) {f : X → B → ModO K z}
    (hf : E.Typed I f) (hh : D₀ ≤ d) (hd : d ≤ H) (hp : P.Ceil (H-d)) (hz : m ∣ z)
    (ha : a ≤ P.cap - Fintype.card B*((H-d)*(Module.finrank ℚ K*log m))) :
    (Read.tap (up H) (fun _ => f) : Read L (fun _ => E)).UB (listen E d P f)
      (Asymptotic.const u (I.mass*(extra K B (H-D₀) m z-a))) := by
  refine (listen_rest P hf hd hp).weaken (Asymptotic.const_le.mpr
    (mul_le_mul_of_nonneg_left ?_ I.mass_pos.le))
  rw [Nat.card_fun,ModO.card,Nat.cast_pow,Nat.cast_pow,Real.log_pow,
    Real.log_pow,Nat.card_eq_fintype_card,extra]
  have hl : log m ≤ log z := Real.log_le_log
    (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos z) hz))
  have hu := mul_nonneg (Nat.cast_nonneg (Fintype.card B) : 0 ≤ (Fintype.card B:ℝ))
    (mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg (Nat.cast_nonneg (Module.finrank ℚ K)) (sub_nonneg.mpr hl)))
  linarith only [ha,hu]

end Goldbach.Arithmetic.Small
end

noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open FlagOverlap (Gets)
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K B D X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype B] [Fintype D] {E : Env X} {I : Sector} {d a : D → ℝ} {H : ℝ}
  {m z : ℕ} [NeZero m] [NeZero z]
  (P : D → BProbe L I (fun _ => B → ModO K z)) (f : D → X → B → ModO K z)

theorem finish_floor {D₀ : ℝ} (hf : ∀ i, E.Typed I (f i)) (hh : ∀ i, D₀ ≤ d i)
    (hd : ∀ i, d i ≤ H) (hp : ∀ i, (P i).Ceil (H-d i)) (hz : m ∣ z)
    (ha : ∀ i, a i ≤ (P i).cap -
      Fintype.card B*((H-d i)*(Module.finrank ℚ K*Real.log m))) :
    (Join.rows E f (fun _ => H) : Read L (fun _ => E)).UB (listenAll P f E d)
      (Asymptotic.const u (I.mass*(Fintype.card D*extra K B (H-D₀) m z - ∑ i, a i))) := by
  have hs : I.mass*(Fintype.card D*extra K B (H-D₀) m z - ∑ i, a i) =
      ∑ i, I.mass*(extra K B (H-D₀) m z - a i) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [hs,map_sum]
  exact Read.ub_finset_sup (d := univ) fun i _ =>
    complete_floor (P i) (hf i) (hh i) (hd i) (hp i) hz (ha i)

end Goldbach.Arithmetic.Small
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B D J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype D] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (F : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)

variable (n : ℕ) [NeZero n]

theorem double_floor {D₀ : ℝ}
    (P : Site B J b → BProbe L.series I (fun _ => B ⊕ B → ModO K n)) (a : Site B J b → ℝ)
    (hh : ∀ i, D₀ ≤ d i) (hd : ∀ i, d i ≤ H)
    (hp : ∀ i, (P i).Ceil (H-d i.1)) (hz : m ∣ n)
    (ha : ∀ i, a i ≤ (P i).cap -
      Fintype.card (B ⊕ B)*((H-d i.1)*(Module.finrank ℚ K*Real.log m))) :
    (Small.both (paid M c F L n H d)).UB (Small.both (paid M c F L m H d) ⊔
      listenAll P (twins M c F n) ((env F).prod (env F)) (fun i => d i.1))
      (Asymptotic.const L.U (I.mass*
        (Fintype.card (Site B J b)*Small.extra K (B ⊕ B) (H-D₀) m n - ∑ i, a i))) := by
  have h := finish_floor (D₀ := D₀) (K := K) (B := B ⊕ B) (D := Site B J b) (E := (env F).prod (env F))
    (I := I) (L := L.series) (a := a) (H := H) (m := m) (z := n)
    (d := fun i : Site B J b => d i.1) P (twins M c F n) (twins_typed M c F n)
    (fun i => hh i.1) (fun i => hd i.1) hp hz ha
  exact (h.sup_left _).mono (double_read M c F L m H d n) le_rfl

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (n : ℕ) [NeZero n] {E : Type} [Fintype E] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {r j : ℕ} {ρ : ℝ} {δ : B → ℝ}
  (G : Schedule.Layout M ρ r j δ)
  (u : Site B J b → E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (hk : 0 < κ) (a : Site B J b → ℝ)
  (P : ∀ i, Schedule.Both M G (u i) q L hk (.full I) (d i.1) H 2 m n (a i))
open Goldbach.Cubic.Period.Family

include P in
set_option maxHeartbeats 1450000 in
theorem debit_floor {D₀ : ℝ} (hu : 0 ≤ G.U) (hh : ∀ i, D₀ ≤ d i) (hd : ∀ i, d i ≤ H)
    (hz : m ∣ n)
    (hm : ∀ {W : World L.series} (x : W.Val (fun _ => Domain F × Domain R)),
      W.Sees (readRows M c F R L m H d (2^j) G.U G.t d) x →
      ∀ i k, markedOn (u i) (q k) L W (.full I) hk H (sourceRows M c F R L W x i (inl k))) :
    (readRows M c F R L m H d (2^j) G.U G.t (fun i => d i + G.U)).cost +
        ((paid M c R L n H d).cost + (paid M c R L n H d).cost) ≤
      (readRows M c F R L m H d (2^j) G.U G.t d).cost + (paid M c R L m H d).cost +
        (paid M c R L m H (fun i => d i+G.U)).cost +
          Asymptotic.const L.U (I.mass*
            (Fintype.card (Site B J b)*Small.extra K (B ⊕ B) (H-D₀) m n - ∑ i, a i)) := by
  have hf := double_floor M c R L m H d n (fun i => (P i).probe) a hh hd
    (fun i => (P i).ceil) hz (fun i => (P i).gain)
  refine Join.separate ((prepaid F m H).read L) ((prepaid R m H).read L)
    (difference M c F (2^j)) (side M c F) (line M c R)
    (fun a => d a.2.1+G.U) (fun a => d a.2.1+G.t a.1) (fun a => d a.2.1)
    ?_ hf
  intro W s hs hy
  let x := fun i w => ((s i w).1,(s i w).2.1)
  exact grab M c F R L m H d n G u q hk a P hu x (fun i w => (s i w).2.2) hs hy (hm x hs)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

/-!
# 同一个有限地模型上给真实的两类顶高定价

两端的首行只有储备高度改变。两份储备的模数同步增加，
各探针可以因模型而异，折扣下界在模型转移前统一。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset
open scoped Classical BigOperators

variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y]
  [Nonempty X] [Nonempty Y] {A : Env X} {B : Env Y} {v : FinPlace K} {κ : ℝ}
  {Ξ : TestPrice K}

theorem transfer_fee (hΞ : Ξ.At v κ) (F G : Test K A) (P Q R : Test K B)
    (k : ℕ) (e : ℝ)
    (h : ∀ (L : ScaledModel v κ) [L.WindowLaws],
      (F.read L).cost + (k • (P.read L).cost + k • (P.read L).cost) ≤
        (G.read L).cost + k • (Q.read L).cost + k • (R.read L).cost +
          Asymptotic.const L.U e) :
    Ξ.cost F + (k*Ξ.cost P + k*Ξ.cost P) ≤
      Ξ.cost G + k*Ξ.cost Q + k*Ξ.cost R + e := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  have hu := TestPrice.Aff.const_mul (k:ℝ) (TestPrice.Aff.cost P)
  have hv := TestPrice.Aff.const_mul (k:ℝ) (TestPrice.Aff.cost Q)
  have hw := TestPrice.Aff.const_mul (k:ℝ) (TestPrice.Aff.cost R)
  refine hΞ.le ((TestPrice.Aff.cost F).add (hu.add hu))
    ((((TestPrice.Aff.cost G).add hv).add hw).add (.const e)) fun L => ?_
  change L.testPrice.cost F + (k*L.testPrice.cost P+k*L.testPrice.cost P) ≤
    L.testPrice.cost G + k*L.testPrice.cost Q + k*L.testPrice.cost R + e
  rw [← Asymptotic.const_le (u := L.U)]
  simp only [← nsmul_eq_mul,map_add,map_nsmul,L.const_testPrice]
  exact h L

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  {J' : Type} [Fintype J'] [DecidableEq J']
  (e : Row B × (J → Row B) ≃ (J' → Row B))
  (F : (J' → Row B) → Pack K b I) (c' : J' → ℕ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (n : ℕ) [NeZero n] {E : Type} [Fintype E] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {r j : ℕ} {ρ : ℝ} {δ : B → ℝ}
  (G : Schedule.Layout M ρ r j δ)
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (hk : 0 < κ) (a : ℝ) (R : (J → Row B) → Pack K b I)
  (g g' : (J' → Row B) → ℝ) (D₀ : ℝ)
open Divide

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1350000 in
theorem same_meter [L.WindowLaws]
    (P : ∀ i, Schedule.Both M G u q L hk (.full I) (d i) H 2 m n a)
    (ht : Applied (K := K) M c e c' (2^j))
    (hg : ∀ y i, g (e (y,i)) = topAt d G.U G.t (fun z => d z+G.U) i y)
    (hg' : ∀ y i, g' (e (y,i)) = topAt d G.U G.t d i y)
    (hr : ∀ z i, last e F (z,i) = R i)
    (hm : ∀ k i, (first e F (inl k,i)).Marks u (q k) (fun D => D.scale κ hk) H)
    (hu : 0 ≤ G.U) (hh : ∀ i, D₀ ≤ d i) (hd : ∀ i, d i ≤ H) (hz : m ∣ n) :
    ((finish M c' F m H g).read L).cost +
        (Fintype.card B • ((finish M c R n H d).read L).cost +
          Fintype.card B • ((finish M c R n H d).read L).cost) ≤
      ((finish M c' F m H g').read L).cost + Fintype.card B • ((finish M c R m H d).read L).cost +
        Fintype.card B • ((finish M c R m H (fun i => d i+G.U)).read L).cost +
          Asymptotic.const L.U (I.mass*(Fintype.card (Site B J b)*(Small.extra K (B ⊕ B) (H-D₀) m n-a))) := by
  have h := debit_floor M c (first e F) (last e F) L m H d n G (fun _ => u) q hk (fun _ => a)
    (fun i => P i.1) hu hh hd hz (by
      intro W x hx i k
      have he := (observations M c (first e F) (last e F) L m H d (2^j) G.U G.t d hx).1
      exact line_marks M c (first e F) L m H u q hk hm he i k)
  have hs : (∑ _ : Site B J b, a) = Fintype.card (Site B J b)*a := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [real_cost M c e F c' L m H d (2^j) G.U G.t _ ht g hg,
    real_cost M c e F c' L m H d (2^j) G.U G.t d ht g' hg',
    repeat_cost M c R (last e F) L n H d hr,repeat_cost M c R (last e F) L m H d hr,
    repeat_cost M c R (last e F) L m H (fun i => d i+G.U) hr,
    hs,← mul_sub] at h
  exact h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem actual_fee {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (hp : ∀ (L : ScaledModel v κ) [L.WindowLaws], ∀ i,
      Nonempty (Schedule.Both M G u q L hk (.full I) (d i) H 2 m n a))
    (ht : Applied (K := K) M c e c' (2^j))
    (hg : ∀ y i, g (e (y,i)) = topAt d G.U G.t (fun z => d z+G.U) i y)
    (hg' : ∀ y i, g' (e (y,i)) = topAt d G.U G.t d i y)
    (hr : ∀ z i, last e F (z,i) = R i)
    (hm : ∀ k i, (first e F (inl k,i)).Marks u (q k) (fun D => D.scale κ hk) H)
    (hu : 0 ≤ G.U) (hh : ∀ i, D₀ ≤ d i) (hd : ∀ i, d i ≤ H) (hz : m ∣ n) :
    Ξ.cost (finish M c' F m H g) +
        (Fintype.card B*Ξ.cost (finish M c R n H d) +
          Fintype.card B*Ξ.cost (finish M c R n H d)) ≤
      Ξ.cost (finish M c' F m H g') + Fintype.card B*Ξ.cost (finish M c R m H d) +
        Fintype.card B*Ξ.cost (finish M c R m H (fun i => d i+G.U)) +
          I.mass*(Fintype.card (Site B J b)*(Small.extra K (B ⊕ B) (H-D₀) m n-a)) := by
  refine transfer_fee hΞ _ _ _ _ _ _ _ fun L hl => ?_
  exact same_meter M c e F c' L m H d n G u q hk a R g g' D₀
    (fun i => Classical.choice (hp L i)) ht hg hg' hr hm hu hh hd hz

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

/-!
# 公共底给出的两个残差

按前一层体积除，同一新层底费与叶标记抵消。补齐共同底以上的
前缀后，存留一份抬升残差和两份相邻模数残差。
-/
namespace Goldbach.Arithmetic.Small

theorem split_overlap (S V k d h U b p z : ℝ)
    (A B C D E r s x y y' : ℝ)
    (hs : 0 < S) (hv : 0 < V) (he : y' = y + h*p)
    (ha : A + (k*E+k*E) ≤ B + k*C + k*D + V*((k+k)*((h-d)*p)-z)) :
    z - (S*((B-r)/(S*V)-x) - S*((A-r)/(S*V)-x) + k*U*b) ≤
      k*(((D-s)/V-y)-((C-s)/V-y)-U*b) +
        2*k*(((C-s)/V-y)-((E-s)/V-y')-d*p) := by
  rw [he,mul_sub S,mul_sub S,← mul_div_assoc,← mul_div_assoc,
    mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ hs.ne']
  field_simp
  linarith only [ha]

end Goldbach.Arithmetic.Small
end FileGBShareFee

section FileGBMeanFee
/-!
# 逐行保留底高

在各行补齐之前先扣掉该行的已知前缀，求和后才换成含旧行抬升的平均底高。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open FlagOverlap (Gets)
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K B D X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype B] [Fintype D] {E : Env X} {I : Sector} {d a : D → ℝ} {H : ℝ}
  {m z : ℕ} [NeZero m] [NeZero z]
  (P : D → BProbe L I (fun _ => B → ModO K z)) (f : D → X → B → ModO K z)

theorem finish_average {D₀ : ℝ} (hf : ∀ i, E.Typed I (f i))
    (hh : (∑ i, d i) = Fintype.card D * D₀)
    (hd : ∀ i, d i ≤ H) (hp : ∀ i, (P i).Ceil (H-d i)) (hz : m ∣ z)
    (ha : ∀ i, a i ≤ (P i).cap -
      Fintype.card B*((H-d i)*(Module.finrank ℚ K*Real.log m))) :
    (Join.rows E f (fun _ => H) : Read L (fun _ => E)).UB (listenAll P f E d)
      (Asymptotic.const u (I.mass*(Fintype.card D*extra K B (H-D₀) m z - ∑ i, a i))) := by
  have hs : I.mass*(Fintype.card D*extra K B (H-D₀) m z - ∑ i, a i) =
      ∑ i, I.mass*(extra K B (H-d i) m z - a i) := by
    rw [← mul_sum,sum_sub_distrib]
    simp only [extra,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hh]
    ring
  rw [hs,map_sum]
  exact Read.ub_finset_sup (d := univ) fun i _ =>
    complete_floor (D₀ := d i) (P i) (hf i) le_rfl (hd i) (hp i) hz (ha i)

end Goldbach.Arithmetic.Small
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B D J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype D] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (F : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)

variable (n : ℕ) [NeZero n]

theorem double_average {D₀ : ℝ}
    (P : Site B J b → BProbe L.series I (fun _ => B ⊕ B → ModO K n)) (a : Site B J b → ℝ)
    (hh : (𝔼 i, d i) = D₀) (hd : ∀ i, d i ≤ H)
    (hp : ∀ i, (P i).Ceil (H-d i.1)) (hz : m ∣ n)
    (ha : ∀ i, a i ≤ (P i).cap -
      Fintype.card (B ⊕ B)*((H-d i.1)*(Module.finrank ℚ K*Real.log m))) :
    (Small.both (paid M c F L n H d)).UB (Small.both (paid M c F L m H d) ⊔
      listenAll P (twins M c F n) ((env F).prod (env F)) (fun i => d i.1))
      (Asymptotic.const L.U (I.mass*
        (Fintype.card (Site B J b)*Small.extra K (B ⊕ B) (H-D₀) m n - ∑ i, a i))) := by
  have hx : (∑ i : Site B J b, d i.1) = Fintype.card (Site B J b) * D₀ := by
    have hy : (∑ i, d i) = Fintype.card (J → Row B)*D₀ := by
      rw [← hh,← card_univ,card_mul_expect]
    change (∑ i : (J → Row B) × Fin b, d i.1) =
      (Fintype.card ((J → Row B) × Fin b):ℝ)*D₀
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,hy]
    ring
  have h := finish_average (D₀ := D₀) (K := K) (B := B ⊕ B) (D := Site B J b) (E := (env F).prod (env F))
    (I := I) (L := L.series) (a := a) (H := H) (m := m) (z := n)
    (d := fun i : Site B J b => d i.1) P (twins M c F n) (twins_typed M c F n)
    hx (fun i => hd i.1) hp hz ha
  exact (h.sup_left _).mono (double_read M c F L m H d n) le_rfl

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (n : ℕ) [NeZero n] {E : Type} [Fintype E] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {r j : ℕ} {ρ : ℝ} {δ : B → ℝ}
  (G : Schedule.Layout M ρ r j δ)
  (u : Site B J b → E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (hk : 0 < κ) (a : Site B J b → ℝ)
  (P : ∀ i, Schedule.Both M G (u i) q L hk (.full I) (d i.1) H 2 m n (a i))
open Goldbach.Cubic.Period.Family

include P in
set_option maxHeartbeats 1450000 in
theorem debit_average {D₀ : ℝ} (hu : 0 ≤ G.U) (hh : (𝔼 i, d i) = D₀) (hd : ∀ i, d i ≤ H)
    (hz : m ∣ n)
    (hm : ∀ {W : World L.series} (x : W.Val (fun _ => Domain F × Domain R)),
      W.Sees (readRows M c F R L m H d (2^j) G.U G.t d) x →
      ∀ i k, markedOn (u i) (q k) L W (.full I) hk H (sourceRows M c F R L W x i (inl k))) :
    (readRows M c F R L m H d (2^j) G.U G.t (fun i => d i + G.U)).cost +
        ((paid M c R L n H d).cost + (paid M c R L n H d).cost) ≤
      (readRows M c F R L m H d (2^j) G.U G.t d).cost + (paid M c R L m H d).cost +
        (paid M c R L m H (fun i => d i+G.U)).cost +
          Asymptotic.const L.U (I.mass*
            (Fintype.card (Site B J b)*Small.extra K (B ⊕ B) (H-D₀) m n - ∑ i, a i)) := by
  have hf := double_average M c R L m H d n (fun i => (P i).probe) a hh hd
    (fun i => (P i).ceil) hz (fun i => (P i).gain)
  refine Join.separate ((prepaid F m H).read L) ((prepaid R m H).read L)
    (difference M c F (2^j)) (side M c F) (line M c R)
    (fun a => d a.2.1+G.U) (fun a => d a.2.1+G.t a.1) (fun a => d a.2.1)
    ?_ hf
  intro W s hs hy
  let x := fun i w => ((s i w).1,(s i w).2.1)
  exact grab M c F R L m H d n G u q hk a P hu x (fun i w => (s i w).2.2) hs hy (hm x hs)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  {J' : Type} [Fintype J'] [DecidableEq J']
  (e : Row B × (J → Row B) ≃ (J' → Row B))
  (F : (J' → Row B) → Pack K b I) (c' : J' → ℕ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (n : ℕ) [NeZero n] {E : Type} [Fintype E] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {r j : ℕ} {ρ : ℝ} {δ : B → ℝ}
  (G : Schedule.Layout M ρ r j δ)
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (hk : 0 < κ) (a : ℝ) (R : (J → Row B) → Pack K b I)
  (g g' : (J' → Row B) → ℝ) (D₀ : ℝ)
open Divide

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1350000 in
theorem average_meter [L.WindowLaws]
    (P : ∀ i, Schedule.Both M G u q L hk (.full I) (d i) H 2 m n a)
    (ht : Applied (K := K) M c e c' (2^j))
    (hg : ∀ y i, g (e (y,i)) = topAt d G.U G.t (fun z => d z+G.U) i y)
    (hg' : ∀ y i, g' (e (y,i)) = topAt d G.U G.t d i y)
    (hr : ∀ z i, last e F (z,i) = R i)
    (hm : ∀ k i, (first e F (inl k,i)).Marks u (q k) (fun D => D.scale κ hk) H)
    (hu : 0 ≤ G.U) (hh : (𝔼 i, d i) = D₀) (hd : ∀ i, d i ≤ H) (hz : m ∣ n) :
    ((finish M c' F m H g).read L).cost +
        (Fintype.card B • ((finish M c R n H d).read L).cost +
          Fintype.card B • ((finish M c R n H d).read L).cost) ≤
      ((finish M c' F m H g').read L).cost + Fintype.card B • ((finish M c R m H d).read L).cost +
        Fintype.card B • ((finish M c R m H (fun i => d i+G.U)).read L).cost +
          Asymptotic.const L.U (I.mass*(Fintype.card (Site B J b)*(Small.extra K (B ⊕ B) (H-D₀) m n-a))) := by
  have h := debit_average M c (first e F) (last e F) L m H d n G (fun _ => u) q hk (fun _ => a)
    (fun i => P i.1) hu hh hd hz (by
      intro W x hx i k
      have he := (observations M c (first e F) (last e F) L m H d (2^j) G.U G.t d hx).1
      exact line_marks M c (first e F) L m H u q hk hm he i k)
  have hs : (∑ _ : Site B J b, a) = Fintype.card (Site B J b)*a := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [real_cost M c e F c' L m H d (2^j) G.U G.t _ ht g hg,
    real_cost M c e F c' L m H d (2^j) G.U G.t d ht g' hg',
    repeat_cost M c R (last e F) L n H d hr,repeat_cost M c R (last e F) L m H d hr,
    repeat_cost M c R (last e F) L m H (fun i => d i+G.U) hr,
    hs,← mul_sub] at h
  exact h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem average_fee {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (hp : ∀ (L : ScaledModel v κ) [L.WindowLaws], ∀ i,
      Nonempty (Schedule.Both M G u q L hk (.full I) (d i) H 2 m n a))
    (ht : Applied (K := K) M c e c' (2^j))
    (hg : ∀ y i, g (e (y,i)) = topAt d G.U G.t (fun z => d z+G.U) i y)
    (hg' : ∀ y i, g' (e (y,i)) = topAt d G.U G.t d i y)
    (hr : ∀ z i, last e F (z,i) = R i)
    (hm : ∀ k i, (first e F (inl k,i)).Marks u (q k) (fun D => D.scale κ hk) H)
    (hu : 0 ≤ G.U) (hh : (𝔼 i, d i) = D₀) (hd : ∀ i, d i ≤ H) (hz : m ∣ n) :
    Ξ.cost (finish M c' F m H g) +
        (Fintype.card B*Ξ.cost (finish M c R n H d) +
          Fintype.card B*Ξ.cost (finish M c R n H d)) ≤
      Ξ.cost (finish M c' F m H g') + Fintype.card B*Ξ.cost (finish M c R m H d) +
        Fintype.card B*Ξ.cost (finish M c R m H (fun i => d i+G.U)) +
          I.mass*(Fintype.card (Site B J b)*(Small.extra K (B ⊕ B) (H-D₀) m n-a)) := by
  refine transfer_fee hΞ _ _ _ _ _ _ _ fun L hl => ?_
  exact average_meter M c e F c' L m H d n G u q hk a R g g' D₀
    (fun i => Classical.choice (hp L i)) ht hg hg' hr hm hu hh hd hz

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBMeanFee

section FileGBTrialGain
/-!
# 把同一历史上的全体槽位送进联合价格

当前槽位只决定前端物理带。旧行保持原包，行变换的系数与
当前叶排列也只从同一张票读取。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (H h d : ℝ)

private theorem move_one (e : Period.Band Gal(K/ℚ)) {x : ℝ} (hx : 0 < x) (h : x = 1) :
    e.move x hx = e := by
  subst x
  simp [Period.Band.move]

theorem front_window (i : E) :
    (T.input (prepend o c) hs).V (0,i) = u i :=
  move_one (u i) (Station.loc_pos (slotMap (prepend o c)) 0) (Station.loc_zero _)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1400000 in
theorem front_order (k : B) (i : Fin s → Row B) (e : E) :
    (∑ t, (T.input (prepend o c) hs).activeAt (prepend (.inl k) i) t (0,e)) =
      multiple q ν k e := by
  let A := T.input (prepend o c) hs
  have h₁ := congrFun (A.he (prepend (.inl k) i)) (0,e)
  rw [Finset.sum_apply] at h₁
  refine Eq.trans (sum_congr rfl (fun t _ =>
    T.layout.active_eq (prepend o c) hs (prepend (.inl k) i) t 0 e)) (h₁.trans ?_)
  simp [initial,head,copies]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem front_marks (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (k : B) (i : Fin s → Row B) :
    (T.packet (prepend o c) hs H (prepend (.inl k) i)).Marks u (multiple q ν k)
      (fun I => I.scale (T.input (prepend o c) hs).κ (T.input (prepend o c) hs).hk) h := by
  let A := T.input (prepend o c) hs
  let y : Fin (s+1) → Row B := prepend (.inl k) i
  refine Fan.chosen (A.R y) (A.S y) A.β
    (Goldbach.Arithmetic.radius (A.R y) (box Y.base ν) (box Y.base ν)) H (box Y.base ν)
    A.V A.grid.mother A.g (A.T y) (A.activeAt y) u (fun e => (0,e)) (multiple q ν k)
    T.layout.tags (T.front_window c hs o) ?_ (T.front_order c hs o k i)
    A.hk A.grid.cover h hh he
  intro e t
  exact (T.layout.active_eq (prepend o c) hs y t 0 e).trans_le (A.ha _ _ _)

theorem up_top :
    (fun z => height (board M u (multiple q ν) b G) d z + G.U) =
      height (board M u (multiple q ν) b G) (d+G.U) :=
  funext fun _ => add_right_comm ..

theorem site_units :
    T.Z.sector.mass * (Fintype.card (Parallel.Site B (Fin s) (blocks Y.base ν)):ℝ) =
      T.size s := by
  change T.Z.sector.mass * (Fintype.card ((Fin s → Row B) × Fin (blocks Y.base ν)):ℝ) = _
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,size,volume,
    mul_comm (Fintype.card (Fin s → Row B):ℝ),← mul_assoc]

theorem size_strict (t : ℕ) : 0 < T.size t := by
  let _ : Nonempty B := ⟨M.root⟩
  have hb := Y.positive
  have hI := T.Z.sector.mass_pos
  rw [size,volume,blocks]
  positivity

def offer {p : ℕ} (t : OptionAt B U a ν p) (x : Fin ((2^ν)^2)) : OptionAt B U a ν p :=
  { t with slot := x }

def family (x : Fin ((2^ν)^2)) := T.packet (prepend (offer o x) c) hs H

def oldCopies (k : B × (Fin s → Row B)) := T.packet c hs.le H k.2

def gates (x : Fin ((2^ν)^2)) := (T.input (prepend (offer o x) c) hs).c

def raised (k : Fin (s+1) → Row B) :=
  Parallel.topAt (height (board M u (multiple q ν) b G) d) G.U G.t
    (fun z => height (board M u (multiple q ν) b G) d z + G.U) (Fin.tail k) (k 0)

theorem raised_eq (y : Row B) (i : Fin s → Row B) :
    raised b G d (prepend y i) =
      Parallel.topAt (height (board M u (multiple q ν) b G) d) G.U G.t
        (fun z => height (board M u (multiple q ν) b G) d z + G.U) i y := by
  have hx : Fin.tail (prepend y i) = i := funext fun j => back _ _ _
  rw [raised,head,hx]

theorem gated (x : Fin ((2^ν)^2)) :
    Parallel.Applied (K := K) M (T.input c hs.le).c (splitAtZero (Row B) s)
      (T.gates c hs o x) o.coefficient :=
  fun z i y => T.current_gate c hs (offer o x) z i y

theorem family_last (x : Fin ((2^ν)^2)) :
    Divide.last (splitAtZero (Row B) s) (T.family c hs o H x) = T.oldCopies c hs H :=
  funext fun k => T.old_packet c hs (offer o x) H k.2 (.inr k.1)

theorem family_middle (x : Fin ((2^ν)^2)) :
    Parallel.middlePack (Divide.first (splitAtZero (Row B) s) (T.family c hs o H x)) =
      T.oldCopies c hs H :=
  funext fun k => T.old_packet c hs (offer o x) H k.2 (.inl k.1)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5800 in
theorem front_pane (e : E) :
    (actualBand (T.input (prepend o c) hs).V (0,e)).scale
        (T.input (prepend o c) hs).κ (T.input (prepend o c) hs).hk =
      Station.pane u s T.layout.hk (o.slot,e) := by
  have hb : actualBand (T.input (prepend o c) hs).V (0,e) = actualBand u e := by
    simp only [actualBand,T.front_window c hs o e]
  have hk : (T.input (prepend o c) hs).κ = Station.front s T.layout.κ o.slot :=
    Station.carrier_ticket c o
  rw [hb,Station.pane]
  apply Band.ext <;> simp only [Band.lo_scale,Band.hi_scale,hk]

set_option maxRecDepth 6800 in
set_option maxHeartbeats 2200000 in
theorem front_gives (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (k : B) (i : Fin s → Row B)
    (e : E) :
    (T.packet (prepend o c) hs H (prepend (.inl k) i)).Gives (u e).tag
      (Station.pane u s T.layout.hk (o.slot,e)) (multiple q ν k e) h := by
  let A := T.input (prepend o c) hs
  let y : Fin (s+1) → Row B := prepend (.inl k) i
  have h₁ : A.V (0,e) = u e := T.front_window c hs o e
  have h₂ : (∑ t, A.activeAt y t (0,e)) = multiple q ν k e := T.front_order c hs o k i e
  have h₃ : (actualBand A.V (0,e)).scale A.κ A.hk =
      Station.pane u s T.layout.hk (o.slot,e) := T.front_pane c hs o e
  rw [← h₁,← h₂,← h₃]
  intro v' κ' L' hL W x hx j
  exact Fan.individual (A.R y) (A.S y) A.β
    (Goldbach.Arithmetic.radius (A.R y) (box Y.base ν) (box Y.base ν)) H (box Y.base ν)
    A.V A.grid.mother A.g (A.T y) (A.activeAt y) (0,e)
    (fun t => (T.layout.active_eq (prepend o c) hs y t 0 e).trans_le (A.ha _ _ _))
    ((actualBand A.V (0,e)).scale A.κ A.hk) (A.grid.cover (0,e)) h hh he L' hx j

theorem family_marks (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (x : Fin ((2^ν)^2)) :
    Parallel.markedHere (Divide.first (splitAtZero (Row B) s) (T.family c hs o H x))
      h u (multiple q ν) s T.layout.hk x :=
  fun k i e => T.front_gives c hs (offer o x) H h hh he k i e

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (H h d : ℝ)
open Real (exp)
open Parallel

def rangeCap (_ : Trial Y P q M a ν) (s : ℕ) :=
  target Y.w D (2^ν) (a+1) +
    excessWidth M (Fin s) (2^(a+1)*log v.resPrime.val)
      (box Y.base ν) (box Y.base ν) (a+1) ν

include T in
theorem order_fits (k : B) (e : E) : multiple q ν k e ≤ 2^ν := by
  have ha := congrFun (T.layout.total k) e
  rw [Finset.sum_apply] at ha
  have hb : (2:ℕ)^(a+1) ≤ 2^ν := by exact_mod_cast T.work.time.mult
  rw [← ha]
  refine (sum_le_sum fun i _ => T.layout.binary k i e).trans ?_
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,T.work.count] using hb

set_option maxRecDepth 6800 in
set_option maxHeartbeats 2300000 in
theorem old_bound (x : B × Site B (Fin s) (blocks Y.base ν))
    (z : Domain (T.oldCopies c hs H)) (y : K →+* ℂ) :
    |coord (T.input c hs.le).β y (line M (T.input c hs.le).c (T.oldCopies c hs H) x z)| ≤
      exp (T.rangeCap s) := by
  let A := T.input c hs.le
  let C := box Y.base ν
  have hb (i) : RangeBound.Bounded (A.R i) C C (a+1) (T.packet c hs.le H i) :=
    TreePrice.packet_bound (A.hbox i) (s := A.V) (Z := A.grid.mother)
      (H := H) (A.T i) (A.activeAt i)
  let F := T.packet c hs.le H
  let w : Domain F := fun i => z (x.1,i)
  change |coord A.β y ((Batch.result M A.c F x.2.1).out w x.2.2)| ≤ _
  rw [Batch.result_out]
  exact (pack_length M A.c A.β F (fun i (w' : Domain F) => w' i)
    A.hbox hb A.hsize A.hc A.hs x.2.1 w x.2.2 y).trans
    (Real.exp_le_exp.mpr (upper_radius M T.work.time.z0 x.2.1))

variable (Ω : PriceSystem K) (m : ℕ) [NeZero m]

def oldHeight := height (board M u (multiple q ν) b G) d

def grossTrial (x : Fin ((2^ν)^2)) :=
  Ω.C.cost (finish M (T.gates c hs o x) (T.family c hs o H x) m h (raised b G d))

def frontTrial (x : Fin ((2^ν)^2)) :=
  rowCost M (T.input c hs.le).c
    (currentPack (Divide.first (splitAtZero (Row B) s) (T.family c hs o H x)))
    m h (oldHeight b G d) (fun _ => G.U) Ω.C

def sumBill :=
  ∑ i, rowBill M m G.U G.t u (multiple q ν) (2^ν) (finrank ℚ K) (T.rangeCap s) i

theorem copies_price (a₀ : B → ℝ) :
    rowCost M (T.input c hs.le).c (T.oldCopies c hs H) m h (oldHeight b G d) a₀ Ω.C =
      ∑ i, T.paid c b G Ω.C m H h (d+a₀ i) hs.le := by
  unfold rowCost
  refine sum_congr rfl fun k _ => ?_
  have ht : (fun i => oldHeight b G d i + a₀ k) = oldHeight b G (d+a₀ k) :=
    funext fun _ => add_right_comm ..
  rw [ht]
  rfl

theorem bill_eq :
    totalBill (I := T.Z.sector) (J := Fin s) (b := blocks Y.base ν)
      M m G.U G.t u (multiple q ν) (2^ν) (Fintype.card (K →+* ℂ)) (T.rangeCap s) =
      T.size s * T.sumBill (s := s) G m := by
  rw [totalBill,Embeddings.card,mul_comm _ T.Z.sector.mass,T.site_units]
  rfl

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (H h d : ℝ)
open Real (exp)
open Parallel

variable (Ω : PriceSystem K) (m : ℕ) [NeZero m]

set_option maxRecDepth 9600 in
set_option maxHeartbeats 5000000 in
theorem actual_gain (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hh : d + ((s:ℝ)+1)*G.U ≤ h) (hH : 3^(a+1)*h ≤ H)
    (hp : ∀ i k, M.rank i < M.rank k → lifted G.U G.t (2^ν) i ≤ G.t k)
    (w : FinPlace K) (hw : ‖(NumberField.discr K : ℂ_[w.resPrime])‖ = 1)
    (hc : m.Coprime w.resPrime.val) (hl : o.coefficient.Coprime w.resPrime.val)
    (hZ : log m ≤ T.rangeCap s)
    (hz : ((w.resPrime.val^(2^ν):ℕ):ℝ) ≤ exp (T.rangeCap s-log m))
    (hprime : exp (((2^ν:ℕ):ℝ)^7) ≤ w.resPrime.val) :
    (∑ x, (T.frontTrial c b G hs o H h d Ω m x +
      (∑ i, T.paid c b G Ω.C m H h (d+lifted G.U G.t (2^ν) i) hs.le) +
      ∑ _ : B, T.paid c b G Ω.C m H h (d+G.U) hs.le)) ≤
    ∑ x, (T.grossTrial c b G hs o H h d Ω m x + T.size s*T.sumBill (s := s) G m) := by
  have hu := M.peak u (multiple q ν) G hρ
  have hU := (G.bot M.root).trans (hu M.root)
  have hh₀ : 0 ≤ h := le_trans (by positivity) hh
  have hb := height_limits M u (multiple q ν) b G hρ d
  have h₁ (a₀) : 0 ≤ oldHeight b G d a₀ := hd.trans (hb a₀).1
  have h₂ (a₀) : oldHeight b G d a₀ + G.U ≤ h := by
    have ha := (hb a₀).2
    rw [Fintype.card_fin] at ha
    unfold oldHeight
    linarith only [ha,hh]
  have hmain := joint_gain M (T.input c hs.le).c (T.oldCopies c hs H) m h
    (oldHeight b G d) G.t w (splitAtZero (Row B) s) (T.family c hs o H) (T.gates c hs o)
    o.coefficient G.U (raised b G d) u (multiple q ν) s T.layout.hk (T.input c hs.le).β Ω
    (fun x k => (T.base_row (prepend (offer o x) c) hs H k).2)
    (fun i => (T.base_row c hs.le H i.2).2) (T.family_last c hs o H)
    (T.family_middle c hs o H) (T.family_marks c hs o H h hh₀ hH) (T.gated c hs o)
    (raised_eq b G d) T.work.fit T.layout.strict T.layout.tags G.bot hu h₁ h₂ hp hw
    T.order_fits hc hl hZ (T.old_bound c hs H) hz hprime hh₀
  simp only [frontCost,grossCost,T.copies_price c b G hs H h d Ω m,
    T.bill_eq (s := s) G m] at hmain
  exact hmain

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBTrialGain
