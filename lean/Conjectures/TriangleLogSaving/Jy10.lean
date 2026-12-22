import Mathlib
set_option maxHeartbeats 1000000 in
theorem jySep (D : Finset ℕ) (v : ℕ → Fin 4 → ℝ)
    (h : ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ i, ∑ x ∈ D, m x * v x i = 0) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∀ x ∈ D, 0 ≤ ∑ i, c i * v x i := by
  classical
  let A : (ℕ → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := {
    toFun := fun m i => ∑ x ∈ D, m x * v x i
    map_add' := by intros;ext;simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros;ext;simp [Finset.mul_sum,mul_assoc] }
  let S : Set (ℕ → ℝ) := {m | ∀ x ∈ D, 0 < m x}
  have op : IsOpen S := by
    have e : S = ⋂ x ∈ D, {m : ℕ → ℝ | 0 < m x} := by ext;simp [S]
    rw [e]
    exact isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (continuous_apply x)
  have cv : Convex ℝ S := by
    intro m hm n hn a b ha hb hab x hx
    change 0 < a*m x + b*n x
    rcases lt_or_eq_of_le ha with u|u
    · exact add_pos_of_pos_of_nonneg (mul_pos u (hm x hx)) (mul_nonneg hb (hn x hx).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hm x hx).le) (mul_pos (by linarith) (hn x hx))
  have dis : Disjoint S (A.ker : Set (ℕ → ℝ)) := by
    exact Set.disjoint_left.mpr fun m hm hk => h ⟨m,hm,fun i => congrFun (LinearMap.mem_ker.mp hk) i⟩
  obtain ⟨f,u,hf,hk⟩ := geometric_hahn_banach_open cv op A.ker.convex dis
  have hu : u ≤ 0 := by simpa using hk 0 A.ker.zero_mem
  let w : ℕ → ℝ := fun _ => 1
  have hw := hf w (fun _ _ => zero_lt_one)
  have mem : f.toLinearMap ∈ LinearMap.range A.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro m hm
    change f m = 0
    by_contra ne
    have q := hk _ (A.ker.smul_mem ((u-1)/f m) hm)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at q
    linarith
  obtain ⟨g,hg⟩ := mem
  have gf (m : ℕ → ℝ) : g (A m) = f m := DFunLike.congr_fun hg m
  let c := fun i : Fin 4 => -g (Pi.single i 1)
  have rep (z : Fin 4 → ℝ) : (∑ i, c i*z i) = -g z := by
    have e : (∑ i, z i • (Pi.single i 1 : Fin 4 → ℝ)) = z := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← e,map_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    unfold c
    ring
  refine ⟨c,?_,?_⟩
  · intro eq
    have q := rep (A w)
    rw [gf,eq] at q
    simp at q
    linarith
  intro x hx
  rw [rep,neg_nonneg]
  let r : ℕ → ℝ := Pi.single x 1
  have ar : A r = v x := by
    ext i
    change ∑ y ∈ D, r y * v y i = v x i
    simp [r,Pi.single_apply,ite_mul,hx]
  rw [← ar,gf]
  by_contra! pos
  let t := (u-f w)/f r
  have tp : 0 < t := div_pos (sub_pos.mpr hw) pos
  have q := hf (w+t • r) (by
    intro y _
    change 0 < 1+t*r y
    have rn : 0 ≤ r y := by simp [r,Pi.single_apply];split <;> norm_num
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg tp.le rn))
  rw [map_add,map_smul,smul_eq_mul,show t*f r = u-f w from div_mul_cancel₀ _ pos.ne'] at q
  linarith
def jyHit (U : Finset ℕ) (b : Bool) (x : ℕ) : Prop := x ∈ U ↔ b = true

open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem jyFour (D : Finset ℕ) (U : Fin 4 → Finset ℕ) (sub : ∀ i, U i ⊆ D)
    (cross : ∀ i j, i ≠ j → ∀ b c, ∃ x ∈ D, jyHit (U i) b x ∧ jyHit (U j) c x)
    (no : ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ i, 2 * (∑ x ∈ U i, m x) = ∑ x ∈ D, m x) :
    ∃ b : Fin 4 → Bool, ∀ x ∈ D, (Finset.univ.filter (fun i => jyHit (U i) (b i) x)).card ≤ 2 := by
  let v := fun (x : ℕ) (i : Fin 4) => if x ∈ U i then (-1:ℝ) else 1
  have h : ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ i, ∑ x ∈ D, m x * v x i = 0 := by
    rintro ⟨m,hm,h⟩
    refine no ⟨m,hm,fun i => ?_⟩
    have e : D.filter (fun x => x ∈ U i) = U i := by
      ext x;simp only [Finset.mem_filter];exact ⟨And.right,fun a => ⟨sub i a,a⟩⟩
    have q : ∑ x ∈ D, m x * v x i = ∑ x ∈ D, (m x - 2 * (if x ∈ U i then m x else 0)) :=
      Finset.sum_congr rfl fun x _ => by unfold v;split <;> ring
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,e,h i] at q
    linarith
  obtain ⟨c,ne,hc⟩ := jySep D v h
  let b := fun i => decide (0 ≤ c i)
  let T := fun x => Finset.univ.filter (fun i => jyHit (U i) (b i) x)
  have w (x : ℕ) (hx : x ∈ D) : 2 * (∑ i ∈ T x, |c i|) ≤ ∑ i, |c i| := by
    have eq : ∑ i, c i * v x i = ∑ i, (|c i| - 2 * (if jyHit (U i) (b i) x then |c i| else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases a : 0 ≤ c i
      · by_cases k : x ∈ U i <;> simp [v,b,jyHit,k,a,abs_of_nonneg a] <;> ring
      · by_cases k : x ∈ U i <;> simp [v,b,jyHit,k,a,abs_of_neg (lt_of_not_ge a)] <;> ring
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter] at eq
    exact sub_nonneg.mp (eq ▸ hc x hx : 0 ≤ (∑ i, |c i|) - 2 * (∑ i ∈ T x, |c i|))
  have pair (i j : Fin 4) (e : i ≠ j) : 2 * (|c i|+|c j|) ≤ |c 0| + |c 1| + |c 2| + |c 3| := by
    obtain ⟨x,hx,a,d⟩ := cross i j e (b i) (b j)
    have s : ({i,j} : Finset (Fin 4)) ⊆ T x := by simp [T,Finset.insert_subset_iff,a,d]
    have t := Finset.sum_le_sum_of_subset_of_nonneg s (fun k _ _ => abs_nonneg (c k))
    rw [Finset.sum_pair e] at t
    have r := w x hx
    rw [Fin.sum_univ_four] at r
    linarith
  have a := pair 0 1 (by decide)
  have d := pair 0 2 (by decide)
  have e := pair 0 3 (by decide)
  have f := pair 1 2 (by decide)
  have g := pair 1 3 (by decide)
  have k := pair 2 3 (by decide)
  have same (i : Fin 4) : |c i| = |c 0| := by fin_cases i <;> simp <;> linarith
  have pos : 0 < |c 0| := by
    by_contra! h
    apply ne
    ext i
    exact abs_nonpos_iff.mp ((same i).le.trans h)
  refine ⟨b,fun x hx => ?_⟩
  have y := w x hx
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at y
  norm_num at y
  have u : ((T x).card:ℝ) ≤ 2 := by apply le_of_mul_le_mul_right _ pos;linarith
  exact_mod_cast u
open Finset
open scoped Classical
abbrev JRow := Finset ℕ
abbrev JFam := Finset JRow
def JCross (D : JRow) (H : JFam) := ∀ U ∈ H, ∀ V ∈ H, U ≠ V →
  ∀ b c, ∃ x ∈ D, jyHit U b x ∧ jyHit V c x
def JOk (D : JRow) (W : JFam) (f : JRow → Bool) :=
  ∀ x ∈ D, (W.filter fun U => jyHit U (f U) x).card ≤ 2
def JNo (D : JRow) (H : JFam) :=
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
theorem jyLocal (D : JRow) (H : JFam) (hs : H ⊆ D.powerset) (hc : JCross D H)
    (hn : JNo D H) (W : JFam) (hw : W ⊆ H) (h4 : W.card = 4) :
    ∃ f, JOk D W f := by
  let e : W ≃ Fin 4 := Finset.equivFinOfCardEq h4
  let U : Fin 4 → JRow := fun i => (e.symm i).val
  have mem (i) : U i ∈ H := hw (e.symm i).property
  have inj : Function.Injective U := fun i j h => e.symm.injective (Subtype.ext h)
  have sur (T) (ht : T ∈ W) : ∃ i, U i = T :=
    ⟨e ⟨T,ht⟩,by simp [U]⟩
  have no : ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ i, 2 * (∑ x ∈ U i, m x) = ∑ x ∈ D, m x := by
    rintro ⟨m,hm,h⟩
    apply hn
    refine ⟨W,mem_powerset.mpr hw,h4,m,hm,fun T ht => ?_⟩
    obtain ⟨i,rfl⟩ := sur T ht
    exact h i
  obtain ⟨b,hb⟩ := jyFour D U (fun i => mem_powerset.mp (hs (mem i)))
    (fun i j ne => hc _ (mem i) _ (mem j) (inj.ne ne)) no
  let k := Function.invFun U
  have ki : Function.LeftInverse k U := Function.leftInverse_invFun inj
  refine ⟨fun T => b (k T),fun x hx => le_trans ?_ (hb x hx)⟩
  apply card_le_card_of_injOn k
  · intro T ht
    obtain ⟨t,m⟩ := mem_filter.mp ht
    obtain ⟨i,rfl⟩ := sur T t
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa only [ki i] using m⟩
  · intro T ht S hs eq
    obtain ⟨i,rfl⟩ := sur T (mem_filter.mp ht).1
    obtain ⟨j,rfl⟩ := sur S (mem_filter.mp hs).1
    rw [ki i,ki j] at eq
    exact congrArg U eq
open scoped Classical in
lemma jyExcl (T : Fin 4 → Finset ℕ) (b : Fin 4 → Bool) (x : ℕ)
    (h : (Finset.univ.filter fun i => jyHit (T i) (b i) x).card ≤ 2)
    (i j k : Fin 4) (hd : ({i,j,k} : Finset (Fin 4)).card = 3)
    (a : jyHit (T i) (b i) x) (c : jyHit (T j) (b j) x) :
    ¬jyHit (T k) (b k) x := by
  intro e
  have t : ({i,j,k} : Finset (Fin 4)) ⊆ (Finset.univ.filter fun i => jyHit (T i) (b i) x) := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases hr with rfl|rfl|rfl
    · exact a
    · exact c
    · exact e
  have := (Finset.card_le_card t).trans h
  omega

lemma jyFlip {U : Finset ℕ} {b c : Bool} {x : ℕ} (hne : b ≠ c) (h : ¬jyHit U b x) :
    jyHit U c x := by
  cases b <;> cases c <;> simp_all [jyHit]
open scoped Classical in
theorem jyCompat (D U V W A B : Finset ℕ) (b c : Fin 4 → Bool)
    (cross : ∀ i j : Fin 4, i ≠ j → ∀ u v, ∃ x ∈ D,
      jyHit (![U,V,W,A] i) u x ∧ jyHit (![U,V,W,A] j) v x)
    (ab : ∀ u v, ∃ x ∈ D, jyHit A u x ∧ jyHit B v x)
    (hb : ∀ x ∈ D, (Finset.univ.filter (fun i => jyHit (![U,V,W,A] i) (b i) x)).card ≤ 2)
    (hc : ∀ x ∈ D, (Finset.univ.filter (fun i => jyHit (![U,V,W,B] i) (c i) x)).card ≤ 2) :
    b 0 = c 0 ∧ b 1 = c 1 ∧ b 2 = c 2 := by

  classical
  by_cases e0 : b 0 = c 0
  · by_cases e1 : b 1 = c 1
    · by_cases e2 : b 2 = c 2
      · exact ⟨e0,e1,e2⟩
      · obtain ⟨x,hx,u,v⟩ := cross 0 1 (by decide) (b 0) (b 1)
        exfalso
        have p0 : jyHit U (c 0) x := e0 ▸ u
        have p1 : jyHit V (c 1) x := e1 ▸ v
        have p2 : jyHit W (c 2) x := jyFlip e2 (jyExcl ![U,V,W,A] b x (hb x hx) 0 1 2 (by decide) u v)
        exact jyExcl ![U,V,W,B] c x (hc x hx) 0 1 2 (by decide) p0 p1 p2
    · by_cases e2 : b 2 = c 2
      · obtain ⟨x,hx,u,v⟩ := cross 0 2 (by decide) (b 0) (b 2)
        exfalso
        have p0 : jyHit U (c 0) x := e0 ▸ u
        have p1 : jyHit V (c 1) x := jyFlip e1 (jyExcl ![U,V,W,A] b x (hb x hx) 0 2 1 (by decide) u v)
        have p2 : jyHit W (c 2) x := e2 ▸ v
        exact jyExcl ![U,V,W,B] c x (hc x hx) 0 1 2 (by decide) p0 p1 p2
      · obtain ⟨x,hx,u,v⟩ := cross 0 3 (by decide) (b 0) (b 3)
        exfalso
        have p0 : jyHit U (c 0) x := e0 ▸ u
        have p1 : jyHit V (c 1) x := jyFlip e1 (jyExcl ![U,V,W,A] b x (hb x hx) 0 3 1 (by decide) u v)
        have p2 : jyHit W (c 2) x := jyFlip e2 (jyExcl ![U,V,W,A] b x (hb x hx) 0 3 2 (by decide) u v)
        exact jyExcl ![U,V,W,B] c x (hc x hx) 0 1 2 (by decide) p0 p1 p2
  · by_cases e1 : b 1 = c 1
    · by_cases e2 : b 2 = c 2
      · obtain ⟨x,hx,u,v⟩ := cross 1 2 (by decide) (b 1) (b 2)
        exfalso
        have p0 : jyHit U (c 0) x := jyFlip e0 (jyExcl ![U,V,W,A] b x (hb x hx) 1 2 0 (by decide) u v)
        have p1 : jyHit V (c 1) x := e1 ▸ u
        have p2 : jyHit W (c 2) x := e2 ▸ v
        exact jyExcl ![U,V,W,B] c x (hc x hx) 0 1 2 (by decide) p0 p1 p2
      · obtain ⟨x,hx,u,v⟩ := cross 1 3 (by decide) (b 1) (b 3)
        exfalso
        have p0 : jyHit U (c 0) x := jyFlip e0 (jyExcl ![U,V,W,A] b x (hb x hx) 1 3 0 (by decide) u v)
        have p1 : jyHit V (c 1) x := e1 ▸ u
        have p2 : jyHit W (c 2) x := jyFlip e2 (jyExcl ![U,V,W,A] b x (hb x hx) 1 3 2 (by decide) u v)
        exact jyExcl ![U,V,W,B] c x (hc x hx) 0 1 2 (by decide) p0 p1 p2
    · by_cases e2 : b 2 = c 2
      · obtain ⟨x,hx,u,v⟩ := cross 2 3 (by decide) (b 2) (b 3)
        exfalso
        have p0 : jyHit U (c 0) x := jyFlip e0 (jyExcl ![U,V,W,A] b x (hb x hx) 2 3 0 (by decide) u v)
        have p1 : jyHit V (c 1) x := jyFlip e1 (jyExcl ![U,V,W,A] b x (hb x hx) 2 3 1 (by decide) u v)
        have p2 : jyHit W (c 2) x := e2 ▸ u
        exact jyExcl ![U,V,W,B] c x (hc x hx) 0 1 2 (by decide) p0 p1 p2
      · obtain ⟨x,hx,u,v⟩ := ab (b 3) (c 3)
        have f := jyExcl ![U,V,W,A] b x (hb x hx) 3
        have g := jyExcl ![U,V,W,B] c x (hc x hx) 3
        exfalso
        by_cases p : jyHit U (b 0) x
        · exact g 1 2 (by decide) v (jyFlip e1 (f 0 1 (by decide) u p)) (jyFlip e2 (f 0 2 (by decide) u p))
        have q := jyFlip e0 p
        by_cases r : jyHit V (b 1) x
        · exact g 0 2 (by decide) v q (jyFlip e2 (f 1 2 (by decide) u r))
        exact g 0 1 (by decide) v q (jyFlip e1 r)
theorem jyAdj (D : JRow) (H : JFam) (hc : JCross D H)
    (T : JFam) (ht : T.card = 3) (A B : JRow) (na : A ∉ T) (nb : B ∉ T)
    (ab : A ≠ B) (ha : insert A T ⊆ H) (hb : insert B T ⊆ H)
    (f g : JRow → Bool) (hf : JOk D (insert A T) f) (hg : JOk D (insert B T) g) :
    ∀ U ∈ T, f U = g U := by
  obtain ⟨U,V,W,uv,uw,vw,rfl⟩ := card_eq_three.mp ht
  have enc (X : JRow) (nx : X ∉ ({U,V,W} : JFam)) :
      Function.Injective ![U,V,W,X] ∧ ∀ i : Fin 4, ![U,V,W,X] i ∈ insert X ({U,V,W} : JFam) := by
    simp only [mem_insert,mem_singleton,not_or] at nx
    obtain ⟨xu,xv,xw⟩ := nx
    constructor
    · intro i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact (uv e).elim
      · exact (uw e).elim
      · exact (xu e.symm).elim
      · exact (uv e.symm).elim
      · rfl
      · exact (vw e).elim
      · exact (xv e.symm).elim
      · exact (uw e.symm).elim
      · exact (vw e.symm).elim
      · rfl
      · exact (xw e.symm).elim
      · exact (xu e).elim
      · exact (xv e).elim
      · exact (xw e).elim
      · rfl
    · intro i
      fin_cases i <;> simp
  have ok (X : JRow) (nx : X ∉ ({U,V,W} : JFam)) (k : JRow → Bool)
      (hk : JOk D (insert X ({U,V,W} : JFam)) k) (x : ℕ) (hx : x ∈ D) :
      (univ.filter fun i => jyHit (![U,V,W,X] i) (k (![U,V,W,X] i)) x).card ≤ 2 := by
    refine le_trans ?_ (hk x hx)
    apply card_le_card_of_injOn ![U,V,W,X]
    · exact fun i hi => mem_filter.mpr ⟨(enc X nx).2 i,(mem_filter.mp hi).2⟩
    · exact (enc X nx).1.injOn
  obtain ⟨p,q,r⟩ := jyCompat D U V W A B (f ∘ ![U,V,W,A]) (g ∘ ![U,V,W,B])
    (fun i j h => hc _ (ha ((enc A na).2 i)) _ (ha ((enc A na).2 j)) ((enc A na).1.ne h))
    (hc _ (ha (mem_insert_self _ _)) _ (hb (mem_insert_self _ _)) ab)
    (ok A na f hf) (ok B nb g hg)
  intro Y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
set_option maxHeartbeats 1800000 in
theorem jyGlobal (D : JRow) (H : JFam) (hs : H ⊆ D.powerset) (hc : JCross D H)
    (hn : JNo D H) (hh : 4 ≤ H.card) : ∃ f, JOk D H f := by
  have ex (W : JFam) : ∃ f, W ⊆ H → W.card = 4 → JOk D W f := by
    by_cases h : W ⊆ H ∧ W.card = 4
    · obtain ⟨f,hf⟩ := jyLocal D H hs hc hn W h.1 h.2
      exact ⟨f,fun _ _ => hf⟩
    · exact ⟨fun _ => true, fun a b => (h ⟨a,b⟩).elim⟩
  let F := fun W => (ex W).choose
  have ok : ∀ W, W ⊆ H → W.card = 4 → JOk D W (F W) := fun W => (ex W).choose_spec
  have agree (V : JFam) (vs : V ⊆ H) (vc : V.card = 4) (U : JRow) (uv : U ∈ V)
      (n : ℕ) (W : JFam) (ws : W ⊆ H) (wc : W.card = 4) (uw : U ∈ W)
      (bd : (W \ V).card ≤ n) : F W U = F V U := by
    induction n generalizing W with
    | zero =>
      have sub : W ⊆ V := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero bd))
      rw [eq_of_subset_of_card_le sub (by omega)]
    | succ n ih =>
      by_cases sub : W ⊆ V
      · rw [eq_of_subset_of_card_le sub (by omega)]
      obtain ⟨A,aw,av⟩ := not_subset.mp sub
      obtain ⟨B,bv,bw⟩ := not_subset.mp (show ¬ V ⊆ W from fun h =>
        sub (eq_of_subset_of_card_le h (by omega)).symm.subset)
      let T := W.erase A
      have tc : T.card = 3 := by simp [T,card_erase_of_mem aw,wc]
      have ta : insert A T = W := insert_erase aw
      have nb : B ∉ T := fun h => bw (mem_of_mem_erase h)
      have ut : U ∈ T := mem_erase.mpr ⟨fun e => av (e ▸ uv),uw⟩
      have ts : insert B T ⊆ H := insert_subset (vs bv) ((erase_subset _ _).trans ws)
      have c : (insert B T).card = 4 := by rw [card_insert_of_notMem nb,tc]
      have adj := jyAdj D H hc T tc A B (notMem_erase _ _) nb (fun e => aw |> (fun h => bw (e ▸ h)))
        (by rwa [ta]) ts (F W) (F (insert B T)) (by rw [ta];exact ok W ws wc)
        (ok _ ts c) U ut
      apply adj.trans
      apply ih _ ts c (mem_insert_of_mem ut)
      have strict : insert B T \ V ⊂ W \ V := by
        constructor
        · intro i hi
          obtain ⟨h,g⟩ := mem_sdiff.mp hi
          exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp h).resolve_left (fun e => g (e.symm ▸ bv))),g⟩
        · intro h
          have t := (mem_sdiff.mp (h (mem_sdiff.mpr ⟨aw,av⟩))).1
          exact (mem_insert.mp t).elim (fun e => bw (e ▸ aw)) (notMem_erase _ _)
      have := card_lt_card strict
      omega
  have ext4 (U : JRow) : ∃ W : JFam, U ∈ H → U ∈ W ∧ W ⊆ H ∧ W.card = 4 := by
    by_cases h : U ∈ H
    · obtain ⟨W,a,b,c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr h) (by simp) hh
      exact ⟨W, fun _ => ⟨singleton_subset_iff.mp a,b,c⟩⟩
    · exact ⟨∅,fun g => (h g).elim⟩
  let f := fun U => F (ext4 U).choose U
  refine ⟨f,?_⟩
  intro x xd
  by_contra! h
  obtain ⟨T,_,st,tc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) (show 3 ≤ (H.filter fun U => jyHit U (f U) x).card from h)
  have th := st.trans (filter_subset _ _)
  obtain ⟨W,tw,ws,wc⟩ := exists_subsuperset_card_eq th (by omega) hh
  have sub : T ⊆ W.filter (fun U => jyHit U (F W U) x) := by
    intro U ut
    obtain ⟨uv,vs,vc⟩ := (ext4 U).choose_spec (th ut)
    have e : F W U = f U := agree _ vs vc U uv _ W ws wc (tw ut) le_rfl
    exact mem_filter.mpr ⟨tw ut, e.symm ▸ (mem_filter.mp (st ut)).2⟩
  have := (card_le_card sub).trans (ok W ws wc x xd)
  omega
theorem jyCount (S : Finset ℕ) (H : Finset (Finset ℕ)) (f : Finset ℕ → Finset ℕ)
    (h : ∀ x ∈ S, (H.filter fun U => x ∈ f U).card ≤ 2)
    (hc : ∀ U ∈ H, ∀ V ∈ H, U ≠ V → ∃ x ∈ S, x ∈ f U ∧ x ∈ f V) :
    H.card * (H.card - 1) ≤ 2 * S.card := by
  classical
  have degree (U) (hu : U ∈ H) : H.card - 1 ≤ (S.filter fun x => x ∈ f U).card := by
    let C := S.filter fun x => x ∈ f U
    let T := fun x => (H.filter fun V => x ∈ f V).erase U
    have sub : H.erase U ⊆ C.biUnion T := by
      intro V hv
      obtain ⟨n,v⟩ := mem_erase.mp hv
      obtain ⟨x,a,b,c⟩ := hc U hu V v n.symm
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨a,b⟩,mem_erase.mpr ⟨n,mem_filter.mpr ⟨v,c⟩⟩⟩
    rw [← card_erase_of_mem hu]
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    change (∑ x ∈ C, (T x).card) ≤ C.card
    calc
      _ ≤ ∑ _x ∈ C, 1 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a,b⟩ := mem_filter.mp hx
        unfold T
        rw [card_erase_of_mem (mem_filter.mpr ⟨hu,b⟩)]
        have := h x a
        omega
      _ = _ := by simp
  have z := sum_le_sum degree
  have t := sum_le_sum h
  simp only [sum_const,smul_eq_mul] at z t
  simp only [card_filter] at z t
  rw [sum_comm] at z
  rw [Nat.mul_comm 2]
  exact z.trans t
theorem Conjectures.TriangleLogSaving.Jy10 : (open scoped Classical in
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let crossOn := fun S U V : Finset ℕ =>
  (S ∩ U ∩ V).Nonempty ∧ ((S ∩ U) \ V).Nonempty ∧
  ((S ∩ V) \ U).Nonempty ∧ (S \ (U ∪ V)).Nonempty
∀ D S : Finset ℕ, S ⊆ D → ∀ H : Finset (Finset ℕ), H ⊆ D.powerset → 4 ≤ H.card →
  noFour D H → (∀ U ∈ H, ∀ V ∈ H, U ≠ V → crossOn S U V) →
  (∃ f : Finset ℕ → Finset ℕ, (∀ U ∈ H, f U = U ∨ f U = D \ U) ∧
    ∀ x ∈ D, (H.filter fun U => x ∈ f U).card ≤ 2) ∧ H.card * (H.card - 1) ≤ 2 * S.card) := by
  classical
  intro noFour crossOn D S sd H hs hh hn hcross
  have cs : JCross S H := by
    intro U hu V hv ne b c
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩,⟨t,ht⟩⟩ := hcross U hu V hv ne
    simp only [mem_inter,mem_sdiff,mem_union,not_or] at hp hq hr ht
    cases b <;> cases c
    · exact ⟨t,ht.1,by simp [jyHit,ht.2.1],by simp [jyHit,ht.2.2]⟩
    · exact ⟨r,hr.1.1,by simp [jyHit,hr.2],by simp [jyHit,hr.1.2]⟩
    · exact ⟨q,hq.1.1,by simp [jyHit,hq.1.2],by simp [jyHit,hq.2]⟩
    · exact ⟨p,hp.1.1,by simp [jyHit,hp.1.2],by simp [jyHit,hp.2]⟩
  have cd : JCross D H := by
    intro U hu V hv ne b c
    obtain ⟨x,hx,t⟩ := cs U hu V hv ne b c
    exact ⟨x,sd hx,t⟩
  obtain ⟨g,hg⟩ := jyGlobal D H hs cd hn hh
  let f := fun U => if g U then U else D \ U
  have hit (x) (hx : x ∈ D) (U) : x ∈ f U ↔ jyHit U (g U) x := by
    unfold f jyHit
    cases g U <;> simp [hx]
  have low (x) (hx : x ∈ D) : (H.filter fun U => x ∈ f U).card ≤ 2 := by
    have e : (H.filter fun U => x ∈ f U) = H.filter fun U => jyHit U (g U) x := by
      ext U
      simp only [mem_filter,hit x hx]
    rw [e]
    exact hg x hx
  refine ⟨⟨f,fun U _ => ?_,low⟩,jyCount S H f (fun x h => low x (sd h)) ?_⟩
  · unfold f
    split <;> simp
  intro U hu V hv ne
  obtain ⟨x,hx,u,v⟩ := cs U hu V hv ne (g U) (g V)
  exact ⟨x,hx,(hit x (sd hx) U).mpr u,(hit x (sd hx) V).mpr v⟩
