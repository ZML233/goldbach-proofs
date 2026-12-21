import YesMetaZFC.Model.SetTheory.EM.FiniteSupport
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 由同一 EM 实现的词项重编号产生初等图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v w

variable {M N : Structure.{u}} {𝒞 : OrderedPairConvention}
variable (I : 𝒞.Interpretation M)

private theorem sharp_em_value_unique_l {n} {φ : Formula 0 (n + 1)}
    {a x y : N.Domain} {w : Fin n → N.Domain}
    (hx : St_value_d φ (fun _ => a) w a x) (hy : St_value_d φ (fun _ => a) w a y) :
    x = y := by
  rcases hx with hx | ⟨none, xa⟩
  · rcases hy with hy | ⟨none, _⟩
    · exact hy.2 x hx.1
    · exact (none ⟨x, hx⟩).elim
  · rcases hy with hy | ⟨_, ya⟩
    · exact (none ⟨y, hy⟩).elim
    · exact xa.trans ya.symm

private theorem sharp_em_value_exists_l {n} (φ : Formula 0 (n + 1))
    (a : N.Domain) (w : Fin n → N.Domain) :
    ∃ x, St_value_d φ (fun _ => a) w a x := by
  classical
  by_cases yes : ∃ x, St_unique_d φ (fun _ => a) w x
  · exact yes.imp fun _ hx => Or.inl hx
  · exact ⟨a, Or.inr ⟨yes, rfl⟩⟩

private theorem sharp_em_term_value_l {ω T : M.Domain} {G : Type u}
    (seed : G → N.Domain) (a : N.Domain) (t : Wt_term_m G (St_label_m I ω T)) :
    ∃ x, St_term_native_d I seed a t x ∧ ∀ y, St_term_native_d I seed a t y → y = x := by
  induction t with
  | gen b => exact ⟨seed b, rfl, fun _ hy => hy⟩
  | app l n ts ih =>
    obtain ⟨w, hw⟩ := wt_collect_l ih
    obtain ⟨x, hx⟩ := sharp_em_value_exists_l l.formula a (St_pad_m a w)
    refine ⟨x, ⟨w, fun i => (hw i).1, hx⟩, ?_⟩
    rintro y ⟨w', hs, hy⟩
    have same : w' = w := funext fun i => (hw i).2 (w' i) (hs i)
    subst w'
    exact sharp_em_value_unique_l hy hx

private theorem sharp_em_term_rename_l {ω T : M.Domain} {G : Type v} {H : Type w}
    (f : G → H) (seed : H → N.Domain) (a : N.Domain) (t : Wt_term_m G (St_label_m I ω T))
    (x : N.Domain) :
    St_term_native_d I seed a (t.subst fun i => .gen (f i)) x ↔
      St_term_native_d I (seed ∘ f) a t x := by
  induction t generalizing x with
  | gen b => rfl
  | app l n ts ih =>
    simp only [Wt_term_m.subst, St_term_native_d]
    exact exists_congr fun w => and_congr (forall_congr' fun i => ih i (w i)) Iff.rfl

/-- 赋值先读递增坐标及基集参数，末槽是真正命名的集合。 -/
def sharp_em_env_l {B : Type u} {n k : Nat} (a : N.Domain) (base : B → N.Domain)
    (s : Fin n → N.Domain) (r : Fin k → B) : Env N (n + k + 1) :=
  ⟨Fin.lastCases a (Fin.addCases s (fun i => base (r i))), fun _ => a⟩

/-- 蓝图的真值条件。命名谓词由赋值末槽中的集合解释。 -/
def SharpRelativeIndiscernibles_d {θ : M.Domain} {B : Type u}
    (a : N.Domain) (base : B → N.Domain) (g : {i // M.mem i θ} → N.Domain) : Prop :=
  ∀ {n k : Nat} (s t : Fin n → {i // M.mem i θ}) (r : Fin k → B),
    (∀ i j : Fin n, i < j → M.mem (s i).val (s j).val) →
    (∀ i j : Fin n, i < j → M.mem (t i).val (t j).val) →
    ∀ (p : Formula 1 (n + k + 1)) (_ : p.FreeClosed),
      Formula.satisfies (sharp_em_env_l a base (g ∘ s) r) p ↔
        Formula.satisfies (sharp_em_env_l a base (g ∘ t) r) p

/-- 有限组词项共同重编号。对其真实值的公式被编译成原支撑上的一个公式。 -/
private theorem sharp_em_term_formula_l (ext : Extensional N)
    {ω T θ : M.Domain} (ord : M.IsOrdinal θ) (extM : Extensional M)
    {B : Type u} (a : N.Domain) (base : B → N.Domain)
    (g h : {i // M.mem i θ} → N.Domain)
    (agree : ∀ (b : List {i // M.mem i θ}), b.Pairwise (fun i j => M.mem i.val j.val) →
      ∀ {k : Nat} (r : Fin k → B) (p : Formula 1 (b.length + k + 1)) (_ : p.FreeClosed),
        Formula.satisfies (sharp_em_env_l a base (g ∘ b.get) r) p ↔
          Formula.satisfies (sharp_em_env_l a base (h ∘ b.get) r) p)
    {n : Nat} (s : Fin n → Wt_term_m (B ⊕ {i // M.mem i θ}) (St_label_m I ω T))
    (p : Formula 1 n) (closed : p.FreeClosed) (ρ η : Env N n)
    (left : ∀ i, St_term_native_d I (Sum.elim base g) a (s i) (ρ.bound i))
    (right : ∀ i, St_term_native_d I (Sum.elim base h) a (s i) (η.bound i)) :
    Formula.satisfies ρ p ↔ Formula.satisfies η p := by
  let indices := (List.ofFn fun i => (s i).ord_support).flatten
  let bases := (List.ofFn fun i => (s i).base_support).flatten
  obtain ⟨b, inc, coverage⟩ := wt_ordinal_sort_l extM ord indices
  have hits {X : Type u} (f : Fin n → List X) (i : Fin n) {x} (hx : x ∈ f i) :
      x ∈ (List.ofFn f).flatten :=
    List.mem_flatten.mpr ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩
  obtain ⟨t, ht⟩ := wt_collect_l fun i => wt_parameters_reindex_l b bases (s i)
    (fun x hx => (coverage x).mpr (hits _ i hx)) (fun _ hx => hits _ i hx)
  let slot := wt_parameter_gen_l b bases
  let body (d : Nat) (v : Fin (b.length + bases.length + 1) → Term d) (w : Fin n → Term d) :
      Formula 1 d :=
    .conj (st_conj_m (fun i => pure_raise_m (st_term_m I (t i)
      (fun j => v j.castSucc) (v (Fin.last _)) (w i)))) (p.bind w)
  let q := st_bind_m n body
  have cq : q.FreeClosed := st_bind_closed_l body (fun _ v w cv cw =>
    ⟨st_conj_closed_l _ (fun i => pure_raise_closed_l _
        (st_term_closed_l I (t i) _ _ _ (fun j => cv j.castSucc) (cv (Fin.last _)) (cw i))),
      (Definitional.Formula.freeClosed_bind_iff_of_closed w cw p).mpr closed⟩)
  have read (c : {i // M.mem i θ} → N.Domain) (ξ : Env N n)
      (values : ∀ i, St_term_native_d I (Sum.elim base c) a (s i) (ξ.bound i)) :
      Formula.satisfies (sharp_em_env_l a base (c ∘ b.get) bases.get) q ↔
        Formula.satisfies ξ p := by
    let τ := sharp_em_env_l a base (c ∘ b.get) bases.get
    let seeds : (B ⊕ {i // M.mem i θ}) → N.Domain := Sum.elim base c
    have slot_read (j : Fin (b.length + bases.length)) : τ.bound j.castSucc = seeds (slot j) := by
      refine Fin.addCases (motive := fun j => τ.bound j.castSucc = seeds (slot j))
        (fun i => ?_) (fun i => ?_) j
      · simp only [τ, sharp_em_env_l, slot, wt_parameter_gen_l, Fin.lastCases_castSucc,
          Fin.addCases_left] <;> rfl
      · simp only [τ, sharp_em_env_l, slot, wt_parameter_gen_l, Fin.lastCases_castSucc,
          Fin.addCases_right] <;> rfl
    have query : Formula.satisfies τ q ↔
        ∃ w : Fin n → N.Domain, (∀ i, St_term_native_d I seeds a (s i) (w i)) ∧
          Formula.satisfies (⟨w, fun _ => a⟩ : Env N n) p := by
      change Definitional.Semantics.satisfies Semantics.interpretation τ (st_bind_m n body) ↔ _
      apply st_bind_sat_l
      intro d υ v w hv _
      change Formula.satisfies υ (body d v w) ↔ _
      simp only [body, Formula.satisfies_conj_iff]
      have hconj : Formula.satisfies υ (st_conj_m (fun i => pure_raise_m
          (st_term_m I (t i) (fun j => v j.castSucc) (v (Fin.last _)) (w i)))) ↔
          ∀ i, Formula.satisfies υ (pure_raise_m (st_term_m I (t i)
            (fun j => v j.castSucc) (v (Fin.last _)) (w i))) := st_conj_sat_l υ _
      rw [hconj]
      refine and_congr (forall_congr' fun i => ?_) ?_
      · refine (pure_raise_sat_l _ υ).trans ((st_term_native_sat_l I ext (t i) υ
          (fun j => v j.castSucc) (v (Fin.last _)) (w i)).trans ?_)
        have params : (fun j => (v j.castSucc).eval υ) = seeds ∘ slot :=
          funext fun j => (hv j.castSucc).trans (slot_read j)
        have named : (v (Fin.last _)).eval υ = a :=
          (hv (Fin.last _)).trans (by simp only [τ, sharp_em_env_l, Fin.lastCases_last])
        rw [params, named, ← ht i]
        exact (sharp_em_term_rename_l I slot seeds a (t i) ((w i).eval υ)).symm
      · exact (Formula.satisfies_bind υ w p).trans (Formula.closed_env_l p closed rfl)
    refine query.trans ⟨?_, fun yes => ⟨ξ.bound, values,
      (Formula.closed_env_l p closed (ρ := ξ)
        (η := ⟨ξ.bound, fun _ => a⟩) rfl).mp yes⟩⟩
    rintro ⟨w, hw, yes⟩
    apply (Formula.closed_env_l p closed (ρ := ⟨w, fun _ => a⟩) (η := ξ) ?_).mp yes
    funext i
    obtain ⟨x, _, unique⟩ := sharp_em_term_value_l I seeds a (s i)
    exact (unique _ (hw i)).trans (unique _ (values i)).symm
  exact (read g ρ left).symm.trans ((agree b inc bases.get q cq).trans (read h η right))

/-- 由实际词项的相同语法定义移位。基集参数保持，坐标按同一个保序重编号移动。 -/
theorem sharp_relative_em_shift_l (ext : Extensional N) (extM : Extensional M)
    {ω T θ : M.Domain} (ord : M.IsOrdinal θ)
    {B : Type u} (a : N.Domain) (base : B → N.Domain)
    (g : {i // M.mem i θ} → N.Domain)
    (ind : SharpRelativeIndiscernibles_d a base g)
    (h : {i // M.mem i θ} → {i // M.mem i θ})
    (increasing : ∀ i j, M.mem i.val j.val → M.mem (h i).val (h j).val)
    (covers : ∀ x : N.Domain, ∃ t : Wt_term_m (B ⊕ {i // M.mem i θ}) (St_label_m I ω T),
      St_term_native_d I (Sum.elim base g) a t x) :
    ∃ f : N.Domain → N.Domain, Pe_d f ∧
      (∀ (t : Wt_term_m (B ⊕ {i // M.mem i θ}) (St_label_m I ω T)) {x y},
        St_term_native_d I (Sum.elim base g) a t x →
        St_term_native_d I (Sum.elim base (g ∘ h)) a t y → f x = y) ∧
      (∀ i, f (base i) = base i) ∧ ∀ i, f (g i) = g (h i) := by
  classical
  let seeds₀ : (B ⊕ {i // M.mem i θ}) → N.Domain := Sum.elim base g
  let seeds₁ : (B ⊕ {i // M.mem i θ}) → N.Domain := Sum.elim base (g ∘ h)
  have truth {n : Nat} :=
    sharp_em_term_formula_l I (ω := ω) (T := T) ext ord extM a base g (g ∘ h) (by
      intro b hb k r p cp
      have pair (i j : Fin b.length) (ij : i < j) : M.mem (b.get i).val (b.get j).val :=
        (List.pairwise_iff_getElem.mp hb) i.val j.val i.isLt j.isLt ij
      exact ind b.get (h ∘ b.get) r pair (fun i j ij => increasing _ _ (pair i j ij)) p cp)
    (n := n)
  let s (x : N.Domain) := Classical.choose (covers x)
  have hs (x : N.Domain) : St_term_native_d I seeds₀ a (s x) x :=
    Classical.choose_spec (covers x)
  have total (x : N.Domain) := sharp_em_term_value_l I seeds₁ a (s x)
  let f (x : N.Domain) : N.Domain := Classical.choose (total x)
  have hf (x : N.Domain) : St_term_native_d I seeds₁ a (s x) (f x) :=
    (Classical.choose_spec (total x)).1
  have read (t : Wt_term_m (B ⊕ {i // M.mem i θ}) (St_label_m I ω T)) {x y}
      (hx : St_term_native_d I seeds₀ a t x) (hy : St_term_native_d I seeds₁ a t y) : f x = y := by
    let terms : Fin 2 → Wt_term_m (B ⊕ {i // M.mem i θ}) (St_label_m I ω T) :=
      Fin.cases (s x) (fun _ => t)
    let ρ : Env N 2 := ⟨fun _ => x, fun _ => a⟩
    let η : Env N 2 := ⟨Fin.cases (f x) (fun _ => y), fun _ => a⟩
    let p : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
    have cp : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩
    have hp := truth terms p cp ρ η (Fin.cases (hs x) (fun _ => hx))
      (Fin.cases (hf x) (fun _ => hy))
    exact (Formula.satisfies_extensionalEq_iff_eq ext η .newest (.bound 1)).mp
      (hp.mp ((Formula.satisfies_extensionalEq_iff_eq ext ρ .newest (.bound 1)).mpr rfl))
  refine ⟨f, ?_, read, fun i => read (.gen (.inl i)) rfl rfl,
    fun i => read (.gen (.inr i)) rfl rfl⟩
  intro n p cp ρ
  exact truth (fun i => s (ρ.bound i)) p cp ρ (image_env_l f ρ)
    (fun i => hs (ρ.bound i)) (fun i => hf (ρ.bound i))

end YesMetaZFC.SetTheory.InnerModel
