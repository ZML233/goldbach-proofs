import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.RemarkableEmbeddings
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # Devlin 的尾部项值等式

将同一个标准项在两条尾块上求值。当原值落在首个尾坐标之下，
尾块搬运固定该值，同时按原语言图式搬运项的求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M N : Structure.{u}} {𝒞 : OrderedPairConvention}
variable {I : 𝒞.Interpretation M} {ω T : M.Domain}

private theoremₛ sharp_term_image_l {k : Nat} {e : N.Domain → N.Domain} (elem : Pe_d e)
    (ext : Extensional N) (v : Fin k → N.Domain) (u x : N.Domain)
    (t : Wt_term_m (Fin k) (St_label_m I ω T)) :
    St_term_native_d I v u t x ↔
      St_term_native_d I (fun i => e (v i)) (e u) t (e x) := by
  let ρ : Env N (k + 1 + 1) := ⟨Fin.lastCases x (Fin.lastCases u v), fun _ => u⟩
  let args (i : Fin k) : Term (k + 1 + 1) := .bound i.castSucc.castSucc
  let dflt : Term (k + 1 + 1) := .bound (Fin.last k).castSucc
  let output : Term (k + 1 + 1) := .bound (Fin.last (k + 1))
  let φ := st_term_m I t args dflt output
  have closed : φ.FreeClosed := st_term_closed_l I t args dflt output (fun _ => rfl) rfl rfl
  have arg (i : Fin k) : (args i).eval ρ = v i := by
    simp only [args, ρ, Definitional.Term.eval, Fin.lastCases_castSucc]
  have defaultValue : dflt.eval ρ = u := by
    simp only [dflt, ρ, Definitional.Term.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  have resultValue : output.eval ρ = x := by
    simp only [output, ρ, Definitional.Term.eval, Fin.lastCases_last]
  have source := st_term_native_sat_l I ext t ρ args dflt output
  have target := st_term_native_sat_l I ext t (image_env_l e ρ) args dflt output
  simp only [arg, defaultValue, resultValue] at source
  simp only [eval_image_env_l, arg, defaultValue, resultValue] at target
  exact source.symm.trans ((pure_raise_sat_l φ ρ).symm.trans
    ((elem (pure_raise_m φ) (pure_raise_closed_l φ closed) ρ).trans
      ((pure_raise_sat_l φ (image_env_l e ρ)).trans target)))

private theoremₛ sharp_term_unique_l {G : Type v} (a : G → N.Domain) (u : N.Domain)
    (t : Wt_term_m G (St_label_m I ω T)) {x y : N.Domain}
    (vx : St_term_native_d I a u t x) (vy : St_term_native_d I a u t y) : x = y := by
  induction t generalizing x y with
  | gen g =>
    change x = a g at vx
    change y = a g at vy
    exact vx.trans vy.symm
  | app l n t ih =>
    change ∃ w : Fin n → N.Domain, (∀ i, St_term_native_d I a u (t i) (w i)) ∧
      St_value_d l.formula (fun _ => u) (St_pad_m u w) u x at vx
    change ∃ w : Fin n → N.Domain, (∀ i, St_term_native_d I a u (t i) (w i)) ∧
      St_value_d l.formula (fun _ => u) (St_pad_m u w) u y at vy
    obtain_dep ⟨w, hw, wx⟩ := vx
    obtain_dep ⟨v, hv, vy⟩ := vy
    have same : w = v := funext fun i => ih i (hw i) (hv i)
    subst v
    rcases wx with ux | ⟨none, ex⟩
    · rcases vy with uy | ⟨none, _⟩
      · exact (ux.2 y uy.1).symm
      · exact (none ⟨x, ux⟩).elim
    · rcases vy with uy | ⟨_, ey⟩
      · exact (none ⟨y, uy⟩).elim
      · exact ex.trans ey.symm

/-- 对固定的头部和两个分离的递增尾块，尾块下方的项值保持。
    标准标签和原递归项是 EM 构造已有的实际语法。 -/
def SharpRemarkable_d (I : 𝒞.Interpretation M) (ω T : M.Domain) (P : N.Domain → Prop) : Prop :=
  ∀ {r n : Nat} (c : Fin r → N.Domain) (a b : Fin (n + 1) → N.Domain)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m I ω T)),
    (∀ i, P (a i)) → (∀ i, P (b i)) →
    (∀ i k : Fin (n + 1), i.val < k.val → N.mem (a i) (a k)) →
    (∀ i k : Fin (n + 1), i.val < k.val → N.mem (b i) (b k)) →
    (∀ i k, N.mem (a i) (b k)) → (∀ i, N.mem (c i) (a 0)) →
    ∀ u x, N.mem u (a 0) → N.mem x (a 0) →
      St_term_native_d I (Fin.addCases c a) u t x →
      St_term_native_d I (Fin.addCases c b) u t x ∧
        ∀ y, St_term_native_d I (Fin.addCases c b) u t y → x = y

/-- 把原尾块逐项搬到后一尾块，项值以及默认值均留在固定初段。 -/
theoremₛ SharpTailMoves_d.remarkable_l {P : N.Domain → Prop} (moves : SharpTailMoves_d P)
    (ext : Extensional N) (tr : ∀ x, P x → N.TransitiveSet x) :
    SharpRemarkable_d I ω T P := by
  intro r n c a b t ha hb ia ib sep head u x hu hx value
  obtain_dep ⟨e, elem, action, fixed⟩ :=
    moves.move_block_l a b ha hb ia ib (fun i => sep i i) (fun i => tr _ (ha i))
  have args : (fun i => e (Fin.addCases c a i)) = Fin.addCases c b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using fixed (c j) (head j)
    · simpa only [Fin.addCases_right] using action j
  have target := (sharp_term_image_l elem ext (Fin.addCases c a) u x t).mp value
  rw [args, fixed u hu, fixed x hx] at target
  exact ⟨target, fun _ other => sharp_term_unique_l (Fin.addCases c b) u t target other⟩

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 在记录第 10 轮公式实数所用的同一实际值域上得到 Devlin 项值等式。 -/
theoremₛ sharp_tail_history_remarkable_l (ZC : M.Models ZFC)
    {κ θ U F c R b E H : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e) (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U F)
    (large : ∀ i V, Rd_entry_d i V F →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V)
    (bC : M.mem b C) (empty : ∀ x, ¬ M.mem x b)
    (read : ∀ i x, Rd_entry_d i x E ↔
      M.mem i θ ∧ Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
        ω c C b γ.val F i x)
    (range : ∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) :
    SharpRemarkable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T
      (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) := by
  let Z := ZFC.models_zf_l ZC
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  obtain_dep ⟨ord, moves⟩ := sharp_tail_history_moves_l ZC hw standard model card wκ layer height
    γ critical e elem moved fixedLower fixedBase base history large bC empty read range
  have tailTransitive : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val H → ((rt_model_l C hn)).TransitiveSet x := by
    intro x hx y hxy z hzy
    exact (ord x.val hx).transitive y.val hxy z.val hzy
  intro r n
  exact moves.remarkable_l (I := kp_pair_l (ZF.modelsKP Z)) (ω := ω) (T := T)
    (rt_model_ext_l Z.1 tr hn) tailTransitive (r := r) (n := n)

end YesMetaZFC.SetTheory.InnerModel
