import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.SkolemHull
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # 将混合壳中的候选序数拉回较小的壳

存在公式同时绑定较低的参数块和唯一的项值。尾部参数以及区间的上端
保持固定，故原区间中的见证会在较小的壳里给出对应见证。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {N : Structure.{u}}

private noncomputable def sharp_gap_body_m {n m : Nat} (φ : UnarySchema (n + m))
    (d : Nat) (p : Fin (m + 2) → Term d) (w : Fin n → Term d) : Formula 1 d :=
  let v : Fin (n + m) → Term d := Fin.addCases w (fun i : Fin m => p i.succ.succ)
  .conj (st_conj_m (fun i => .mem (w i) (p 0))) (.existsE
    (.conj (.neg (.mem .newest (p 0).weaken)) (.conj (.mem .newest (p 1).weaken)
      (.conj (pred_m φ (fun i => (v i).weaken) .newest)
        (.forallE (.imp (pred_m φ (fun i => (v i).weaken.weaken) .newest)
          (Formula.extensionalEq .newest (.bound 1))))))))

private theoremₛ sharp_gap_closed_l {n m : Nat} (φ : UnarySchema (n + m)) :
    (st_bind_m n (sharp_gap_body_m φ)).FreeClosed := by
  apply st_bind_closed_l
  intro d p w hp hw
  let v : Fin (n + m) → Term d := Fin.addCases w (fun j : Fin m => p j.succ.succ)
  have support : ∀ i : Fin (n + m), (v i).freeSupport = [] := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [v, Fin.addCases_left] using hw i
    · simpa only [v, Fin.addCases_right] using hp i.succ.succ
  have weaken {k} (t : Term k) (h : t.freeSupport = []) : t.weaken.freeSupport = [] :=
    (Definitional.Term.freeSupport_weaken t).trans h
  exact ⟨st_conj_closed_l _ (fun i => ⟨hw i, hp 0⟩),
    ⟨⟨rfl, weaken _ (hp 0)⟩, ⟨⟨rfl, weaken _ (hp 1)⟩,
      ⟨pred_m_freeClosed φ _ _ (fun i => weaken _ (support i)) rfl,
        ⟨pred_m_freeClosed φ _ _ (fun i => weaken _ (weaken _ (support i))) rfl,
          (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩⟩⟩⟩⟩⟩

private theoremₛ sharp_gap_sat_l {n m : Nat} (ext : Extensional N)
    (φ : UnarySchema (n + m)) (ρ : Env N (m + 2)) :
    Formula.satisfies ρ (st_bind_m n (sharp_gap_body_m φ)) ↔
      ∃ w : Fin n → N.Domain, (∀ i, N.mem (w i) (ρ.bound 0)) ∧
        ∃ y, ¬ N.mem y (ρ.bound 0) ∧ N.mem y (ρ.bound 1) ∧
          (∀ z, φ.denote ⟨Fin.addCases w (fun i : Fin m => ρ.bound i.succ.succ), ρ.free⟩ z ↔ z = y) := by
  apply st_bind_sat_l
  intro d η p w hp free
  let v : Fin (n + m) → Term d := Fin.addCases w (fun i : Fin m => p i.succ.succ)
  let σ : Env N (n + m) :=
    ⟨Fin.addCases (fun i => (w i).eval η) (fun i : Fin m => ρ.bound i.succ.succ), ρ.free⟩
  have parameters : (fun i => (v i).eval η) = σ.bound := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [v, σ, Fin.addCases_left]
    · simpa only [v, σ, Fin.addCases_right] using hp j.succ.succ
  have first (y : N.Domain) : Formula.satisfies (η.push y) (pred_m φ (fun i => (v i).weaken) .newest) ↔
      φ.denote σ y := by
    refine (pred_sat_l N φ (η.push y) _ .newest).trans ?_
    have same : (⟨fun i => (v i).weaken.eval (η.push y), η.free⟩ : Env N (n + m)) = σ := by
      rw [Env.mk.injEq]
      exact ⟨(funext fun i => by rw [Definitional.Term.eval_weaken]).trans parameters, free⟩
    exact Iff.of_eq (congrArg (fun a => φ.denote a y) same)
  have second (y z : N.Domain) :
      Formula.satisfies ((η.push y).push z) (pred_m φ (fun i => (v i).weaken.weaken) .newest) ↔
      φ.denote σ z := by
    refine (pred_sat_l N φ ((η.push y).push z) _ .newest).trans ?_
    have same : (⟨fun i => (v i).weaken.weaken.eval ((η.push y).push z), η.free⟩ : Env N (n + m)) = σ := by
      rw [Env.mk.injEq]
      exact ⟨(funext fun i => by rw [Definitional.Term.eval_weaken, Definitional.Term.eval_weaken]).trans parameters, free⟩
    exact Iff.of_eq (congrArg (fun a => φ.denote a z) same)
  have low : Formula.satisfies η (st_conj_m (fun i => .mem (w i) (p 0))) ↔
      ∀ i, N.mem ((w i).eval η) (ρ.bound 0) := by
    refine (st_conj_sat_l η _).trans (forall_congr' fun i => ?_)
    change Formula.satisfies η (.mem (w i) (p 0)) ↔ _
    rw [Formula.satisfies_mem_iff, hp 0]
  change Formula.satisfies η (sharp_gap_body_m φ d p w) ↔ _
  unfold sharp_gap_body_m
  rw [Formula.satisfies_conj_iff]
  refine and_congr low ((Formula.satisfies_exists_iff η _).trans (exists_congr fun y => ?_))
  have previous (z : N.Domain) : (.bound 1 : Term (d + 2)).eval ((η.push y).push z) = y := rfl
  simp only [v] at first second
  simp only [Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_extensionalEq_iff_eq ext,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, previous,
    hp 0, hp 1, first, second]
  change (¬ N.mem y (ρ.bound 0) ∧ N.mem y (ρ.bound 1) ∧
    (φ.denote σ y ∧ ∀ z, φ.denote σ z → z = y)) ↔ _
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  exact ⟨fun ⟨hy, only⟩ z => ⟨only z, fun eq => eq.symm ▸ hy⟩,
    fun unique => ⟨(unique y).mpr rfl, fun z => (unique z).mp⟩⟩

variable {M : Structure.{u}} {C U X Y : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- Devlin §4.2 Claim 2 的拉回步骤。混合壳里的中间序数在原尾壳中
    给出一个对应序数，其下界从 `e a` 变回 `a`。 -/
theoremₛ sharp_hull_gap_pull_l (ext : Extensional ((rt_model_l C hn)))
    {a b : ((rt_model_l C hn)).Domain} {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain}
    (elem : Pe_d e) (hb : e b = b) (fixed : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x)
    (original : SharpOrdinalHull_d hn a U X) (mixed : SharpOrdinalHull_d hn (e a) U Y)
    (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val Y)
    (lower : ¬ M.mem x.val (e a).val) (upper : M.mem x.val b.val) :
    ∃ y : ((rt_model_l C hn)).Domain, M.mem y.val X ∧ ¬ M.mem y.val a.val ∧ M.mem y.val b.val := by
  obtain_dep ⟨n, m, p, q, φ, low, high, define⟩ := (mixed.generated x).mp hx
  let ρ : Env ((rt_model_l C hn)) (m + 2) := ⟨Fin.cases a (Fin.cases b q), fun _ => x⟩
  let η : Env ((rt_model_l C hn)) (m + 2) := ⟨Fin.cases (e a) (Fin.cases b q), fun _ => x⟩
  let ψ : Formula 1 (m + 2) := st_bind_m n (sharp_gap_body_m φ)
  have closed : ψ.FreeClosed := sharp_gap_closed_l φ
  have hit : Formula.satisfies η ψ :=
    (sharp_gap_sat_l ext φ η).mpr ⟨p, low, x, lower, upper, define⟩
  have same : (image_env_l e ρ).bound = η.bound := by
    funext i
    exact Fin.cases rfl (Fin.cases hb (fun j => fixed (q j) (high j))) i
  have h := (sharp_gap_sat_l ext φ ρ).mp ((elem ψ closed ρ).mpr
    ((Formula.closed_env_l (ρ := image_env_l e ρ) (η := η) ψ closed same).mpr hit))
  obtain_dep ⟨p', low', y, hy₁, hy₂, unique⟩ := h
  let τ : Env ((rt_model_l C hn)) (n + m) := ⟨Fin.addCases p' q, fun _ => x⟩
  let τ' : Env ((rt_model_l C hn)) (n + m) := ⟨Fin.addCases p' q, fun _ => y⟩
  have unique' z : φ.denote τ' z ↔ z = y :=
    (UnarySchema.denote_iff φ τ' z).trans
      ((Formula.closed_env_l (ρ := τ'.push z) (η := τ.push z) φ.code.erase φ.code.closed rfl).trans
        ((UnarySchema.denote_iff φ τ z).symm.trans (unique z)))
  exact ⟨y, (original.generated y).mpr ⟨n, m, p', q, φ, low', high, unique'⟩, hy₁, hy₂⟩

end YesMetaZFC.SetTheory.InnerModel
