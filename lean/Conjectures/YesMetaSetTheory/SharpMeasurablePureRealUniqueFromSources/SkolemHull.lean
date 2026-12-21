import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullUncollapse
import YesMetaZFC.Model.SetTheory.ProjectTarski

/-! # 由两个参数块生成的 Skolem 壳

用原语言一元图式给出唯一取值。壳包含序数首段和尾集，并对存在见证闭合。
这个呈现同时用于凝聚、壳的包含关系和在壳上逐点固定。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- Devlin 的壳以小于 `a` 的序数和 `U` 中的尾部参数生成。 -/
structure SharpOrdinalHull_d (hn : Nonempty {x // M.mem x C})
    (a : (rt_model_l C hn).Domain) (U X : M.Domain) : Prop where
  nonempty : Nonempty {x // M.mem x X}
  subset : M.MemberSubset X C
  lower : M.MemberSubset a.val X
  tail : M.MemberSubset U X
  witness : ∀ {n} (φ : UnarySchema n) (ρ : Env (rt_model_l C hn) n),
    (∀ i, M.mem (ρ.bound i).val X) → (∃ x, φ.denote ρ x) →
    ∃ x, M.mem x.val X ∧ φ.denote ρ x
  generated : ∀ x : (rt_model_l C hn).Domain, M.mem x.val X ↔
    ∃ (n m : Nat) (p : Fin n → (rt_model_l C hn).Domain) (q : Fin m → (rt_model_l C hn).Domain)
      (φ : UnarySchema (n + m)),
      (∀ i, M.mem (p i).val a.val) ∧ (∀ i, M.mem (q i).val U) ∧
      ∀ y, φ.denote ⟨Fin.addCases p q, fun _ => x⟩ y ↔ y = x

variable {a b : ((rt_model_l C hn)).Domain} {U V X Y : M.Domain}

theoremₛ SharpOrdinalHull_d.elementary_l (h : SharpOrdinalHull_d hn a U X) :
    @Pe_d (rt_model_l X h.nonempty) ((rt_model_l C hn)) (fun x => ⟨x.val, h.subset _ x.property⟩) := by
  let H := rt_model_l X h.nonempty
  let incl : H.Domain → ((rt_model_l C hn)).Domain := fun x => ⟨x.val, h.subset _ x.property⟩
  let V (x : H.Domain) (y : ((rt_model_l C hn)).Domain) := incl x = y
  have total (x : H.Domain) : ∃ y, V x y := ⟨incl x, rfl⟩
  have mem {x y : H.Domain} {p q : ((rt_model_l C hn)).Domain} (hp : V x p) (hq : V y q) :
      H.mem x y ↔ ((rt_model_l C hn)).mem p q := by
    change incl x = p at hp
    change incl y = q at hq
    rw [← hp, ← hq]
    rfl
  have witness {n} (φ : UnarySchema n) (ρ : Env H n) (η : Env ((rt_model_l C hn)) n)
      (same : ∀ i, V (ρ.bound i) (η.bound i)) (existsWitness : ∃ y, φ.denote η y) :
      ∃ x y, V x y ∧ φ.denote η y := by
    obtain ⟨y, hy, truth⟩ := h.witness φ η (fun i =>
      (congrArg Subtype.val (same i)).symm ▸ (ρ.bound i).property) existsWitness
    exact ⟨⟨y.val, hy⟩, y, Subtype.ext rfl, truth⟩
  intro n φ closed ρ
  exact pc_tarski_l V total mem witness φ closed ρ (image_env_l incl ρ) (fun _ => rfl)

theoremₛ SharpOrdinalHull_d.mono_l (h : SharpOrdinalHull_d hn a U X)
    (g : SharpOrdinalHull_d hn b V Y) (ab : M.MemberSubset a.val b.val)
    (uv : M.MemberSubset U V) : M.MemberSubset X Y := by
  intro x hx
  let z : ((rt_model_l C hn)).Domain := ⟨x, h.subset _ hx⟩
  obtain_dep ⟨n, m, p, q, φ, lower, tail, define⟩ := (h.generated z).mp hx
  exact (g.generated z).mpr ⟨n, m, p, q, φ, fun i => ab _ (lower i), fun i => uv _ (tail i), define⟩

/-- 初等映射固定生成参数时，唯一性逐点固定整个壳。 -/
theoremₛ SharpOrdinalHull_d.fixed_l (h : SharpOrdinalHull_d hn a U X)
    {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d e)
    (low : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val a.val → e x = x)
    (high : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x)
    (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val X) : e x = x := by
  obtain_dep ⟨n, m, p, q, φ, pLow, qHigh, define⟩ := (h.generated x).mp hx
  let ρ : Env ((rt_model_l C hn)) (n + m) := ⟨Fin.addCases p q, fun _ => x⟩
  have same : (image_env_l e (ρ.push x)).bound = (ρ.push (e x)).bound := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change e (Fin.addCases p q j) = Fin.addCases p q j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.addCases_left] using low (p j) (pLow j)
    · simpa only [Fin.addCases_right] using high (q j) (qHigh j)
  exact (define (e x)).mp ((UnarySchema.denote_iff φ ρ (e x)).mpr
    ((Formula.closed_env_l φ.code.erase φ.code.closed same).mp
      ((elem φ.code.erase φ.code.closed (ρ.push x)).mp
        ((UnarySchema.denote_iff φ ρ x).mp ((define x).mpr rfl)))))

end YesMetaZFC.SetTheory.InnerModel
