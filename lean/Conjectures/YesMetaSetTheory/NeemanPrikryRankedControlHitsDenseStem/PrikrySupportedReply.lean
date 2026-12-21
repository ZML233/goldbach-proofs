import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryMeasure
import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikrySupportGround

/-! # 测度一应答在相邻支撑中的选取

在当前支撑反射一整块原测度一的应答值。分支命中该块后，再在下一支撑中
反射使策略取到该分支值的实际出招。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Model.Forcing.Internal

universe u v w k
variable {M : Structure.{u}} {E : Structure.{v}} {L : Structure.{w}} {K : Structure.{k}}

private noncomputable def prikry_reply_m : Formula 1 3 :=
  Formula.existsMem (.bound 2) (entry_m .newest (.bound 1) (.bound 2))

private theorem prikry_reply_closed_l : prikry_reply_m.FreeClosed := by
  unfold prikry_reply_m
  exact (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, entry_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem prikry_reply_sat_l (ext : Extensional E) (ρ : Env E 3) :
    Formula.satisfies ρ prikry_reply_m ↔
      ∃ A, E.mem A (ρ.bound 2) ∧ Entry_d E A (ρ.bound 0) (ρ.bound 1) := by
  simp only [prikry_reply_m, Formula.satisfies_existsMem_iff, entry_sat_l E ext] <;> rfl

private noncomputable def prikry_reply_cover_m : Formula 1 3 :=
  Formula.forallMem .newest
    (Formula.existsMem (.bound 3) (entry_m .newest (.bound 1) (.bound 3)))

private theorem prikry_reply_cover_closed_l : prikry_reply_cover_m.FreeClosed := by
  unfold prikry_reply_cover_m
  exact (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
    (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, entry_m_freeClosed _ _ _ rfl rfl rfl⟩⟩

private theorem prikry_reply_cover_sat_l (ext : Extensional E) (ρ : Env E 3) :
    Formula.satisfies ρ prikry_reply_cover_m ↔
      ∀ x, E.mem x (ρ.bound 0) → ∃ A, E.mem A (ρ.bound 2) ∧ Entry_d E A x (ρ.bound 1) := by
  simp only [prikry_reply_cover_m, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, entry_sat_l E ext] <;> rfl

/-- Neeman 4.6.6 的单轮选取。先在当前支撑得到原测度一见证，再在下一支撑
    取到使策略应答恰为分支值的出招。选出的出招来自原测度定义域。 -/
theorem prikry_supported_reply_l (Z : E.Models ZF) (ZK : K.Models ZF)
    (e : M.Domain → E.Domain) (f : L.Domain → E.Domain) (g : K.Domain → E.Domain)
    (first : Pe_d f) (next : Pe_d g)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (increasing : ∀ a, ∃ b, g b = f a)
    (support : M.Domain → Prop)
    (trace : ∀ a, (∃ b, f b = e a) ↔ support a)
    {U : M.Domain} {D H x : E.Domain}
    (measureIn : ∃ u, f u = e U) (graphIn : ∃ h, f h = H) (valueIn : ∃ b, g b = x)
    (complete : PrikryMeasureComplete_d D (e U))
    (reply : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H (e U) D)
    (legal : ∀ A y, Entry_d E A y H → E.mem y A)
    (hit : ∀ A, M.mem A U → support A → E.mem x (e A)) :
    ∃ A, M.mem A U ∧ E.mem x (e A) ∧ Entry_d E (e A) x H ∧ ∃ b, g b = e A := by
  obtain ⟨u, hu⟩ := measureIn
  obtain ⟨h, hh⟩ := graphIn
  obtain ⟨Y, read, V, hV, VY⟩ :=
    prikry_response_image_l Z complete reply (fun A y edge => legal A y edge)
  let ρ : Env L 2 := ⟨Fin.cases h (fun _ => u), fun _ => u⟩
  let φ : Formula 1 2 := Formula.existsMem (.bound 1) prikry_reply_cover_m
  have closed : φ.FreeClosed :=
    (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, prikry_reply_cover_closed_l⟩
  have target : Formula.satisfies (image_env_l f ρ) φ := by
    refine (Formula.satisfies_existsMem_iff _ _ _).mpr ⟨V, ?_, ?_⟩
    · change E.mem V (f u)
      exact hu.symm ▸ hV
    · apply (prikry_reply_cover_sat_l Z.1 _).mpr
      intro y hy
      change E.mem y V at hy
      change ∃ A, E.mem A (f u) ∧ Entry_d E A y (f h)
      rw [hu, hh]
      exact (read y).mp (VY y hy)
  obtain ⟨w, hw, cover⟩ := (Formula.satisfies_existsMem_iff ρ (.bound 1) prikry_reply_cover_m).mp
    ((first φ closed ρ).mpr target)
  have fwU : E.mem (f w) (e U) := hu ▸ (em_member_l f first w u).mp hw
  obtain ⟨W, hW, eW⟩ := (full U (f w)).mp fwU
  have supported : support W := (trace W).mp ⟨w, eW.symm⟩
  have xw : E.mem x (f w) := eW ▸ hit W hW supported
  have witnesses := (prikry_reply_cover_sat_l Z.1 (image_env_l f (ρ.push w))).mp
    ((first prikry_reply_cover_m prikry_reply_cover_closed_l (ρ.push w)).mp cover) x xw
  change (∃ A, E.mem A (f u) ∧ Entry_d E A x (f h)) at witnesses
  rw [hu, hh] at witnesses
  obtain ⟨u', gu⟩ := increasing u
  obtain ⟨h', gh⟩ := increasing h
  obtain ⟨x', gx⟩ := valueIn
  have hU : g u' = e U := gu.trans hu
  have hH : g h' = H := gh.trans hh
  let η : Env K 3 := ⟨fun i => [x', h', u'].get i, fun _ => u'⟩
  have target' : Formula.satisfies (image_env_l g η) prikry_reply_m := by
    apply (prikry_reply_sat_l Z.1 _).mpr
    change ∃ A, E.mem A (g u') ∧ Entry_d E A (g x') (g h')
    rw [hU, gx, hH]
    exact witnesses
  obtain ⟨A, hA, Ah⟩ := (prikry_reply_sat_l ZK.1 η).mp
    ((next prikry_reply_m prikry_reply_closed_l η).mpr target')
  have imageA : E.mem (g A) (e U) := hU ▸ (em_member_l g next A u').mp hA
  have imageReply : Entry_d E (g A) x H := by
    simpa only [gx, hH] using (em_entry_l ZK.1 Z.1 g next A x' h').mp Ah
  obtain ⟨a, ha, ea⟩ := (full U (g A)).mp imageA
  have actualReply : Entry_d E (e a) x H := ea.symm ▸ imageReply
  exact ⟨a, ha, legal (e a) x actualReply, actualReply, A, ea.symm⟩

section SmallForcing

variable {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
variable (j : M.Domain → N.Domain) {P R z : M.Domain} {G : N.Domain → Prop}

include Z in
/-- 从地面支撑嵌入及全部小力迫条件的原像取得当前扩张支撑。
    下一支撑覆盖当前支撑名称的值，即可沿给定分支值继续出招。 -/
theorem prikry_supported_reply_of_small_forcing_l
    (elementary : Pe_d j) (order : Cond_order_d M P R z)
    (generic : Generic_d N (j P) (j R) (j z) G)
    (conditions : ∀ q, N.mem q (j P) → ∃ p, M.mem p P ∧ j p = q)
    (ZExt : ((extension_l N W (j P) (j R) (j z) G)).Models ZF) (ZK : K.Models ZF)
    (e : N.Domain → ((extension_l N W (j P) (j R) (j z) G)).Domain) (g : K.Domain → ((extension_l N W (j P) (j R) (j z) G)).Domain)
    (next : Pe_d (M := K) (N := (extension_l N W (j P) (j R) (j z) G)) g)
    (ground : ∀ a, Gval_d N (j P) (j R) (j z) G a (e a))
    (nextNames : ∀ t y, Qval_d N (j P) (j R) (j z) G (j t) y → ∃ b, g b = y)
    {U : N.Domain} {D H x : ((extension_l N W (j P) (j R) (j z) G)).Domain}
    (measureIn : ∃ u, j u = U)
    (graphIn : ∃ t, Qval_d N (j P) (j R) (j z) G (j t) H)
    (valueIn : ∃ b, g b = x)
    (complete : PrikryMeasureComplete_d (M := (extension_l N W (j P) (j R) (j z) G)) D (e U))
    (reply : ((extension_l N W (j P) (j R) (j z) G)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZExt)) H (e U) D)
    (legal : ∀ A y, Entry_d ((extension_l N W (j P) (j R) (j z) G)) A y H → ((extension_l N W (j P) (j R) (j z) G)).mem y A)
    (hit : ∀ A, N.mem A U → (∃ a, j a = A) → ((extension_l N W (j P) (j R) (j z) G)).mem x (e A)) :
    ∃ A, N.mem A U ∧ ((extension_l N W (j P) (j R) (j z) G)).mem x (e A) ∧
      Entry_d ((extension_l N W (j P) (j R) (j z) G)) (e A) x H ∧ ∃ b, g b = e A := by
  obtain ⟨f, fElem, e', _, full, checks, names, trace⟩ :=
    prikry_support_ground_image_l Z W j elementary order generic conditions
  have targetOrder := em_order_l Z.1 W.1 j elementary order
  have groundEq a : e' a = e a :=
    (checks a).unique_l targetOrder W generic (ground a)
  have full' (a : N.Domain) (y : ((extension_l N W (j P) (j R) (j z) G)).Domain) :
      ((extension_l N W (j P) (j R) (j z) G)).mem y (e a) ↔ ∃ t, N.mem t a ∧ e t = y := by
    simpa only [groundEq] using full a y
  have trace' (a : N.Domain) : (∃ b, f b = e a) ↔ ∃ c, j c = a := by
    simpa only [groundEq] using trace a
  have increasing a : ∃ b, g b = f a := by
    obtain ⟨t, val⟩ := (names (f a)).mp ⟨a, rfl⟩
    exact nextNames t (f a) val
  exact prikry_supported_reply_l (L := extension_l M Z P R z (fun p => G (j p)))
    (E := (extension_l N W (j P) (j R) (j z) G)) ZExt ZK e f g fElem next full' increasing
    (fun a => ∃ c, j c = a) trace' ((trace' U).mpr measureIn) ((names H).mpr graphIn)
    valueIn complete reply legal hit

end SmallForcing

end YesMetaZFC.SetTheory.LargeCardinal
