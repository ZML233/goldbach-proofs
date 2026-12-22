import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikryGameFollow
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameSupportedData

/-! # 同一内部稠密集的图 17 终止茎

从递增且覆盖整个扩张的支撑选取共同起点。用相邻支撑中的原茎恢复
分支的实际新坐标，由原测度图和当前茎恢复同一个旧测度。原 II 策略
据此沿分支下降，给同一内部稠密集产生原分支茎。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} {L : Structure.{v}} {K : Structure.{w}}
variable (Z : M.Models ZF)

private theorem prikry_game_supported_empty_l (theory : M.Models ZF)
    (j : L.Domain → M.Domain) (elem : Pe_d j)
    (parameter : L.Domain) {e : M.Domain} (empty : ∀ x, ¬ M.mem x e) : ∃ x, j x = e := by
  let ρ : Env L 1 := ⟨fun _ => parameter, fun _ => parameter⟩
  let φ : Formula 1 2 := Formula.isEmpty .newest
  have closed : φ.FreeClosed := Formula.isEmpty_freeClosed _ rfl
  have read (η : Env M 2) : Formula.satisfies η φ ↔ ∀ x, ¬ M.mem x (η.bound 0) :=
    Formula.satisfies_isEmpty_iff η .newest
  have target : Formula.satisfies (image_env_l j ρ) (.existsE φ) :=
    (Formula.satisfies_exists_iff _ _).mpr ⟨e, (read ((image_env_l j ρ).push e)).mpr empty⟩
  obtain ⟨a, ha⟩ := (Formula.satisfies_exists_iff ρ φ).mp
    ((elem (.existsE φ) closed ρ).mpr target)
  have moved := (elem φ closed (ρ.push a)).mp ha
  rw [image_env_push_l] at moved
  have imageEmpty := (read ((image_env_l j ρ).push (j a))).mp moved
  exact ⟨a, theory.1.eq_of_same_members (j a) e (fun x => iff_of_false (imageEmpty x) (empty x))⟩

/-- 相邻两个茎均在下一支撑中时，唯一的追加坐标也在那里。 -/
private theorem prikry_branch_value_support_l (j : L.Domain → M.Domain) (elem : Pe_d j)
    {ω s t : L.Domain} {x : M.Domain} (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (j ω) (j t) (j s) x) :
    ∃ a, j a = x := by
  let ρ : Env L 3 := ⟨fun i => [s, t, ω].get i, fun _ => s⟩
  let φ : Formula 1 4 :=
    fseq_end_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := fseq_end_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have read (η : Env M 4) : Formula.satisfies η φ ↔
      Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) :=
    fseq_end_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 η _ _ _ _
  have target : Formula.satisfies (image_env_l j ρ) (.existsE φ) :=
    (Formula.satisfies_exists_iff _ _).mpr ⟨x, (read ((image_env_l j ρ).push x)).mpr appended⟩
  obtain ⟨a, ha⟩ := (Formula.satisfies_exists_iff ρ φ).mp
    ((elem (.existsE φ) closed ρ).mpr target)
  have moved := (elem φ closed (ρ.push a)).mp ha
  rw [image_env_push_l] at moved
  have other := (read ((image_env_l j ρ).push (j a))).mp moved
  exact ⟨a, (fseq_end_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 other appended).2⟩

/-- 当前支撑从原图 Ω 和原茎读回同一测度的规范像。 -/
private theorem prikry_measure_value_support_l (j : L.Domain → M.Domain) (elem : Pe_d j)
    {u s : L.Domain} {V : M.Domain} (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (j u))
    (value : Rd_entry_d (j s) V (j u)) : ∃ a, j a = V := by
  let ρ : Env L 2 := ⟨Fin.cases u (fun _ => s), fun _ => s⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 2) .newest (.bound 1)
  have closed : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have read (η : Env M 3) : Formula.satisfies η φ ↔ Rd_entry_d (η.bound 2) (η.bound 0) (η.bound 1) :=
    rd_entry0_sat_l Z.1 η _ _ _
  have target : Formula.satisfies (image_env_l j ρ) (.existsE φ) :=
    (Formula.satisfies_exists_iff _ _).mpr ⟨V, (read ((image_env_l j ρ).push V)).mpr value⟩
  obtain ⟨a, ha⟩ := (Formula.satisfies_exists_iff ρ φ).mp
    ((elem (.existsE φ) closed ρ).mpr target)
  have moved := (elem φ closed (ρ.push a)).mp ha
  rw [image_env_push_l] at moved
  have other := (read ((image_env_l j ρ).push (j a))).mp moved
  exact ⟨a, fn.2 (j s) (j a) V other value⟩

/-- 固定一个原内部稠密集，从图 17 及 4.6.5 的原测度命中得到
    `prikry_branch_generic_of_supported_stems_l` 所需的同一稠密茎。 -/
theorem prikry_game_dense_stem_l (C : M.Models ZFC)
    {ω X S T Algebras U P Q D : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X S)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T Algebras U)
    (members : ∀ p, M.mem p P ↔ ∃ c E, KPair_d M p c E ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω S T U c E)
    (order : ∀ p q, Entry_d M p q Q ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (dense : ∀ p, M.mem p P → ∃ r, Below_d M P Q P r p ∧ M.mem r D)
    (wf : WellFounded M.mem)
    (prefixAt value : Nat → M.Domain)
    (nodes : ∀ n, M.mem (prefixAt n) T)
    (step : ∀ n, Fseq_end_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω
      (prefixAt (n + 1)) (prefixAt n) (value n))
    (first : Nat) (L : Nat → Structure.{v}) (ZL : ∀ n, (L n).Models ZF)
    (j : (n : Nat) → (L n).Domain → M.Domain) (elementary : ∀ n, Pe_d (j n))
    (increasing : ∀ m n, m ≤ n → ∀ a, ∃ b, j n b = j m a)
    (cover : ∀ x, ∃ n, ∃ a, j n a = x)
    (prefixIn : ∀ n, first ≤ n → ∃ a, j n a = prefixAt n)
    (ground : K.Domain → M.Domain)
    (full : ∀ a y, M.mem y (ground a) ↔ ∃ t, K.mem t a ∧ ground t = y)
    (support : Nat → K.Domain → Prop)
    (trace : ∀ n a, (∃ b, j n b = ground a) ↔ support n a)
    (oldMeasure : ∀ s, M.mem s T → ∃ a, Rd_entry_d s (ground a) U)
    (complete : ∀ s A V, M.mem s T → Rd_entry_d s V U →
      PrikrySucc_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω T s A → PrikryMeasureComplete_d A V)
    (hit : ∀ n a W, first ≤ n → Rd_entry_d (prefixAt n) (ground a) U →
      K.mem W a → support n W → M.mem (value n) (ground W)) :
    ∃ n, first ≤ n ∧ (∃ p₀, j n p₀ = P) ∧ (∃ d₀, j n d₀ = D) ∧
      ∃ p E, M.mem p P ∧ M.mem p D ∧ KPair_d M p (prefixAt n) E := by
  let Z := ZFC.models_zf_l C
  let ι := kp_pair_l (ZF.modelsKP Z)
  have later {m n} (le : m ≤ n) {x : M.Domain} (inside : ∃ a, j m a = x) : ∃ b, j n b = x := by
    obtain ⟨a, ha⟩ := inside
    obtain ⟨b, hb⟩ := increasing m n le a
    exact ⟨b, hb.trans ha⟩
  obtain ⟨iω, haveOmega⟩ := cover ω
  obtain ⟨iX, haveX⟩ := cover X
  obtain ⟨iS, haveS⟩ := cover S
  obtain ⟨iU, haveU⟩ := cover U
  obtain ⟨iP, haveP⟩ := cover P
  obtain ⟨iD, haveD⟩ := cover D
  let start := first + iω + iX + iS + iU + iP + iD
  have started : first ≤ start := by dsimp [start]; omega
  obtain ⟨o, ho⟩ := later (n := start) (by dsimp [start]; omega) haveOmega
  obtain ⟨x, hx⟩ := later (n := start) (by dsimp [start]; omega) haveX
  obtain ⟨s, hs⟩ := later (n := start) (by dsimp [start]; omega) haveS
  obtain ⟨u, hu⟩ := later (n := start) (by dsimp [start]; omega) haveU
  obtain ⟨p, hp⟩ := later (n := start) (by dsimp [start]; omega) haveP
  obtain ⟨d, hd⟩ := later (n := start) (by dsimp [start]; omega) haveD
  obtain ⟨c, hc⟩ := prefixIn start started
  have gameIn : ∃ A F H J Checks G B W O : (L start).Domain,
      PrikryGame_d Z ω X S (prefixAt start) U P D
        (j start A) (j start F) (j start H) (j start J) (j start Checks)
        (j start G) (j start B) (j start W) (j start O) ∧
      ∃ (e R α ranks : M.Domain) (σ : (L start).Domain), (∀ a, ¬ M.mem a e) ∧
        Cg_control_d ι false ω e (j start A) (j start F) (j start Checks)
          (j start G) (j start J) (j start σ) R ∧ Cg_rank_d ω (j start A) R α ranks := by
    simpa only [ho, hx, hs, hc, hu, hp, hd] using
      (prikry_game_supported_II_control_l C (j start) (elementary start)
        (ω := o) (X := x) (S := s) (c := c) (U := u) (P := p) (D := d)
        (T := T) (Algebras := Algebras) (Q := Q)
        (ho.symm ▸ hw) (by simpa only [ho, hx, hs] using space)
        (by simpa only [ho, hs, hu] using pair) (hc.symm ▸ nodes start)
        (by simpa only [ho, hs, hu, hp] using members)
        (by simpa only [hp] using order) (by simpa only [hp, hd] using dense))
  obtain ⟨A, F, H, J, L₀, G, B, W, O, game, e, R, α, ranks, σ, empty, control, rank⟩ := gameIn
  have omegaIn n (after : start ≤ n) : ∃ a, j n a = ω := later after ⟨o, ho⟩
  have spaceIn n (after : start ≤ n) : ∃ a, j n a = j start F := later after ⟨F, rfl⟩
  have strategyIn n (after : start ≤ n) : ∃ a, j n a = j start σ := later after ⟨σ, rfl⟩
  have rootIn := prikry_game_supported_empty_l Z (j start) (elementary start) o empty
  have valueIn n (after : start ≤ n) : ∃ a, j (n + 1) a = value n := by
    have hn := Nat.le_trans started after
    have next := Nat.le_succ n
    obtain ⟨o', ho'⟩ := omegaIn (n + 1) (Nat.le_trans after next)
    obtain ⟨s', hs'⟩ := later next (prefixIn n hn)
    obtain ⟨t', ht'⟩ := prefixIn (n + 1) (Nat.le_trans hn next)
    exact prikry_branch_value_support_l Z (j (n + 1)) (elementary (n + 1))
      (ω := o') (s := s') (t := t') (by simpa only [ho', hs', ht'] using step n)
  obtain ⟨measure, measured⟩ := Classical.axiomOfChoice (fun n => oldMeasure (prefixAt n) (nodes n))
  have measureIn n (after : start ≤ n) : ∃ a, j n a = ground (measure n) := by
    obtain ⟨s', hs'⟩ := prefixIn n (Nat.le_trans started after)
    obtain ⟨u', hu'⟩ := later after ⟨u, hu⟩
    exact prikry_measure_value_support_l Z (j n) (elementary n) (s := s') (u := u')
      (by simpa only [hu'] using pair.measures) (by simpa only [hs', hu'] using measured n)
  obtain ⟨n, after, stop⟩ := prikry_branch_reaches_dense_l Z hw space pair game control rank wf empty
    start prefixAt value rfl (fun n _ => nodes n) (fun n _ => step n) L ZL j elementary
    (fun n _ => increasing n (n + 1) (Nat.le_succ n)) rootIn omegaIn spaceIn strategyIn valueIn
    ground full support (fun n _ a => trace n a) measure (fun n _ => measured n) measureIn
    (fun n _ A successors => complete (prefixAt n) A (ground (measure n)) (nodes n) (measured n) successors)
    (fun n after W large supported => hit n (measure n) W (Nat.le_trans started after) (measured n) large supported)
  obtain ⟨q, inP, inD, E, code⟩ := stop
  exact ⟨n, Nat.le_trans started after, later after ⟨p, hp⟩, later after ⟨d, hd⟩, q, E, inP, inD, code⟩

end YesMetaZFC.SetTheory.LargeCardinal
