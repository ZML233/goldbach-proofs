import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullReplay

/-! # 原主动壳的内部自然数枚举

内部自然数同时编码指令表、阶段表和根。定义域是可以按原图核验的代码，
每条计算沿原图取值。阶段归纳给出值域的上界，有限推导的编译给出满射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Momega_hull_code_d / momega_hull_code_m (ω X G z x) in M using k, k.1, (kp_pair_l k) :=
  ⟪z ∈ ω ∧ ∃ p r d n P R j V,
    Oc_pair_d(p, d, z) ∧ Oc_pair_d(r, j, d) ∧ Oc_seq_d(ω, P, p) ∧ Oc_seq_d(ω, R, r) ∧
    n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(P, n, ω) ∧
    Formula.satisfies_isFunctionFromTo_iff(R, n, ω) ∧ Formula.satisfies_isFunctionFromTo_iff(V, n, X) ∧
    rd_entry0_sat_l(j, x, V) ∧
    ∀ l y q, rd_entry0_sat_l(l, y, V) → rd_entry0_sat_l(l, q, P) →
      Momega_hull_row_d(ω, X, G, n, V, R, l, y, q)⟫

private set_predicate Momega_hull_values_d / momega_hull_values_m (n R V H i) in M :=
  ⟪∀ j ∈ n, ∀ r ∈ i, rd_entry0_sat_l(j, r, R) → ∀ y, rd_entry0_sat_l(j, y, V) → y ∈ H⟫

variable (Z : M.Models ZF)

include Z in
private theoremₛ momega_hull_code_cover_l {ω X C T dom G H x : M.Domain}
    (hw : M.IsOmega ω)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (keyRead : ∀ p y, Rd_entry_d p y G → ∃ t, M.mem t T ∧ ∃ s a i,
      KPair_d M p t s ∧ KPair_d M t a i)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (xH : M.mem x H) :
    ∃ z, Momega_hull_code_d (ZF.modelsKP Z) ω X G z x := by
  obtain_dep ⟨n, P, R, j, V, nw, fp, fr, fv, jx, rows⟩ :=
    momega_hull_program_of_keys_l Z hw codes labels graph keyRead hull xH
  obtain_dep ⟨p, pw, hp⟩ := momega_nat_seq_code_l Z hw nw fp
  obtain_dep ⟨r, rw, hr⟩ := momega_nat_seq_code_l Z hw nw fr
  have jw := hw.transitive (ZF.modelsKP Z) n nw j (fv.input_mem_of_pairMember jx)
  obtain_dep ⟨d, dw, hd⟩ := momega_nat_pair_code_l Z hw rw jw
  obtain_dep ⟨z, zw, hz⟩ := momega_nat_pair_code_l Z hw pw dw
  exact ⟨z, zw, p, r, d, n, P, R, j, V, hz, hd, hp, hr, nw, fp, fr, fv.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1, jx, rows⟩

include Z in
private theoremₛ momega_hull_code_unique_l {ω X G dom z x y : M.Domain}
    (hw : M.IsOmega ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (hx : Momega_hull_code_d (ZF.modelsKP Z) ω X G z x) (hy : Momega_hull_code_d (ZF.modelsKP Z) ω X G z y) : x = y := by
  obtain_dep ⟨_, p, r, d, n, P, R, j, V, hz, hd, hp, hr, _, fp, fr, fv, jx, rows⟩ := hx
  obtain_dep ⟨_, p', r', d', n', P', R', j', _, hz', hd', hp', hr', _, fp', _, _, jy, rows'⟩ := hy
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hz hz'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hd hd'
  have sameProgram := oc_seq_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw hp hp'
  subst P'
  have sameStages := oc_seq_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw hr hr'
  subst R'
  have sameDomain := fp.2.1.eq Z.1 fp'.2.1
  subst n'
  exact momega_hull_program_unique_l Z hw graph fp fr fv rows rows' jx jy

include Z in
private theoremₛ momega_hull_code_mem_l {ω X G T H z x : M.Domain}
    (hw : M.IsOmega ω)
    (keyRead : ∀ p y, Rd_entry_d p y G → ∃ t, M.mem t T ∧ ∃ s a i,
      KPair_d M p t s ∧ KPair_d M t a i)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (run : Momega_hull_code_d (ZF.modelsKP Z) ω X G z x) : M.mem x H := by
  obtain_dep ⟨_, _, _, _, n, P, R, j, V, _, _, _, _, _, fp, fr, fv, jx, rows⟩ := run
  obtainₛ E, bad := ⟪i ∈ ω | ¬ Momega_hull_values_d(n, R, V, H, i)⟫
  have all : Momega_hull_values_d n R V H ω := by
    apply (hw.isOrdinal (ZF.modelsKP Z)).induction (Momega_hull_values_d n R V H) ⟨E, bad⟩
    intro i _ ih l ln r ri lr y ly
    obtain_dep ⟨q, _, lq⟩ := fp.2.2 l ln
    apply momega_hull_row_mem_l Z keyRead hull (rows l y q ly lq)
    intro e v ev low
    obtain_dep ⟨s, r', es, lr', sr⟩ := low
    have eq := fr.1.2 l r' r lr' lr
    exact ih r ri e (fv.input_mem_of_pairMember ev) s (eq ▸ sr) es v ev
  have jn := fv.input_mem_of_pairMember jx
  obtain_dep ⟨r, rw, jr⟩ := fr.2.2 j jn
  exact all j jn r rw jr x jx

/-- 实际求值函数定义在全部成功回放的内部自然数上，值域就是原闭包。 -/
theoremₛ momega_hull_enumeration_l {ω X C T dom G H : M.Domain}
    (hw : M.IsOmega ω)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (keyRead : ∀ p y, Rd_entry_d p y G → ∃ t, M.mem t T ∧ ∃ s a i,
      KPair_d M p t s ∧ KPair_d M t a i)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) :
    ∃ D f, M.MemberSubset D ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f D H ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f D H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H f ∧
      (∀ z, M.mem z D ↔ ∃ x, Momega_hull_code_d (ZF.modelsKP Z) ω X G z x) ∧
      ∀ z x, Rd_entry_d z x f ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z x := by
  obtainₛ D, domain := ⟪z ∈ ω | ∃ x, Momega_hull_code_d(ω, X, G, z, x)⟫
  have valid z : M.mem z D ↔ ∃ x, Momega_hull_code_d (ZF.modelsKP Z) ω X G z x :=
    (domain z).trans ⟨And.right, fun ⟨x, run⟩ => ⟨run.1, x, run⟩⟩
  let φ : BinarySchema 3 := {
    code := closedₛ momega_hull_code_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 3 := ⟨fun i => [G, X, ω].get i, fun _ => X⟩
  have reads z x : φ.denote ρ z x ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z x :=
    readₛ momega_hull_code_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨f, fn, lookup⟩ := ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) φ ρ (source := D) (target := H)
    (fun z hz => ((valid z).mp hz).imp fun x run => (reads z x).mpr run)
    (fun z _ x y hx hy => momega_hull_code_unique_l Z hw graph ((reads z x).mp hx) ((reads z y).mp hy))
    (fun z x _ hx => momega_hull_code_mem_l Z hw keyRead hull ((reads z x).mp hx))
  have entry z x : Rd_entry_d z x f ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z x :=
    (lookup z x).trans ⟨fun hx => (reads z x).mp hx.2,
      fun run => ⟨(valid z).mpr ⟨x, run⟩, (reads z x).mpr run⟩⟩
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f D H := by
    intro x xH
    obtain_dep ⟨z, run⟩ := momega_hull_code_cover_l Z hw codes labels graph keyRead hull xH
    exact ⟨z, (valid z).mpr ⟨x, run⟩, (entry z x).mpr run⟩
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H f := fun x =>
    ⟨fun xH => (onto x xH).imp (fun _ h => h.2), fun ⟨_, row⟩ => fn.output_mem_of_pairMember row⟩
  exact ⟨D, f, (fun z zD => ((domain z).mp zD).1), fn, onto, range, valid, entry⟩

/-- 每个未定义码取固定种子值，得到全部内部自然数上的满射。 -/
theoremₛ momega_hull_enumeration_total_l {ω N H f zero : M.Domain}
    (sub : M.MemberSubset N ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f N H)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f N H) (zeroH : M.mem zero H) :
    ∃ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω H ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) g ω H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H g ∧
      ∀ z x, Rd_entry_d z x g ↔ M.mem z ω ∧ (Rd_entry_d z x f ∨ (¬ M.mem z N ∧ x = zero)) := by
  classical
  obtainₛ g, total, lookup := ⟪z ∈ ω ↦ x ∈ H | rd_entry0_sat_l(z, x, f) ∨ (¬ z ∈ N ∧ x = zero)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro z _
    by_cases zN : M.mem z N
    · obtain_dep ⟨x, _, zx⟩ := fn.2.2 z zN
      exact ⟨x, .inl zx⟩
    · exact ⟨zero, .inr ⟨zN, rfl⟩⟩
  case bound =>
    intro z x _ value
    exact value.elim fn.output_mem_of_pairMember (fun h => h.2.symm ▸ zeroH)
  case unique =>
    intro z _ x y zx zy
    rcases zx with zx | ⟨zN, zx⟩ <;> rcases zy with zy | ⟨zN', zy⟩
    · exact fn.1.2 z x y zx zy
    · exact (zN' (fn.input_mem_of_pairMember zx)).elim
    · exact (zN (fn.input_mem_of_pairMember zy)).elim
    · exact zx.trans zy.symm
  have surj : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) g ω H := by
    intro x xH
    obtain_dep ⟨z, zN, zx⟩ := onto x xH
    exact ⟨z, sub z zN, (lookup z x).mpr ⟨sub z zN, .inl zx⟩⟩
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H g := fun x =>
    ⟨fun xH => (surj x xH).imp (fun _ h => h.2), fun ⟨_, row⟩ => total.output_mem_of_pairMember row⟩
  exact ⟨g, total, surj, range, lookup⟩

include Z in
private theoremₛ momega_hull_singleton_run_iff_l {ω X G F e o z x : M.Domain}
    (he : Num_d 0 e) (ho : Num_d 1 o) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F o ω)
    (ez : Rd_entry_d e z F) :
    Momega_hull_run_d (ZF.modelsKP Z) ω X G F x ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z x := by
  constructor
  · rintro ⟨e', _, z', p, r, d, n, P, R, j, V, he', _, _, ez', hz, hd, hp, hr, nw, fp, fr, fv, jx, rows⟩
    have sameZero := num_unique_l Z.1 he he'
    subst e'
    have sameCode := fn.1.2 e z z' ez ez'
    subst z'
    exact ⟨fn.output_mem_of_pairMember ez, p, r, d, n, P, R, j, V, hz, hd, hp, hr, nw, fp, fr, fv, jx, rows⟩
  · rintro ⟨_, p, r, d, n, P, R, j, V, hz, hd, hp, hr, nw, fp, fr, fv, jx, rows⟩
    exact ⟨e, o, z, p, r, d, n, P, R, j, V, he, ho, fn, ez, hz, hd, hp, hr, nw, fp, fr, fv, jx, rows⟩

/-- 计算图的内部满射给出名字。若原层有同一求值关系的 Σ₁ 读法，名字沿原逆坍塌图
成为第一投影的对角证书。读法的参数都须位于原壳。 -/
theoremₛ sharp4MOmega_active_hull_projectum_of_enumeration_l
    {ω E α X A c R G H B D j N f : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f N H) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f N H)
    (lookup : ∀ z x, Rd_entry_d z x f ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z x)
    (tb : M.TransitiveSet B) (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j)
    {d} {p : Formula 1 (d + 2)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ F x : {v // M.mem v X}, M.mem x.val H →
      (Formula.satisfies ((η.push F).push x) p ↔ Momega_hull_run_d (ZF.modelsKP Z) ω X G F.val x.val)) :
    ∃ c' R' Q, Spred_d (kp_pair_l (ZF.modelsKP Z)) c' B D R' ∧ ¬ M.mem Q B ∧
      Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c' B ω Q ∧ Ra_pr1_d (ZF.modelsKP Z) ω c' B ω := by
  apply sharp4MOmega_active_hull_projectum_of_program_l Z hw oa source hs tb emb bij fixed hp cp η inside
  intro x xH
  obtain_dep ⟨z, _, zx⟩ := onto x.val xH
  have code := (lookup z x.val).mp zx
  obtain_dep ⟨e, he⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtainₛ o, succ := ⟪succₛ(e)⟫
  have ho : Num_d 1 o := ⟨e, he, succ⟩
  have ow := num_mem_l Z.1 hw ho
  have natX : M.MemberSubset ω X := fun n nw => by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.inject.1.output_mem_of_pairMember (fixed n nw)
  obtain_dep ⟨F, fF, rows⟩ := ZF.exists_constantFunction Z (kp_pair_l (ZF.modelsKP Z)) (source := o) code.1
  have ez : Rd_entry_d e z F := (rows e z).mpr ⟨succ.predecessor_mem, rfl⟩
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  have fX := rd_finite_seq_mem_l Z hw cl (natX e (num_mem_l Z.1 hw he)) ow (fF.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  let F' : {v // M.mem v X} := ⟨F, fX⟩
  have run y : Momega_hull_run_d (ZF.modelsKP Z) ω X G F y ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z y :=
    momega_hull_singleton_run_iff_l Z he ho fF ez
  refine ⟨F', ⟨o, ow, fF⟩, (read F' x xH).mpr ((run x.val).mpr code), ?_⟩
  intro y yH ysat
  have zy := (lookup z y.val).mpr ((run y.val).mp ((read F' y yH).mp ysat))
  exact Subtype.ext (fn.1.2 z y.val x.val zy zx)

end YesMetaZFC.SetTheory.InnerModel
