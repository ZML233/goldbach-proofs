import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CommonDomain
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.GraphParameterCriticalReal

/-! # 原嵌入的两侧读取同一个临界轨道实数

原嵌入把实际轨道函数、传递结构的隶属码和分离公式送到目标背景。
目标读回在自己的 HOD 中解释全部公式及所有实际自然数程序。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)

private theorem hod_orbit_graph_image_l {f : M.Domain → N.Domain} (elem : Pe_d f)
    {ω G Y : M.Domain} (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y) :
    N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) (f G) (f ω) (f Y) := by
  let ρ : Env M 3 := ⟨fun i => [G, ω, Y].get i, fun _ => G⟩
  let φ : Formula 1 3 := Formula.isFunctionFromTo kpair_convention_l .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := Formula.isFunctionFromTo_freeClosed _ _ _ _ rfl rfl rfl
  exact (Formula.satisfies_isFunctionFromTo_iff (kp_pair_l (ZF.modelsKP ZN)) ZN.1 (image_env_l f ρ) .newest (.bound 1) (.bound 2)).mp
    ((elem φ closed ρ).mp
      ((Formula.satisfies_isFunctionFromTo_iff (kp_pair_l (ZF.modelsKP Z)) Z.1 ρ .newest (.bound 1) (.bound 2)).mpr graph))

include Z ZN in
private theorem hod_orbit_row_image_l {f : M.Domain → N.Domain} (elem : Pe_d f)
    {a x G : M.Domain} (row : Rd_entry_d a x G) : Rd_entry_d (f a) (f x) (f G) := by
  let ρ : Env M 3 := ⟨fun i => [a, x, G].get i, fun _ => G⟩
  let φ : Formula 1 3 := Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl
  exact (Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP ZN)) (image_env_l f ρ) .newest (.bound 1) (.bound 2)).mp
    ((elem φ closed ρ).mp
      ((Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP Z)) ρ .newest (.bound 1) (.bound 2)).mpr row))

private theorem hod_orbit_cut_image_l {f : M.Domain → N.Domain} (elem : Pe_d f)
    {Y : M.Domain} (trans : M.TransitiveSet Y)
    {ne : Nonempty {x : M.Domain // M.mem x Y}}
    {ne' : Nonempty {x : N.Domain // N.mem x (f Y)}} :
    ∃ lift : (rt_model_l Y ne).Domain → (rt_model_l (f Y) ne').Domain,
      N.TransitiveSet (f Y) ∧ Pe_d lift ∧ ∀ x, (lift x).val = f x.val := by
  let env : Env M 1 := ⟨fun _ => Y, fun _ => Y⟩
  let φ : Formula 1 1 := Formula.isTransitive .newest
  have closed : φ.FreeClosed := Formula.isTransitive_freeClosed .newest rfl
  have trans' : N.TransitiveSet (f Y) :=
    (Formula.satisfies_isTransitive_iff (image_env_l f env) .newest).mp
      ((elem φ closed env).mp
        ((Formula.satisfies_isTransitive_iff env .newest).mpr trans))
  let lift (x : (rt_model_l Y ne).Domain) : (rt_model_l (f Y) ne').Domain :=
    ⟨f x.val, (hod_background_elementary_mem_l elem x.val Y).mp x.property⟩
  refine ⟨lift, trans', ?_, fun _ => rfl⟩
  intro n φ closed ρ
  let σ : Env M (n + 1) := (image_env_l (N := M) Subtype.val ρ).push Y
  let t (i : Fin n) : Term (n + 1) := .bound i.succ
  have left := sc_relative_sat_l trans ne φ closed ρ σ .newest t rfl (fun _ => rfl)
  have right := sc_relative_sat_l trans' ne' φ closed (image_env_l lift ρ) (image_env_l f σ)
    .newest t rfl (fun _ => rfl)
  exact left.symm.trans ((elem _ (lr_rel_closed_l φ closed .newest t rfl (fun _ => rfl)) σ).trans right)

private theorem hod_orbit_model_code_image_l {f : M.Domain → N.Domain} (elem : Pe_d f)
    {c Y R : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y R) : Smem_d (kp_pair_l (ZF.modelsKP ZN)) (f c) (f Y) (f R) := by
  let ρ : Env M 3 := ⟨fun i => [c, Y, R].get i, fun _ => c⟩
  have closed := smem_m_freeClosed (𝒞 := kpair_convention_l) (.newest : Term 3) (.bound 1) (.bound 2) rfl rfl rfl
  exact (smem_sat_l (kp_pair_l (ZF.modelsKP ZN)) (image_env_l f ρ) .newest (.bound 1) (.bound 2)).mp
    ((elem _ closed ρ).mp ((smem_sat_l (kp_pair_l (ZF.modelsKP Z)) ρ .newest (.bound 1) (.bound 2)).mpr source))

private theorem hod_orbit_real_spec_image_l {f : M.Domain → N.Domain} (elem : Pe_d f)
    {ω c G D : M.Domain} (spec : ∀ b, M.mem b D ↔ M.mem b ω ∧ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G) :
    ∀ b, N.mem b (f D) ↔ N.mem b (f ω) ∧ Sc_sat_d (kp_pair_l (ZF.modelsKP ZN)) (f ω) (f c) b (f G) := by
  let ρ : Env M 4 := ⟨fun i => [D, ω, c, G].get i, fun _ => D⟩
  let η : Env N 4 := image_env_l f ρ
  let ψ : Formula 1 5 := .iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 2))
      (sc_sat_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) .newest (.bound 4)))
  let φ : Formula 1 4 := .forallE ψ
  have closed : φ.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, sc_sat_m_freeClosed (𝒞 := kpair_convention_l) _ _ _ _ rfl rfl rfl rfl⟩⟩
  have sourceRead (b : M.Domain) : Formula.satisfies (ρ.push b) ψ ↔
      (M.mem b D ↔ M.mem b ω ∧ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G) := by
    have evalBit : (.newest : Term 5).eval (ρ.push b) = b := rfl
    have evalReal : (.bound 1 : Term 5).eval (ρ.push b) = D := rfl
    have evalOmega : (.bound 2 : Term 5).eval (ρ.push b) = ω := rfl
    have evalCode : (.bound 3 : Term 5).eval (ρ.push b) = c := rfl
    have evalGraph : (.bound 4 : Term 5).eval (ρ.push b) = G := rfl
    simp only [ψ, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_conj_iff,
      sc_sat_formula_l (kp_pair_l (ZF.modelsKP Z)) Z.1, evalBit, evalReal, evalOmega, evalCode, evalGraph]
  have targetRead (b : N.Domain) : Formula.satisfies (η.push b) ψ ↔
      (N.mem b (f D) ↔ N.mem b (f ω) ∧ Sc_sat_d (kp_pair_l (ZF.modelsKP ZN)) (f ω) (f c) b (f G)) := by
    have evalBit : (.newest : Term 5).eval (η.push b) = b := rfl
    have evalReal : (.bound 1 : Term 5).eval (η.push b) = f D := rfl
    have evalOmega : (.bound 2 : Term 5).eval (η.push b) = f ω := rfl
    have evalCode : (.bound 3 : Term 5).eval (η.push b) = f c := rfl
    have evalGraph : (.bound 4 : Term 5).eval (η.push b) = f G := rfl
    simp only [ψ, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_conj_iff,
      sc_sat_formula_l (kp_pair_l (ZF.modelsKP ZN)) ZN.1, evalBit, evalReal, evalOmega, evalCode, evalGraph]
  have sat : Formula.satisfies ρ φ :=
    (Formula.satisfies_forall_iff ρ ψ).mpr (fun b => (sourceRead b).mpr (spec b))
  have moved : Formula.satisfies η φ := (elem φ closed ρ).mp sat
  exact fun b => (targetRead b).mp ((Formula.satisfies_forall_iff η ψ).mp moved b)

private theorem hod_orbit_native_read_l {ω D : M.Domain} (hw : M.IsOmega ω)
    {s : Nat → ((hod_model_l Z)).Domain} (sub : M.MemberSubset D ω)
    (base : ∀ q b, HodCriticalNativeCode_d Z ω q b → (M.mem b D ↔ q.truth s 0))
    (shift : ∀ (q : HodCriticalQuery) k, q.truth s k ↔ q.truth s (k + 1)) :
    HodCriticalInternalRead_d Z ω D s := by
  refine ⟨sub, HodCriticalNativeCode_d.exists_l Z hw, fun q b code => ⟨?_, ?_⟩⟩
  · refine (base q b code).trans ⟨fun h => ⟨q, q.decode_encode_l, h⟩, ?_⟩
    rintro ⟨p, hp, h⟩
    rw [q.decode_encode_l] at hp
    exact (Option.some.inj hp).symm ▸ h
  · intro k
    induction k with
    | zero => exact base q b code
    | succ k ih => exact ih.trans (shift q k)

/-- 原图先在实际反射层生成实数。其原像图和实数在目标 HOD 中也满足完整原生读回。 -/
theorem sharp4HOD_common_orbit_truth_l (wf : WellFounded M.mem)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (i : N.Domain → M.Domain)
    (inj : Function.Injective i)
    (full : ∀ a x, M.mem x (i a) ↔ ∃ b, N.mem b a ∧ i b = x)
    (r : ((hod_model_l Z)).Domain → ((hod_model_l ZN)).Domain) (rElem : Pe_d r) (rValue : ∀ x, (r x).val = f x.val)
    {ω X G W : M.Domain} (hw : M.IsOmega ω) (s : Nat → ((hod_model_l Z)).Domain)
    (shift : ∀ (q : HodCriticalQuery) k, q.truth s k ↔ q.truth s (k + 1))
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X) (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (tr : M.TransitiveSet W) (gW : M.mem G W)
    {ne : Nonempty {x : M.Domain // M.mem x W}} (reflect : HodGraphParameterReflects_d ne G) :
    ∃ D, HodCriticalInternalRead_d Z ω D s ∧ HodCriticalCanonicalReal_d Z ω D s ∧
      N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) (f G) (f ω) (f X) ∧
      (∀ n a, Num_d n a → Rd_entry_d a (r (s n)).val (f G)) ∧
      N.IsOmega (f ω) ∧ i (f D) = D ∧
      HodCriticalInternalRead_d ZN (f ω) (f D) (r ∘ s) ∧
      HodCriticalCanonicalReal_d ZN (f ω) (f D) (r ∘ s) := by
  obtain ⟨Y, trY, _, graphY, inside, reflectY⟩ :=
    hod_graph_parameter_reflection_l Z hw wf s graph orbit tr gW reflect
  let live : Nonempty {x : M.Domain // M.mem x Y} := ⟨⟨(s 0).val, inside 0⟩⟩
  let t (n : Nat) : (rt_model_l Y live).Domain := ⟨(s n).val, inside n⟩
  obtain_dep ⟨c, R, mdl, member⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := Y) ⟨(s 0).val, inside 0⟩
  have source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y R := ⟨mdl, member⟩
  obtainₛ D, spec := ⟪b ∈ ω | Sc_sat_d(ω, c, b, G)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨sub, bits, canonical⟩ := sharp4HOD_reflected_canonical_of_separation_l Z hw wf trY t s
    graphY orbit reflectY source spec
  have read := hod_orbit_native_read_l Z hw sub bits shift
  obtain ⟨hwN, _, realEq⟩ := sharp4HOD_common_real_image_l Z ZN wf f elem i inj full hw sub
  have wfN : WellFounded N.mem := Subrelation.wf
    (fun {a b} h => (KP.kp_mem_image_l i inj full (x := a) (a := b)).mpr h) (InvImage.wf i wf)
  have orbitN (n : Nat) (a : N.Domain) (num : Num_d n a) : Rd_entry_d a (r (s n)).val (f G) := by
    obtain ⟨b, numB⟩ := num_exists_l (ZF.modelsKP Z) n
    let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
    have numF : Num_d n (f b) :=
      (num_sat_l n (image_env_l f ρ) .newest).mp
        ((elem (num_m n .newest) (num_closed_l n .newest rfl) ρ).mp
          ((num_sat_l n ρ .newest).mpr numB))
    rw [rValue (s n), ← num_unique_l ZN.1 numF num]
    exact hod_orbit_row_image_l Z ZN elem (orbit n b numB)
  have insideN (n : Nat) : N.mem (r (s n)).val (f Y) := by
    rw [rValue (s n)]
    exact (hod_background_elementary_mem_l elem (s n).val Y).mp (inside n)
  let liveN : Nonempty {x : N.Domain // N.mem x (f Y)} := ⟨⟨(r (s 0)).val, insideN 0⟩⟩
  let tN (n : Nat) : (rt_model_l (f Y) liveN).Domain := ⟨(r (s n)).val, insideN n⟩
  obtain ⟨lift, trN, liftElem, liftValue⟩ := hod_orbit_cut_image_l (ne := live) (ne' := liveN) elem trY
  have liftOrbit : lift ∘ t = tN := funext fun n =>
    Subtype.ext ((liftValue (t n)).trans (rValue (s n)).symm)
  have query (q : HodCriticalQuery) (k : Nat) : q.truth s k ↔ q.truth (r ∘ s) k :=
    rElem q.formula q.closed ⟨fun j => s (q.indices.get j + k), fun _ => s 0⟩
  have localTruth (q : HodCriticalQuery) : q.truth t 0 ↔ q.truth tN 0 := by
    rw [← liftOrbit]
    exact liftElem q.formula q.closed ⟨fun j => t (q.indices.get j + 0), fun _ => t 0⟩
  have reflectN (q : HodCriticalQuery) : q.truth tN 0 ↔ q.truth (r ∘ s) 0 :=
    (localTruth q).symm.trans ((reflectY q).trans (query q 0))
  obtain ⟨subN, bitsN, canonicalN⟩ := sharp4HOD_reflected_canonical_of_separation_l ZN hwN wfN trN tN
    (r ∘ s) (hod_orbit_graph_image_l Z ZN elem graphY) orbitN reflectN
    (hod_orbit_model_code_image_l Z ZN elem source) (hod_orbit_real_spec_image_l Z ZN elem spec)
  have shiftN (q : HodCriticalQuery) (k : Nat) : q.truth (r ∘ s) k ↔ q.truth (r ∘ s) (k + 1) :=
    (query q k).symm.trans ((shift q k).trans (query q (k + 1)))
  exact ⟨D, read, canonical, hod_orbit_graph_image_l Z ZN elem graph, orbitN, hwN, realEq,
    hod_orbit_native_read_l ZN hwN subN bitsN shiftN, canonicalN⟩

end YesMetaZFC.SetTheory.InnerModel
