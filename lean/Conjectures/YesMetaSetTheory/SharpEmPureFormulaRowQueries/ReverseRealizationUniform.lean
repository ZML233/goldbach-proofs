import YesMetaZFC.Model.SetTheory.EM.StandardDecode

/-! # 与编码源无关的平坦弱 Skolem 值公式 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF)

/-- 平坦公式码在给定标准元数上只需反编译一次。所得公式同时读取所有参数图，
    因此更换不可分辨元赋值时仍使用同一标准 Skolem 运算。 -/
theoremₛ st_wsk_template_uniform_l {ω a i n l F k : M.Domain} {m r : Nat}
    (hw : M.IsOmega ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP z)) ω a l F k)
    (hi : M.mem i ω) (nm : Num_d m n) (kr : Num_d r k) :
    ∃ φ : Formula 0 (m+2), φ.FreeClosed ∧
      ∀ {c X R B : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X) (hB : M.mem B X),
      let N := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.1.2.1
      let u : N.Domain := ⟨B,hB⟩
      ∀ (p : Fin m → N.Domain) {s}, Wt_seq_d (kp_pair_l (ZF.modelsKP z)) (fun j => (p j).val) s → ∀ y : N.Domain,
        Wsk_value_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y.val ↔ St_value_d φ (fun _ => u) (Fin.lastCases u p) u y := by
  classical
  let kp := ZF.modelsKP z
  let v (j : M.Domain) : Term (m+2) :=
    if j = i then .bound (Fin.last (m+1))
    else if hj : M.mem j n then .bound (Classical.choose ((wt_num_members_l z.1 nm j).mp hj)).castSucc.castSucc
    else .bound (Fin.last m).castSucc
  have vc j : (v j).freeSupport = [] := by by_cases h : j = i <;> by_cases b : M.mem j n <;> simp [v,h,b]
  obtain_dep ⟨φ,fc,read⟩ := ssat_standard_l (kp_pair_l (ZF.modelsKP z)) z form.2.1 form.2.2 kr v vc
  refine ⟨φ,fc,?_⟩
  intro c X R B source tr hB
  dsimp only
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.1.2.1
  let u : N.Domain := ⟨B,hB⟩
  obtain_dep ⟨E,H,_,hE,hH,_,_,_,_⟩ := smdl_table_l (kp_pair_l (ZF.modelsKP z)) z source.1 form
  have decode := read source.1 (smem_ext_l (kp_pair_l (ZF.modelsKP z)) source.1 source.2 tr z.1) hE hH
  intro p s seq
  let w : Fin (m+1) → N.Domain := Fin.lastCases u p
  have fs := seq.function_l (kp_pair_l (ZF.modelsKP z)) kp nm (fun j => (p j).property)
  obtain_dep ⟨f,hf,ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP z)) z (ω := ω) fs hB
  have pred (y : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y.val ↔ St_pred_d φ (fun _ => u) w y := by
    obtain_dep ⟨g,hg,fg⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP z)) z ff hi y.property
    let ρ := St_env_m (fun _ => u) w y
    refine (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 (num_mem_l z.1 hw nm) fs hf hg).trans ((satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 source.1 form hE).trans
      (decode ρ g ((hE g).mpr fg) ?_))
    intro j hj
    by_cases e : j = i
    · have ev : (v j).eval ρ = y := by
        simp only [v,ite_eq_left e]
        exact Fin.lastCases_last (motive := fun _ => N.Domain) (last := y) (cast := w)
      exact (hg.2 j _).mpr (Or.inl ⟨e,congrArg Subtype.val ev⟩)
    · refine (hg.2 j _).mpr (Or.inr ⟨e,(hf.2 j _).mpr ⟨hj,?_⟩⟩)
      by_cases hn : M.mem j n
      · let q := Classical.choose ((wt_num_members_l z.1 nm j).mp hn)
        have ev : ((v j).eval ρ).val = (p q).val := by
          simp only [v,ite_eq_right e,dite_eq_left hn]
          change (Fin.lastCases (motive := fun _ => N.Domain) y w q.castSucc.castSucc).val = (p q).val
          rw [Fin.lastCases_castSucc]
          exact congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := u) (cast := p) q)
        exact Or.inl ⟨hn,(seq.entries j _).mpr ⟨q,Classical.choose_spec ((wt_num_members_l z.1 nm j).mp hn),ev.symm⟩⟩
      · have ev : ((v j).eval ρ).val = B := by
          simp only [v,ite_eq_right e,dite_eq_right hn]
          change (Fin.lastCases (motive := fun _ => N.Domain) y w (Fin.last m).castSucc).val = B
          rw [Fin.lastCases_castSucc]
          exact congrArg Subtype.val (Fin.lastCases_last (motive := fun _ => N.Domain) (last := u) (cast := p))
        exact Or.inr ⟨hn,ev⟩
  have unique (y : N.Domain) : Wsk_unique_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y.val ↔ St_unique_d φ (fun _ => u) w y :=
    ⟨fun h => ⟨(pred y).mp h.2.1,fun b hb => Subtype.ext (h.2.2 b.val b.property ((pred b).mpr hb))⟩,
     fun h => ⟨y.property,(pred y).mpr h.1,fun b hb h_b => congrArg Subtype.val (h.2 ⟨b,hb⟩ ((pred ⟨b,hb⟩).mp h_b))⟩⟩
  have eu : (∃ y, Wsk_unique_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y) ↔ ∃ y, St_unique_d φ (fun _ => u) w y :=
    ⟨fun ⟨y,hy⟩ => ⟨⟨y,hy.1⟩,(unique ⟨y,hy.1⟩).mp hy⟩,fun ⟨y,hy⟩ => ⟨y.val,(unique y).mpr hy⟩⟩
  intro y
  have same : y.val = B ↔ y = u := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact or_congr (unique y) (and_congr (not_congr eu) same)

end YesMetaZFC.SetTheory.Internal
