import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Cost
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Tie
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Part3

/- The credit and debit coefficients are the published ones.
   The AC, AD, BC, AAC and ABB integrals use the additional tests. -/
noncomputable section
namespace L4Nat
open L2cNat L2cAlt L2cCurve Filter L4Alt
variable {amp : ℝ} {tm tp : ℝ → ℝ} {Q : ℕ → L2cAlt.Box → ℝ}

def updated : Totals :=
  { totals with
    ad := 34555174113649911874849023916450000000000000000
    ac := 28844969712088964646231904739557508500000000000
    bc := 31077653927394038257106907890222451200000000000
    aac := 17143291682223420823018776345101139510386030685
    abb := 60096500810581128502512516583307653313145582858
  }

theorem passed : 10000*debits updated ≤ 10000*credits updated + 114764*288*D :=
  by decide +kernel

set_option maxHeartbeats 6000000 in
theorem detailed (ofr : Offers Q amp tm tp) (h : CellInput Q amp tm tp)
    (e : Estimates amp tm tp) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → -11.4764 - ε ≤ signedRows (Q N) := by
  have ht := L2cNat.certificate
  have hb₀ := balance passed
  simp only [updated] at hb₀
  rw [show -(↑(114764:ℕ):ℝ)/10000 = -11.4764 by norm_num] at hb₀
  have certAD : Cert false [A,E] 34555174113649911874849023916450000000000000000 := extraAD
  have certAC : Cert false [A,C] 28844969712088964646231904739557508500000000000 := extraAC
  have certBC : Cert false [B,C] 31077653927394038257106907890222451200000000000 := extraBC
  have certAAC : Cert true [A,A,C] 17143291682223420823018776345101139510386030685 := extraAAC
  have certABB : Cert true [A,B,B] 60096500810581128502512516583307653313145582858 := extraABB
  have hε : 0 < ε/5 := by linarith
  have ha := ht.a.bound h e (ε/5) hε
  have hb := ht.b.bound h e (ε/5) hε
  have hc := ht.c.bound h e (ε/5) hε
  have hd := ht.d.bound h e (ε/5) hε
  have haa := ht.aa.bound h e (ε/5) hε
  have hab := ht.ab.bound h e (ε/5) hε
  have hac := certAC.bound ofr h e (ε/5) hε
  have had := certAD.bound ofr h e (ε/5) hε
  have hbb := ht.bb.bound h e (ε/5) hε
  have hbc := certBC.bound ofr h e (ε/5) hε
  have haaa := ht.aaa.bound h e (ε/5) hε
  have haab := ht.aab.bound h e (ε/5) hε
  have haac := certAAC.bound ofr h e (ε/5) hε
  have habb := certABB.bound ofr h e (ε/5) hε
  refine (ha.and (hb.and (hc.and (hd.and (haa.and (hab.and (hac.and (had.and (hbb.and (hbc.and (haaa.and (haab.and (haac.and habb))))))))))))).mono ?_
  rintro N ⟨ha,hb,hc,hd,haa,hab,hac,had,hbb,hbc,haaa,haab,haac,habb⟩ hN
  specialize ha hN
  specialize hb hN
  specialize hc hN
  specialize hd hN
  specialize haa hN
  specialize hab hN
  specialize hac hN
  specialize had hN
  specialize hbb hN
  specialize hbc hN
  specialize haaa hN
  specialize haab hN
  specialize haac hN
  specialize habb hN
  simp only [decode,List.map_cons,List.map_nil,axis_A,axis_B,axis_C,axis_E,
    Along,changed,Bool.false_eq_true,ite_true,ite_false] at ha hb hc hd haa hab hac had hbb hbc haaa haab haac habb
  unfold signedRows
  linarith only [he,hb₀,ha,hb,hc,hd,haa,hab,hac,had,hbb,hbc,haaa,haab,haac,habb]

end L4Nat
end
