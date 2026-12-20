import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBFourier

/- The pointwise Rosser mask for either parity. Adapted from
   PortWangSieveS1BaseCountLowerPremise/Expansion.lean and
   PortWangSieveSbbSameBandPairLowerPremise/MarkFourier.lean,
   Goldbach-Proofs contributors and logtrusoul, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Grid cost liftSeed mass)
open scoped Classical

variable {k r n D N J : ℕ} {P : Finset ℕ} {θ ν : ℝ} {u : Bool}
  {l : Box} {j : Fin r → ℕ} {a : Weight} {c : ℕ → ℂ} {Q : Finset ℕ}

def binCoeff (S : Finset ℕ) (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∈ S ∧ n ≠ 0 then f n else 0, by simp⟩

theorem binCoeff_apply (S : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    binCoeff S f n = if n ∈ S ∧ n ≠ 0 then f n else 0 := rfl

theorem masked_rows (f : Wang2.Sort.Frame θ k D P) (hk : 0 < k)
    (hr : ∀ p ∈ P, p ∉ r3Primes (2^k)) (u : Bool) (j : Fin r → ℕ) :
    TupleRows k r P [] ((List.finRange r).map (fun i => Wang2.Sort.tagWeight k (j i)))
      (rosserBoxCount P j D u) := by
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U u (r := r)
  let S (i : Fin r) := primeBin P (j i)
  have hp (i : Fin r) (p : ℕ) (hm : p ∈ S i) : 0 < p ∧ p ≤ H :=
    ⟨(f.prime _ (mem_filter.mp hm).1).pos,f.cap' _ (mem_filter.mp hm).1⟩
  obtain ⟨ht,hv⟩ := rosser_grid_size (r:=r) (f.level₂.trans f.level_cap)
    f.level₂ f.level_cap u
  obtain ⟨w,hw,he⟩ := multiple_box_cuts (ι:=Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := binCoeff (S i) (c a i)
  have heq (x : Fin r → ℕ) (hx : x ∈ Fintype.piFinset S) :
      (∑ a, w a * ∏ i, g a i (x i)) = if tupleRosserCut D u x then 1 else 0 := by
    have hm := Fintype.mem_piFinset.mp hx
    have hb (i : Fin r) := hp i _ (hm i)
    have hval (a : Grid k r) (i : Fin r) : g a i (x i) = c a i (x i) :=
      (binCoeff_apply _ _ _).trans (ite_eq_left ⟨hm i,(hb i).1.ne'⟩)
    simp only [hval]
    have hmasks := he (fun t i => v t i (x i)) (hv x hb)
    have hu : (r+4)*D ≤ U := Nat.mul_le_mul_left _ (f.level_cap.trans (Nat.le_succ _))
    have hi := rosser_rows_iff (by unfold H; positivity) f.level₂ hu u x hb
    refine hmasks.symm.trans ?_
    split
    · rename_i h
      exact prod_eq_one (fun t _ => ite_eq_left (hi.mp h t))
    rename_i h
    obtain ⟨t,ht⟩ := not_forall.mp (fun h' => h (hi.mpr h'))
    exact prod_eq_zero (mem_univ t) (ite_eq_right ht)
  refine ⟨r,(fun i => Wang2.Sort.tagWeight k (j i)),fun _ => 0,S,w,g,[],List.finRange r,
    rfl,rfl,rfl,fun _ => le_rfl,by simp [mass],fun _ _ h => (mem_filter.mp h).1,?_,
    mul_le_mul_of_nonneg_left hw (by norm_num),?_,?_,?_⟩
  · intro i p h
    obtain ⟨hP,hj⟩ := mem_filter.mp h
    have hh := (f.cap p hP).trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num : (162:ℝ)/1000 ≤ 201/1000))
    simp only [sub_zero,← hj]
    exact ⟨f.prime p hP,hr p hP,JointTenth.Sort.bin_covers hk hh,
      JointTenth.Sort.bin_log hk (f.prime p hP).pos⟩
  · intro a i n
    rw [show g a i = _ from rfl,binCoeff_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  · intro x hx hn
    rw [heq x hx] at hn
    exact (show tupleRosserCut D u x from of_not_not fun h => hn (ite_eq_right h)).1.injective
  intro n
  refine sum_congr rfl fun x hx => ?_
  rw [heq x hx]
  simp only [ite_and,ite_mul,one_mul,zero_mul,eq_comm (a:=n)]

theorem bb_piece (h : TupleRows k r P (l.map Prod.snd)
    ((List.finRange r).map (fun i => Wang2.Sort.tagWeight k (j i))) c)
    (ha : Admissible l) (hk : (r+5)*250000 ≤ k) (hJ : r+4 ≤ J)
    (hgeom : GeomBB l k D Q u ν)
    (hj : j ∈ boxProfiles Q (2^k) r D u)
    (hlarge : 0.495 ≤ (l.map Prod.snd).sum + ∑ i, Wang2.Sort.tagWeight k (j i))
    (hs : WangS1.Split.Bounded 0 (liftSeed a))
    (hl : WangS1.Split.Length k (1/100000) (liftSeed a)) :
    BB.Pack.Expansion k J ν
      (fun t => (∑ d ∈ t.divisors, liftSeed a d * c (t/d)).re) (cost k r) := by
  obtain ⟨n,v,err,S,w,g,ms,xs,hf,hm,hx,he,hc,_,hr,hw,hg,hi,ht⟩ := h
  have hn := congrArg List.length hf
  have hm' := congrArg List.length hm
  have hx' := congrArg List.length hx
  simp only [List.length_map,List.length_finRange,List.length_append] at hn hm' hx' hc
  have hlen := ha.2.1
  have hc' : mass err (List.finRange n) ≤ 0.000006 := hc.trans
    (by linarith only [show (l.length:ℝ) ≤ 3 by exact_mod_cast hlen])
  have hk' : (n+2)*250000 ≤ k := (Nat.mul_le_mul_right _ (show n+2 ≤ r+5 by omega)).trans hk
  have hk'' : (r+2)*200000 ≤ k :=
    (Nat.mul_le_mul (Nat.add_le_add_left (by decide : 2 ≤ 5) r)
      (by decide : 200000 ≤ 250000)).trans hk
  obtain ⟨q,b,d,hp,hz⟩ := hgeom j hk'' hj hlarge v ms xs hm hx
  rw [← hf] at hp
  exact (bb_box w g hk' (by omega : n+1 ≤ J) hp hz hs hl he hc'
    (fun i => hr i) hg hi ht).transfer hw (fun _ => rfl)

end L2cCurve
end
