import Conjectures.TriangleLogSaving.Jr13.G283Jr13ReducedPackets

/- The carry argument adapts the verified JE09 Packed module from
   goldbach-proofs commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13
open Puncture (V bil)
open TLS09 (T F qNat mult modulus loc place low part encoded blend X Y Avoid)

private def exitWords : Fin 4 → ℕ := ![
  0x1899072c97f17c2922699000000000003275c50d7cc260451b3bc8000000000022365022729fe25360b348000000000014fe3289971f2741cfd69800000000002656df95c3173345f600a800000000002d40f18f5ee89cf8f1d3080000000000203de500a471be664caef8000000000030fd6cfb0ac03183fb4998,
  0xea0c253bc2e46fefedba8000000000029719c342bd8a8c6124fc800000000002571b1dbe55e708cf9964000000000000f4fb069077c14b343f89000000000003c0dfcda4af54eef0bc52000000000003497d50c69663e88aecad80000000000157d612093c2be6a379cc800000000000d730ba568eb2253116510,
  0x1775d45a99ee75a85ee29800000000000e1fb3c2d011eb3d08c22000000000002d2fd46c42c49c5e977bf800000000002ccbe93cb0212ca2455720000000000016f110a9669085bc8916c8000000000028a20464f25368eb19e56000000000001adec1ae6bb353fabae630000000000029d6d2390cbb22cc899788,
  0x2f7574e4737d2fa720f6f8000000000000b7b0750c837cd520b87000000000001ee8d3e0cf44f5345e6b1800000000002c8fe3e3f4ac8fabde88980000000000292afaadd0cd586979dab800000000001e4238aa751b09575876a8000000000025013f5231f327b1d118a800000000002a7dece43661039eb0e130]

private def exitUnits : ℕ := (2 ^ (128 * 8) - 1) / (2 ^ 128 - 1)
private def exitBias : ℕ := exitUnits * (T - F)
private def exitHeads : ℕ := exitUnits * T

private def ExitLaneRule (r : Fin 8) : Prop :=
  exitHeads.testBit (loc r.val) = true ∧
  encoded exitBias (T-F) r.val ∧ low exitBias r.val * 2 < place r.val ∧
  ∀ j : Fin 4, encoded (exitWords j) (mult * part (reducedExits r j)) r.val ∧
    low (exitWords j) r.val * 8 * qNat < place r.val

private instance (r : Fin 8) : Decidable (ExitLaneRule r) := by
  unfold ExitLaneRule
  infer_instance

set_option maxHeartbeats 30000000 in
private theorem exitLane_cert : ∀ r : Fin 8, ExitLaneRule r := by
  decide +kernel

private lemma blend_exit {r : Fin 8} (hr : ExitLaneRule r) (v : V) :
    ∃ u l, l * 2 < place r.val ∧
      blend v exitWords = place r.val * T * (2*u) +
        place r.val * (mult * blend v (fun j => part (reducedExits r j))) + l := by
  let f := fun j => low (exitWords j) r.val
  obtain ⟨a,ha⟩ := TLS09.atom_word (hr.2.2.2 0).1
  obtain ⟨b,hb⟩ := TLS09.atom_word (hr.2.2.2 1).1
  obtain ⟨c,hc⟩ := TLS09.atom_word (hr.2.2.2 2).1
  obtain ⟨d,hd⟩ := TLS09.atom_word (hr.2.2.2 3).1
  refine ⟨blend v ![a,b,c,d],blend v f,?_,?_⟩
  · have hl (j : Fin 4) : part (v j) * f j * 8 < place r.val := by
      calc
        _ = f j * 8 * part (v j) := by ring
        _ ≤ f j * 8 * qNat := Nat.mul_le_mul_left _ (TLS09.part_lt _).le
        _ < _ := (hr.2.2.2 j).2
    have := hl 0
    have h1 := hl 1
    have h2 := hl 2
    have h3 := hl 3
    unfold blend
    omega
  · unfold blend f
    conv_lhs => rw [ha,hb,hc,hd]
    simp
    ring

private lemma product_exit (v w : V) (h : modulus ∣ bil v w) :
    ∃ k e, mult * blend v (fun j => part (w j)) = T * k + e ∧ e < F := by
  let d := blend v (fun j => part (w j))
  have hlt (j : Fin 4) : part (v j) * part (w j) ≤ qNat * qNat :=
    Nat.mul_le_mul (TLS09.part_lt _).le (TLS09.part_lt _).le
  have hd : d ≤ 4 * (qNat * qNat) := by
    have := hlt 0
    have h1 := hlt 1
    have h2 := hlt 2
    have h3 := hlt 3
    simp only [d,blend]
    omega
  obtain ⟨k,hk⟩ := TLS09.blend_dvd _ _ h
  change d = _ at hk
  refine ⟨k,(mult*qNat-T)*k,?_,?_⟩
  · change mult * d = _
    rw [hk,← mul_assoc,← add_mul,Nat.add_sub_of_le (by decide : T ≤ mult * qNat)]
  · rw [hk] at hd
    have he : (mult*qNat-T)*k ≤ qNat*k := Nat.mul_le_mul_right _ (by decide)
    exact he.trans_lt (hd.trans_lt (by decide))

private def exitBright (v : V) : ℕ :=
  let z := blend v exitWords
  z ^^^ (z + exitBias)

private lemma zero_exit {r : Fin 8} (hr : ExitLaneRule r) (v : V)
    (h : modulus ∣ bil v (reducedExits r)) : (exitBright v).testBit (loc r.val) = false := by
  obtain ⟨u,l,hl,hw⟩ := blend_exit hr v
  obtain ⟨k,e,hk,he⟩ := product_exit v (reducedExits r) h
  obtain ⟨b,hb⟩ := TLS09.atom_word hr.2.1
  have hh := hr.2.2.1
  have hft : F ≤ T := by decide
  rw [hk] at hw
  have first : (blend v exitWords).testBit (loc r.val) = decide ((2*u+k) % 2 = 1) := by
    apply TLS09.read_head _ (TLS09.head_bound (r := r.val) (l := l) (he.trans_le hft) (by omega))
    rw [hw]
    ring
  have nextBit : (blend v exitWords + exitBias).testBit (loc r.val) =
      decide ((2*u+k+2*b) % 2 = 1) := by
    apply TLS09.read_head _ (TLS09.head_bound (r := r.val) (e := e+(T-F)) (l := l+low exitBias r.val)
      (by omega) (by omega))
    rw [hw]
    conv_lhs => rhs; rw [hb]
    ring
  have hm : (2*u+k+2*b) % 2 = (2*u+k) % 2 := by omega
  unfold exitBright
  rw [Nat.testBit_xor,first,nextBit,hm]
  simp

private def exitFits (v : V) (skip : ℕ) : Bool :=
  ((exitBright v ||| skip) &&& exitHeads) == exitHeads

private lemma exitFits_sound {v : V} {r : Fin 8} {skip : ℕ} (h : exitFits v skip = true)
    (hs : skip.testBit (loc r.val) ≠ true) : ¬ modulus ∣ bil v (reducedExits r) := by
  intro hd
  have hr := exitLane_cert r
  have ht : ((exitBright v ||| skip) &&& exitHeads).testBit (loc r.val) = true := by
    rw [beq_iff_eq.mp h]
    exact hr.1
  rw [Nat.testBit_and,Nat.testBit_or,zero_exit hr v hd] at ht
  exact hs (by simpa using (Bool.and_eq_true_iff.mp ht).1)

private def exitMark (i : ℕ) : ℕ :=
  if 1124 ≤ i ∧ i < 1132 then TLS09.stopBit (i - 1124) else 0

private lemma exitMark_away {i r : ℕ} (hr : 1124 ≤ r) (hne : r ≠ i) :
    (exitMark i).testBit (loc (r - 1124)) ≠ true := by
  by_cases hi : 1124 ≤ i ∧ i < 1132
  · rw [exitMark,if_pos hi]
    intro h
    have he := TLS09.stop_at.mp h
    exact hne (by omega)
  · simp [exitMark,hi]

def exteriorOK (a b c : ℕ) (n : V) : Bool :=
  exitFits (TLS09.removeLast n) 0 && exitFits (TLS09.onlyLast n) 0 &&
    exitFits n (exitMark a ||| exitMark b ||| exitMark c)

lemma exteriorOK_sound {a b c r : ℕ} {n : V} (hr : 1124 ≤ r ∧ r < 1132)
    (h : exteriorOK a b c n = true) :
    (¬modulus ∣ X n (reducedCoefficient r)) ∧ (¬modulus ∣ Y n (reducedCoefficient r)) ∧
      (Avoid a b c r → ¬modulus ∣ X n (reducedCoefficient r) + Y n (reducedCoefficient r)) := by
  let i : Fin 8 := ⟨r-1124,by omega⟩
  have he : reducedCoefficient r = reducedExits i := by
    funext j
    simp [reducedCoefficient,hr,i]
  obtain ⟨hxy,hz⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
  rw [he]
  refine ⟨exitFits_sound (r := i) hx (by simp),exitFits_sound (r := i) hy (by simp),?_⟩
  intro away
  rw [TLS09.add_xy]
  apply exitFits_sound (r := i) hz
  have h1 := exitMark_away hr.1 away.1
  have h2 := exitMark_away hr.1 away.2.1
  have h3 := exitMark_away hr.1 away.2.2
  intro hit
  rw [Nat.testBit_or,Nat.testBit_or] at hit
  exact (Bool.or_eq_true_iff.mp hit).elim
    (fun h' => (Bool.or_eq_true_iff.mp h').elim h1 h2) h3

end JR13
