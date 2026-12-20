import Conjectures.Erdos.P114.M4314
section
namespace EHP.Certificates
inductive NonicBoxProof
  | outside
  | bound (m : ℚ)
  | splitA (left right : NonicBoxProof)
  | splitB (left right : NonicBoxProof)
  deriving Inhabited
def NonicBoxProof.checks (l u v w : ℚ) : NonicBoxProof → Bool
  | .outside => decide (1 < l^2+v^2)
  | .bound m => decide (1/2 < m ∧ nonicLogEnvelope l u v w m ≤ 28/27)
  | .splitA left right =>
    left.checks l ((l+u)/2) v w && right.checks ((l+u)/2) u v w
  | .splitB left right =>
    left.checks l u v ((v+w)/2) && right.checks l u ((v+w)/2) w
theorem NonicBoxProof.sound {a b c d e f : ℝ}
    (henergy : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1) (tree : NonicBoxProof)
    (l u v w : ℚ) (hcheck : tree.checks l u v w)
    (hl : 0 ≤ (l:ℝ)) (hv : 0 ≤ (v:ℝ))
    (hla : (l:ℝ) ≤ a) (hau : a ≤ (u:ℝ))
    (hvb : (v:ℝ) ≤ b) (hbw : b ≤ (w:ℝ)) :
    nonicLogMajorant a b c d e f ≤ 28/27 := by
  induction tree generalizing l u v w with
  | outside =>
    have hh : (1:ℚ) < l^2+v^2 := of_decide_eq_true hcheck
    have hh' : (1:ℝ) < (l:ℝ)^2+(v:ℝ)^2 := by exact_mod_cast hh
    linarith only [henergy,hh',pow_le_pow_left₀ hl hla 2,pow_le_pow_left₀ hv hvb 2,
      sq_nonneg c,sq_nonneg d,sq_nonneg e,sq_nonneg f]
  | bound m =>
    have hh : 1/2 < m ∧ nonicLogEnvelope l u v w m ≤ 28/27 := of_decide_eq_true hcheck
    have hm := (Rat.cast_lt (K:=ℝ)).mpr hh.1
    push_cast at hm
    refine (nonicLogMajorant_le_envelope henergy hl hv hla hau hvb hbw hm).trans ?_
    have hq := (Rat.cast_le (K:=ℝ)).mpr hh.2
    push_cast [nonicLogEnvelope] at hq
    exact hq
  | splitA left right ihl ihr =>
    simp only [checks, Bool.and_eq_true] at hcheck
    obtain ⟨hleft,hright⟩ := hcheck
    have hmid : ((((l+u)/2:ℚ):ℝ))=((l:ℝ)+(u:ℝ))/2 := by push_cast; rfl
    by_cases ham : a ≤ (((l+u)/2:ℚ):ℝ)
    · exact ihl _ _ _ _ hleft hl hv hla ham hvb hbw
    · exact ihr _ _ _ _ hright (by rw [hmid]; linarith) hv (le_of_not_ge ham) hau hvb hbw
  | splitB left right ihl ihr =>
    simp only [checks, Bool.and_eq_true] at hcheck
    obtain ⟨hleft,hright⟩ := hcheck
    have hmid : ((((v+w)/2:ℚ):ℝ))=((v:ℝ)+(w:ℝ))/2 := by push_cast; rfl
    by_cases hbm : b ≤ (((v+w)/2:ℚ):ℝ)
    · exact ihl _ _ _ _ hleft hl hv hla hau hvb hbm
    · exact ihr _ _ _ _ hright hl (by rw [hmid]; linarith) hla hau (le_of_not_ge hbm) hbw
end EHP.Certificates
end
section
namespace EHP.Certificates
def nonicLogCover : NonicBoxProof :=
  (.splitA
  (.splitB
    (.splitA
      (.bound (5/8))
      (.splitB
        (.bound (5/8))
        (.splitA
          (.bound (3/4))
          (.splitB
            (.bound (3/4))
            (.splitA
              (.bound (3/4))
              (.splitB
                (.bound (3/4))
                (.bound (3/4))))))))
    (.splitA
      (.splitB
        (.bound (3/4))
        (.splitA
          (.splitB
            (.bound (5/8))
            (.bound (5/8)))
          (.splitB
            (.bound (3/4))
            (.bound (1)))))
      (.splitB
        (.splitA
          (.splitB
            (.bound (3/4))
            (.splitA
              (.bound (3/4))
              (.bound (1))))
          (.splitB
            (.splitA
              (.bound (1))
              (.splitB
                (.bound (1))
                (.bound (1))))
            (.splitA
              (.splitB
                (.bound (1))
                (.bound (1)))
              (.splitB
                (.bound (1))
                (.bound (5/4))))))
        (.splitA
          (.splitB
            (.splitA
              (.bound (1))
              (.bound (1)))
            (.bound (5/4)))
          (.splitB
            (.splitA
              (.bound (5/4))
              (.splitB
                (.bound (5/4))
                (.bound (5/4))))
            (.bound (2)))))))
  (.splitB
    (.splitA
      (.splitB
        (.splitA
          (.bound (3/4))
          (.splitB
            (.bound (3/4))
            (.splitA
              (.bound (1))
              (.bound (1)))))
        (.splitA
          (.splitB
            (.splitA
              (.bound (3/4))
              (.splitB
                (.bound (3/4))
                (.bound (1))))
            (.splitA
              (.splitB
                (.bound (1))
                (.bound (1)))
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (1)))
                (.splitA
                  (.bound (1))
                  (.splitB
                    (.bound (1))
                    (.bound (1)))))))
          (.splitB
            (.splitA
              (.splitB
                (.bound (1))
                (.splitA
                  (.bound (1))
                  (.bound (1))))
              (.splitB
                (.bound (5/4))
                (.splitA
                  (.bound (1))
                  (.bound (5/4)))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (5/4)))
                (.splitA
                  (.splitB
                    (.bound (1))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))))
              (.splitB
                (.splitA
                  (.bound (5/4))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4))))
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))))))))
      (.splitB
        (.splitA
          (.splitB
            (.bound (1))
            (.splitA
              (.bound (1))
              (.bound (5/4))))
          (.splitB
            (.bound (5/4))
            (.bound (2))))
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.bound (5/4))
                (.splitA
                  (.bound (5/4))
                  (.bound (5/4))))
              (.splitB
                (.bound (5/4))
                (.bound (3/2))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (3/2))
                  (.bound (3/2)))
                (.splitA
                  (.bound (3/2))
                  (.bound (3/2))))
              (.splitB
                (.bound (2))
                (.bound (2)))))
          (.splitB
            (.splitA
              (.bound (2))
              (.bound (2)))
            (.splitA
              (.bound (3))
              .outside)))))
    (.splitA
      (.splitB
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (1)))
                (.splitA
                  (.bound (1))
                  (.bound (5/4))))
              (.splitB
                (.splitA
                  (.bound (5/4))
                  (.splitB
                    (.bound (1))
                    (.bound (5/4))))
                (.splitA
                  (.bound (5/4))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4))))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (5/4)))
                (.bound (3/2)))
              (.splitB
                (.splitA
                  (.bound (5/4))
                  (.bound (3/2)))
                (.bound (2)))))
          (.splitB
            (.splitA
              (.splitB
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4))))
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))))
              (.splitB
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (3/2)))
                  (.splitB
                    (.bound (3/2))
                    (.bound (3/2))))
                (.splitA
                  (.bound (2))
                  (.bound (2)))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (3/2))
                  (.bound (3/2)))
                (.bound (2)))
              (.splitB
                (.bound (2))
                (.bound (2))))))
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.bound (5/4))
                (.bound (5/4)))
              (.bound (2)))
            .outside)
          (.splitB
            (.bound (4))
            .outside)))
      (.splitB
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.splitA
                  (.bound (2))
                  (.bound (2)))
                (.bound (2)))
              (.splitB
                (.bound (2))
                (.bound (2))))
            (.splitA
              (.bound (3))
              .outside))
          .outside)
        .outside))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem nonicLogCover_checked : nonicLogCover.checks 0 1 0 1 := by decide +kernel
end EHP.Certificates
namespace EHP
theorem nonicLogMajorant_le {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1) : nonicLogMajorant a b c d e f ≤ 28/27 := by
  have ha' : a ≤ 1 := by
    nlinarith only [h, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg e, sq_nonneg f, sq_nonneg (a-1)]
  have hb' : b ≤ 1 := by
    nlinarith only [h, sq_nonneg a, sq_nonneg c, sq_nonneg d,
      sq_nonneg e, sq_nonneg f, sq_nonneg (b-1)]
  exact Certificates.NonicBoxProof.sound h _ _ _ _ _ Certificates.nonicLogCover_checked
    (by norm_num) (by norm_num) (by simpa using ha) (by simpa using ha')
    (by simpa using hb) (by simpa using hb')
end EHP
end
