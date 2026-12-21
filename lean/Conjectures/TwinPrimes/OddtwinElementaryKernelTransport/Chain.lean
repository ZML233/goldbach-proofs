import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Split

namespace ElementaryKernelTransport

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma chain (F : Type) [Field F] [Fintype F] (c : ℝ)
    (ha : Vanish (F:=F) (fun κ n s h => D κ n s h prime prime -
      2 * D κ n s h prime (Zc n c A) + d c A A κ n s h))
    (hl : Vanish (F:=F) (d c L L))
    (hbl : Vanish (F:=F) (d c B L))
    (hh : Vanish (F:=F) (d c H H))
    (hih : Vanish (F:=F) (d c I H))
    (hm : Vanish (F:=F) (fun κ n s h => d c I I κ n s h - d c M M κ n s h)) :
    Vanish (F:=F) (remainder c) := by
  intro ε hε
  have he : 0 < ε/8 := by positivity
  obtain ⟨a, ha₀, ha₁⟩ := ha _ he
  obtain ⟨b, hb₀, hb₁⟩ := hl _ he
  obtain ⟨u, hu₀, hu₁⟩ := hbl _ he
  obtain ⟨v, hv₀, hv₁⟩ := hh _ he
  obtain ⟨w, hw₀, hw₁⟩ := hih _ he
  obtain ⟨z, hz₀, hz₁⟩ := hm _ he
  refine ⟨min (min a b) (min (min u v) (min w z)),
    lt_min (lt_min ha₀ hb₀) (lt_min (lt_min hu₀ hv₀) (lt_min hw₀ hz₀)), fun κ hκ hk => ?_⟩
  obtain ⟨hab, ht⟩ := le_min_iff.mp hk
  obtain ⟨huv, hwz⟩ := le_min_iff.mp ht
  obtain ⟨hκa, hκb⟩ := le_min_iff.mp hab
  obtain ⟨hκu, hκv⟩ := le_min_iff.mp huv
  obtain ⟨hκw, hκz⟩ := le_min_iff.mp hwz
  filter_upwards [ha₁ κ hκ hκa, hb₁ κ hκ hκb, hu₁ κ hκ hκu,
    hv₁ κ hκ hκv, hw₁ κ hκ hκw, hz₁ κ hκ hκz] with n na nb nu nv nw nz s h hs
  have ea := abs_le.mp (na s h hs)
  have eb := abs_le.mp (nb s h hs)
  have eu := abs_le.mp (nu s h hs)
  have ev := abs_le.mp (nv s h hs)
  have ew := abs_le.mp (nw s h hs)
  have ez := abs_le.mp (nz s h hs)
  have split : d c A A κ n s h =
      d c L L κ n s h + 2 * d c B L κ n s h + d c H H κ n s h +
        2 * d c I H κ n s h + d c I I κ n s h := bands c κ n s h
  change |D κ n s h prime prime - 2 * D κ n s h prime (Zc n c A) + d c M M κ n s h| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [ea, eb, eu, ev, ew, ez, split]

end ElementaryKernelTransport
