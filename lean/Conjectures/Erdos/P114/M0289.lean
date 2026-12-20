import Conjectures.Erdos.P114.M0279
import Conjectures.Erdos.P114.M0065
import Conjectures.Erdos.P114.M0283
import Conjectures.Erdos.P114.M0095
open Finset
namespace EHP.Certificates
def samplingFactorLower (k : ℕ) : ℚ :=
  1/(1-(samplingPiLower/(2*(k:ℚ)))^2/6+(samplingAngleUpper k)^4/120)
def descentContourRate (n k : ℕ) : ℚ :=
  (2:ℚ)^k*(17/12:ℚ)^(n-k)/((999/1000:ℚ)^2*(42/25:ℚ)^2-999/1000)^n
def rationalContourSamplingUpper (n k : ℕ) (T ρ : ℚ) : ℚ :=
  samplingPiUpper*((n-k:ℕ):ℚ)*T*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
      (2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))*
        ρ/(2*(n:ℚ)-1))
def contourSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (42/25) (descentContourRate n k)
def descentDiskRate (n k : ℕ) : ℚ :=
  (2*(5/4:ℚ))^k*(17/12:ℚ)^(n-k)/
    (((999/1000:ℚ)*(3/2))^(2*n)*(179/200:ℚ)^(n-k))
def diskSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (3/2) (descentDiskRate n k)
structure DescentRadiusBand where
  upper : ℚ
  share : ℚ
  remaining : ℚ
  scale : ℚ
namespace DescentRadiusBand
def coefficient (b : DescentRadiusBand) (m j : ℕ) (lo : ℚ) : ℚ :=
  min (min (peelCap (PeeledRoots.peeledRow m) j)
    (peelTranslated (m-1) j (PeeledRoots.peeledRow (m-1)) b.upper b.remaining)
    ) (markedMeanCap (m-1) lo b.upper j)
def rootTerm (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ) (lo : ℚ) (j : ℕ) : ℚ :=
  let fresh := b.coefficient m j lo/lo^j
  if j<old.size then min fresh
    ((descentEntry old j/descentChooseRatio n m j)/(lo*b.scale)^j) else fresh
def nextCap (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ) (j : ℕ) (lo : ℚ) : ℚ :=
  let fresh := descentChooseRatio n m j*b.coefficient m j lo*b.scale^j
  if j<old.size then min (descentEntry old j) fresh else fresh
def valid (b : DescentRadiusBand) (n m : ℕ) (old after : Array ℕ)
    (line sample gain lo : ℚ) : Prop :=
  0≤lo ∧ lo≤b.upper ∧ b.upper≤1 ∧
  0≤b.share ∧ b.share<1 ∧ 0<b.remaining ∧ 0<b.scale ∧
  1≤(m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining ∧
  (line + sample*b.upper*b.scale ≤ (913/500:ℚ)*gain*b.scale ∨
    (0<lo ∧ (∑ i ∈ range m, b.rootTerm n m old lo (m-i))<1)) ∧
  (∀ i : Fin (m-1), let j := (i:ℕ)+2; b.nextCap n m old j lo ≤ descentEntry after j)
instance instDecidableRadiusBand (b : DescentRadiusBand) (n m : ℕ) (old after : Array ℕ) (line sample gain lo : ℚ) :
    Decidable (b.valid n m old after line sample gain lo) := by
  unfold valid
  infer_instance
end DescentRadiusBand
def descentRadiusCover (n m : ℕ) (old after : Array ℕ) (line sample gain : ℚ) :
    ℚ → List DescentRadiusBand → Bool
  | lo, [] => decide (1≤lo)
  | lo, b::bs => decide (b.valid n m old after line sample gain lo) &&
    descentRadiusCover n m old after line sample gain b.upper bs
structure ConditionalDescentStep where
  k : ℕ
  sample : ℚ
  gain : ℚ
  after : Array ℕ
  bands : List DescentRadiusBand
def ConditionalDescentStep.valid (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) : Prop :=
  let m := n-s.k
  2≤s.k ∧ s.k+5≤n ∧ m≤17 ∧ 0≤s.sample ∧ 0<s.gain ∧
  0<samplingSinLower s.k ∧ 0≤samplingCosLower s.k ∧
  ((samplingUpper n s.k≤s.sample ∨ (descentContourRate n s.k≤1 ∧ contourSamplingUpper n s.k≤s.sample) ∨
    (descentDiskRate n s.k≤1 ∧ diskSamplingUpper n s.k≤s.sample)) ∨
    (descentRadialRowAt n s.k).valid n s.k s.sample) ∧
  s.gain≤samplingFactorLower s.k ∧ s.after.size=m+1 ∧
  descentRadiusCover n m old s.after line s.sample s.gain 0 s.bands=true
instance instDecidableConditionalDescentStep (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ) :
    Decidable (s.valid n old line) := by unfold ConditionalDescentStep.valid; infer_instance
end EHP.Certificates
