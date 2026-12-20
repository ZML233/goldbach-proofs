import Conjectures.Erdos.P114.M0279
namespace EHP.Certificates
structure SamplingTrigBounds where
  sinLow : ℚ
  sinHigh : ℚ
  cosLow : ℚ
def samplingTrigBounds : ℕ → SamplingTrigBounds
  | 2 => ⟨7071066/10000000, 7071069/10000000, 7071066/10000000⟩
  | 3 => ⟨4999998/10000000, 5000001/10000000, 8660253/10000000⟩
  | 4 => ⟨3826833/10000000, 3826836/10000000, 9238794/10000000⟩
  | 5 => ⟨3090168/10000000, 3090171/10000000, 9510564/10000000⟩
  | _ => ⟨0,0,0⟩
structure RadialSamplingRow where
  cutoff : ℚ
  radius : ℚ
  resolvent : ℚ
  rate : ℚ
def descentRadialRow : ℕ → RadialSamplingRow
  | 2 => ⟨133/100, 2827/5000, 147/100, 463/1000⟩
  | 3 => ⟨138/100, 1313/2500, 1381/1000, 381/1000⟩
  | 4 => ⟨142/100, 62/125, 1327/1000, 359/1000⟩
  | 5 => ⟨145/100, 4757/10000, 1293/1000, 389/1000⟩
  | _ => ⟨0,0,0,0⟩
def descentRadialRowAt (n k : ℕ) : RadialSamplingRow :=
  if n=9 then match k with
    | 2 => ⟨27/20,13719/25000,14309/10000,8373/20000⟩
    | 3 => ⟨139/100,51763/100000,136601/100000,43573/100000⟩
    | 4 => ⟨36/25,48231/100000,26063/20000,4613/12500⟩
    | _ => ⟨0,0,0,0⟩
  else if n=8 then match k with
    | 2 => ⟨137/100,10657/20000,139651/100000,10151/25000⟩
    | 3 => ⟨71/50,49599/100000,33157/25000,38707/100000⟩
    | _ => ⟨0,0,0,0⟩
  else descentRadialRow k
def radialContourFraction : ℚ := 9999/10000
def radialProductFactor : ℚ := 14143/10000
def RadialSamplingRow.errorUpper (r : RadialSamplingRow) (n k : ℕ) : ℚ :=
  let t := samplingTrigBounds k
  samplingPiUpper*((n-k:ℕ):ℚ)*r.cutoff*
    (1/((k:ℚ)*t.sinLow)-2/samplingPiUpper+
      (2/samplingPiLower-t.cosLow/((k:ℚ)*t.sinHigh))*r.rate/(2*(n:ℚ)-1))
def RadialSamplingRow.valid (r : RadialSamplingRow) (n k : ℕ) (sample : ℚ) : Prop :=
  2≤k ∧ k≤5 ∧ 1<r.cutoff ∧ r.cutoff≤2 ∧ 1<radialContourFraction*r.cutoff ∧
  0≤r.radius ∧ r.radius<1 ∧ 1/(radialContourFraction*r.cutoff^2)≤r.radius ∧
  1/(1-r.radius^2)≤r.resolvent ∧ r.resolvent≤2 ∧ 0≤r.rate ∧ r.rate≤1 ∧
  (2*r.resolvent)^k*radialProductFactor^(n-k)/(radialContourFraction*r.cutoff)^(2*n)≤r.rate ∧
  r.errorUpper n k≤sample
instance instDecidableRadialSamplingRow (r : RadialSamplingRow) (n k : ℕ) (sample : ℚ) :
    Decidable (r.valid n k sample) := by
  unfold RadialSamplingRow.valid
  infer_instance
end EHP.Certificates
