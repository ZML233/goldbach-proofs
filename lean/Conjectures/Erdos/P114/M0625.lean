import Conjectures.Erdos.P114.M0622
import Conjectures.Erdos.P114.M0273
namespace EHP.Certificates.PeeledRoots
theorem bounds2 : PeeledCoefficientBounds 2 caps2 :=
  certify_peeled_quadratic caps2 (by decide +kernel) (by decide +kernel)
theorem bounds3 : PeeledCoefficientBounds 3 caps3 :=
  certify_peeled_row 2 (by decide) caps2 caps3 bounds2
    (by decide +kernel) cover3 checked3
theorem bounds4 : PeeledCoefficientBounds 4 caps4 :=
  certify_peeled_row 3 (by decide) caps3 caps4 bounds3
    (by decide +kernel) cover4 checked4
theorem bounds5 : PeeledCoefficientBounds 5 caps5 :=
  certify_peeled_row 4 (by decide) caps4 caps5 bounds4
    (by decide +kernel) cover5 checked5
theorem bounds6 : PeeledCoefficientBounds 6 caps6 :=
  certify_peeled_row 5 (by decide) caps5 caps6 bounds5
    (by decide +kernel) cover6 checked6
theorem bounds7 : PeeledCoefficientBounds 7 caps7 :=
  certify_peeled_row 6 (by decide) caps6 caps7 bounds6
    (by decide +kernel) cover7 checked7
theorem bounds8 : PeeledCoefficientBounds 8 caps8 :=
  certify_peeled_row 7 (by decide) caps7 caps8 bounds7
    (by decide +kernel) cover8 checked8
theorem bounds9 : PeeledCoefficientBounds 9 caps9 :=
  certify_peeled_row 8 (by decide) caps8 caps9 bounds8
    (by decide +kernel) cover9 checked9
theorem bounds10 : PeeledCoefficientBounds 10 caps10 :=
  certify_peeled_row 9 (by decide) caps9 caps10 bounds9
    (by decide +kernel) cover10 checked10
theorem bounds11 : PeeledCoefficientBounds 11 caps11 :=
  certify_peeled_row 10 (by decide) caps10 caps11 bounds10
    (by decide +kernel) cover11 checked11
theorem bounds12 : PeeledCoefficientBounds 12 caps12 :=
  certify_peeled_row 11 (by decide) caps11 caps12 bounds11
    (by decide +kernel) cover12 checked12
theorem bounds13 : PeeledCoefficientBounds 13 caps13 :=
  certify_peeled_row 12 (by decide) caps12 caps13 bounds12
    (by decide +kernel) cover13 checked13
theorem bounds14 : PeeledCoefficientBounds 14 caps14 :=
  certify_peeled_row 13 (by decide) caps13 caps14 bounds13
    (by decide +kernel) cover14 checked14
theorem bounds15 : PeeledCoefficientBounds 15 caps15 :=
  certify_peeled_row 14 (by decide) caps14 caps15 bounds14
    (by decide +kernel) cover15 checked15
theorem bounds16 : PeeledCoefficientBounds 16 caps16 :=
  certify_peeled_row 15 (by decide) caps15 caps16 bounds15
    (by decide +kernel) cover16 checked16
theorem bounds17 : PeeledCoefficientBounds 17 caps17 :=
  certify_peeled_row 16 (by decide) caps16 caps17 bounds16
    (by decide +kernel) cover17 checked17
theorem bounds_for_degree (m : ℕ) (hl : 2≤m) (hh : m≤17) :
    PeeledCoefficientBounds m (peeledRow m) := by
  interval_cases m
  · exact bounds2
  · exact bounds3
  · exact bounds4
  · exact bounds5
  · exact bounds6
  · exact bounds7
  · exact bounds8
  · exact bounds9
  · exact bounds10
  · exact bounds11
  · exact bounds12
  · exact bounds13
  · exact bounds14
  · exact bounds15
  · exact bounds16
  · exact bounds17
end EHP.Certificates.PeeledRoots
