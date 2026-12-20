import Conjectures.Goldbach.FnsIrreducibility.Proof057

/- OrbitDisc13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

theorem disc_cert (q t : K) (hg : curve q t = 0) :
    discN q t * (hauptD q t * orbitD q t) = hauptN q t * orbitN q t * discD q t := by
  unfold curve at hg
  unfold discN discD orbitN orbitD hauptN hauptD
  linear_combination (-q*t*(t - 1)*(q^8*t^2 - 3*q^8*t + 2*q^8 - q^7*t^3 + q^7*t^2 - 3*q^7*t + 3*q^7 + q^6*t^3 +
      q^6*t^2 + 26*q^6*t - 24*q^6 - 3*q^5*t^2 - 69*q^5*t + 55*q^5 - 3*q^4*t^3 + 8*q^4*t^2 + 87*q^4*t -
      62*q^4 + 4*q^3*t^3 - 9*q^3*t^2 - 60*q^3*t + 36*q^3 - 3*q^2*t^3 + 7*q^2*t^2 + 23*q^2*t - 10*q^2 +
      q*t^3 - 4*q*t^2 - 4*q*t + q + t^2)) * hg

end FNSBridge.Mod13
end

/- OrbitCube13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

theorem cube_cert (q t : K) (hg : curve q t = 0) :
    (facN q t)^3 * (orbitD q t * (hauptD q t)^2) =
      orbitN q t * ((hauptN q t)^2+5*hauptN q t*hauptD q t+13*(hauptD q t)^2) * (facD q t)^3 := by
  unfold curve at hg
  unfold facN facD orbitN orbitD hauptN hauptD
  linear_combination (-(q - 1)^9*(q^14*t^4 - 4*q^14*t^3 + 5*q^14*t^2 - 2*q^14*t - q^13*t^5 + q^13*t^4 + 4*q^13*t^3 -
      7*q^13*t^2 + 3*q^13*t + 3*q^12*t^5 - 6*q^12*t^4 + 13*q^12*t^3 + q^12*t^2 - 11*q^12*t -
      5*q^11*t^5 + 16*q^11*t^4 - 105*q^11*t^3 + 14*q^11*t^2 + 71*q^11*t + q^10*t^6 - 9*q^10*t^5 +
      26*q^10*t^4 + 283*q^10*t^3 + 44*q^10*t^2 - 281*q^10*t + 8*q^10 + 22*q^9*t^5 - 102*q^9*t^4 -
      645*q^9*t^3 - 84*q^9*t^2 + 570*q^9*t - 28*q^9 - 2*q^8*t^6 - 23*q^8*t^5 + 214*q^8*t^4 +
      1046*q^8*t^3 - 24*q^8*t^2 - 649*q^8*t + 38*q^8 + 4*q^7*t^6 - 13*q^7*t^5 - 278*q^7*t^4 -
      1122*q^7*t^3 + 89*q^7*t^2 + 453*q^7*t - 25*q^7 - q^6*t^6 + 63*q^6*t^5 + 178*q^6*t^4 +
      861*q^6*t^3 + 3*q^6*t^2 - 212*q^6*t + 8*q^6 - 4*q^5*t^6 - 78*q^5*t^5 + 13*q^5*t^4 - 534*q^5*t^3
      - 81*q^5*t^2 + 72*q^5*t - q^5 + 6*q^4*t^6 + 48*q^4*t^5 - 115*q^4*t^4 + 287*q^4*t^3 + 68*q^4*t^2
      - 17*q^4*t - 4*q^3*t^6 - 11*q^3*t^5 + 88*q^3*t^4 - 130*q^3*t^3 - 30*q^3*t^2 + 2*q^3*t + q^2*t^6
      - 2*q^2*t^5 - 30*q^2*t^4 + 45*q^2*t^3 + 8*q^2*t^2 + q*t^5 + 4*q*t^4 - 10*q*t^3 - q*t^2 + t^3)) * hg

end FNSBridge.Mod13
end

/- OrbitFour13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

theorem four_cert (q t : K) (hg : curve q t = 0) :
    fourN q t * (facD q t * (hauptD q t)^4) =
      facN q t * ((hauptN q t)^4+7*(hauptN q t)^3*hauptD q t+20*(hauptN q t)^2*(hauptD q t)^2+
      19*hauptN q t*(hauptD q t)^3+(hauptD q t)^4)*fourD q t := by
  unfold curve at hg
  unfold fourN fourD facN facD hauptN hauptD
  linear_combination (-q^2*(q^24*t^5 - 4*q^24*t^4 + 6*q^24*t^3 - 4*q^24*t^2 + q^24*t - 9*q^23*t^5 + 27*q^23*t^4 -
      26*q^23*t^3 + 5*q^23*t^2 + 5*q^23*t - 2*q^23 + 41*q^22*t^5 - 81*q^22*t^4 + 27*q^22*t^3 +
      29*q^22*t^2 - 14*q^22*t - q^22 - 5*q^21*t^6 - 74*q^21*t^5 - 48*q^21*t^4 + 320*q^21*t^3 -
      235*q^21*t^2 - 3*q^21*t + 29*q^21 + 29*q^20*t^6 - 44*q^20*t^5 + 976*q^20*t^4 - 1358*q^20*t^3 +
      492*q^20*t^2 + 99*q^20*t - 74*q^20 - 78*q^19*t^6 + 569*q^19*t^5 - 3108*q^19*t^4 + 1807*q^19*t^3
      - 69*q^19*t^2 + 287*q^19*t + 32*q^19 + 9*q^18*t^7 - 29*q^18*t^6 - 841*q^18*t^5 + 3207*q^18*t^4 +
      5037*q^18*t^3 - 2140*q^18*t^2 - 3068*q^18*t - 355*q^18 - 24*q^17*t^7 + 521*q^17*t^6 -
      744*q^17*t^5 + 5600*q^17*t^4 - 26475*q^17*t^3 + 1478*q^17*t^2 + 10878*q^17*t + 4398*q^17 +
      6*q^16*t^7 - 1128*q^16*t^6 + 4419*q^16*t^5 - 24318*q^16*t^4 + 50707*q^16*t^3 + 21274*q^16*t^2 -
      21311*q^16*t - 21641*q^16 - 7*q^15*t^8 + 224*q^15*t^7 - 256*q^15*t^6 - 2784*q^15*t^5 +
      29477*q^15*t^4 - 26946*q^15*t^3 - 94162*q^15*t^2 + 15477*q^15*t + 67537*q^15 - 3*q^14*t^8 -
      342*q^14*t^7 + 3820*q^14*t^6 - 9867*q^14*t^5 + 9274*q^14*t^4 - 92798*q^14*t^3 + 206648*q^14*t^2
      + 52030*q^14*t - 155892*q^14 + 31*q^13*t^8 - 237*q^13*t^7 - 4905*q^13*t^6 + 20719*q^13*t^5 -
      73256*q^13*t^4 + 253078*q^13*t^3 - 249854*q^13*t^2 - 243031*q^13*t + 286015*q^13 + 2*q^12*t^9 -
      72*q^12*t^8 + 1660*q^12*t^7 - 2937*q^12*t^6 - 2022*q^12*t^5 + 80948*q^12*t^4 - 278660*q^12*t^3 +
      57106*q^12*t^2 + 584959*q^12*t - 432976*q^12 + 7*q^11*t^9 - 133*q^11*t^8 - 1090*q^11*t^7 +
      11705*q^11*t^6 - 39819*q^11*t^5 + 9114*q^11*t^4 + 54881*q^11*t^3 + 412187*q^11*t^2 -
      1001272*q^11*t + 550052*q^11 + 271*q^10*t^8 - 2312*q^10*t^7 - 5090*q^10*t^6 + 47596*q^10*t^5 -
      101267*q^10*t^4 + 275864*q^10*t^3 - 931459*q^10*t^2 + 1306211*q^10*t - 587994*q^10 - 18*q^9*t^9
      + 149*q^9*t^8 + 3161*q^9*t^7 - 8744*q^9*t^6 - 1620*q^9*t^5 + 81237*q^9*t^4 - 435980*q^9*t^3 +
      1160372*q^9*t^2 - 1324180*q^9*t + 525063*q^9 - 2*q^8*t^9 - 424*q^8*t^8 - q^8*t^7 + 9638*q^8*t^6
      - 42142*q^8*t^5 + 15266*q^8*t^4 + 339494*q^8*t^3 - 980857*q^8*t^2 + 1045592*q^8*t - 386444*q^8 +
      21*q^7*t^9 + 89*q^7*t^8 - 2153*q^7*t^7 - 431*q^7*t^6 + 42443*q^7*t^5 - 74081*q^7*t^4 -
      147187*q^7*t^3 + 590159*q^7*t^2 - 639383*q^7*t + 230507*q^7 - 4*q^6*t^9 + 221*q^6*t^8 +
      1485*q^6*t^7 - 4570*q^6*t^6 - 19752*q^6*t^5 + 63308*q^6*t^4 + 23057*q^6*t^3 - 253713*q^6*t^2 +
      299271*q^6*t - 109302*q^6 - 10*q^5*t^9 - 179*q^5*t^8 - 344*q^5*t^7 + 3286*q^5*t^6 + 4110*q^5*t^5
      - 29396*q^5*t^4 + 11481*q^5*t^3 + 76020*q^5*t^2 - 105247*q^5*t + 40279*q^5 + 6*q^4*t^9 +
      54*q^4*t^8 - 28*q^4*t^7 - 1072*q^4*t^6 + 167*q^4*t^5 + 8258*q^4*t^4 - 8345*q^4*t^3 -
      14858*q^4*t^2 + 27026*q^4*t - 11208*q^4 - q^3*t^9 - 6*q^3*t^8 + 25*q^3*t^7 + 173*q^3*t^6 -
      268*q^3*t^5 - 1376*q^3*t^4 + 2461*q^3*t^3 + 1575*q^3*t^2 - 4845*q^3*t + 2262*q^3 - 3*q^2*t^7 -
      11*q^2*t^6 + 50*q^2*t^5 + 121*q^2*t^4 - 392*q^2*t^3 - 17*q^2*t^2 + 563*q^2*t - 311*q^2 - 3*q*t^5
      - 4*q*t^4 + 32*q*t^3 - 14*q*t^2 - 37*q*t + 26*q - t^3 + t^2 + t - 1)) * hg

end FNSBridge.Mod13
end

/- OrbitFactor13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K]
set_option maxHeartbeats 1200000 in

private theorem quad_ratio (n d : K) (h : d ≠ 0) :
    (n/d)^2+5*(n/d)+13 = (n^2+5*n*d+13*d^2)/d^2 := by field_simp
set_option maxHeartbeats 1200000 in

private theorem quart_ratio (n d : K) (h : d ≠ 0) :
    (n/d)^4+7*(n/d)^3+20*(n/d)^2+19*(n/d)+1 =
      (n^4+7*n^3*d+20*n^2*d^2+19*n*d^3+d^4)/d^4 := by field_simp
set_option maxHeartbeats 1200000 in

theorem orbit_factor {q t : K} (hq : q ≠ 0) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hg : curve q t = 0) :
    discQ q t = hauptQ q t * orbitQ q t ∧
    fourQ q t ^ 3 = orbitQ q t * (hauptQ q t ^2+5*hauptQ q t+13) *
      (hauptQ q t ^4+7*hauptQ q t ^3+20*hauptQ q t ^2+19*hauptQ q t+1)^3 := by
  have ht := sub_ne_zero.mpr ht1
  have hu := sub_ne_zero.mpr hq1
  have nd : discD q t ≠ 0 := mul_ne_zero hq ht
  have nf : fourD q t ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht)
  have no : orbitD q t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq (pow_ne_zero _ hu)) (pow_ne_zero _ ht)
  have na : facD q t ≠ 0 := pow_ne_zero _ hu
  have nh : hauptD q t ≠ 0 := mul_ne_zero hq (pow_ne_zero _ hu)
  have ef : fourQ q t = facQ q t *
      (hauptQ q t ^4+7*hauptQ q t ^3+20*hauptQ q t ^2+19*hauptQ q t+1) := by
    unfold fourQ facQ hauptQ
    rw [quart_ratio _ _ nh,div_mul_div_comm,div_eq_div_iff nf (mul_ne_zero na (pow_ne_zero 4 nh))]
    exact four_cert q t hg
  have ea : facQ q t ^3 = orbitQ q t * (hauptQ q t ^2+5*hauptQ q t+13) := by
    unfold facQ orbitQ hauptQ
    rw [quad_ratio _ _ nh,div_mul_div_comm,div_pow,
      div_eq_div_iff (pow_ne_zero 3 na) (mul_ne_zero no (pow_ne_zero 2 nh))]
    exact cube_cert q t hg
  constructor
  · unfold discQ hauptQ orbitQ
    rw [div_mul_div_comm,div_eq_div_iff nd (mul_ne_zero nh no)]
    exact disc_cert q t hg
  · rw [ef,mul_pow,ea]

end FNSBridge.Mod13
end
