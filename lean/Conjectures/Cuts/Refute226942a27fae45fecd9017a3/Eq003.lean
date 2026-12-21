import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq002

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:972. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e1291 [Identities X] (x y z : X) : (T (b x y) (K (s x y) z)) = (T (s y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1290 y x z))) (e467 y x (K (s x y) z))))
theorem e1292 [Identities X] (x y z : X) : (T (b x y) (K (s x y) z)) = (b x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1291 x y z))) (e43 y x))
theorem e1293 [Identities X] (x y : X) : ((b x y)*(s (y*(b (b x y) (1:X))) y)) = (K y (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y (s j y))) (e165 y x))) (e206 y (b x y))))
theorem e1294 [Identities X] (x y z : X) : (K x (s (s x (T (b y x) z)) x)) = (T (K x (s y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e1293 y x))) (e382 (b y x) x z)))
theorem e1295 [Identities X] (x y z : X) : (T (K x (s y x)) (K (s y x) z)) = (K x (s (s x (b y x)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (s x j) x))) (e1292 y x z))) (e1294 x y (K (s y x) z))))
theorem e1296 [Identities X] (x y z : X) : (T (K x (s y x)) (K (s y x) z)) = (K x (s y x)) :=
  (Eq.trans (e1295 x y z) (congrArg (fun j : X => (K x (s j x))) (e165 x y)))
theorem e1297 [Identities X] (x y z : X) : (T (K x y) (K (s (y*x) x) z)) = (K x (s (y*x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x j) (K (s (y*x) x) z))) (e15 y x))) (e1296 x (y*x) z))
theorem e1298 [Identities X] (x y z : X) : (T (K x y) (K y z)) = (K x (s (y*x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) (K j z))) (e15 y x))) (e1297 x y z))
theorem e1299 [Identities X] (x y z : X) : (T (K x y) (K y z)) = (K x y) :=
  (Eq.trans (e1298 x y z) (congrArg (fun j : X => (K x j)) (e15 y x)))
theorem e1300 [Identities X] (x y : X) : (b (b (K x y) (1:X)) (1:X)) = (K x y) :=
  (Eq.trans (Eq.symm (e1285 x y)) (e1299 x y x))
theorem e1301 [Identities X] (x y z : X) : (b (K (R x y z) (b x (1:X))) (1:X)) = (K (b x (1:X)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e1282 x y z))) (e1300 (b x (1:X)) (R x y z)))
theorem e1302 [Identities X] (x y : X) : (T x (s y (x*y))) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e933 x y))) (e145 x (1:X)))
theorem e1303 [Identities X] (x y z : X) : ((R x y z)*x) = (x*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j y z))) (e14 x))) (e56 x x y z)))
theorem e1304 [Identities X] (x y : X) : (s (x*(K y x)) x) = (K y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e1069 y x))) (e65 x (K y x)))
theorem e1305 [Identities X] (x y : X) : ((b x y)*(T (b (b x y) (1:X)) y)) = (b x ((b y x)*y)) :=
  (Eq.trans (e581 x y y) (congrArg (fun j : X => (b x j)) (e23 y (b y x))))
theorem e1306 [Identities X] (x y : X) : (K x y) = ((b (y*x) y)*(T (b (b (y*x) y) (1:X)) y)) :=
  (Eq.trans (e726 x y) (Eq.symm (e1305 (y*x) y)))
theorem e1307 [Identities X] (x y : X) : ((s (1:X) x)*(s (y*x) y)) = (s (s (y*x) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(s (y*j) y))) (e97 (1:X) x))) (e70 x y))
theorem e1308 [Identities X] (x y : X) : (s (s ((L (b x (1:X)) x y)*y) (L (b x (1:X)) x y)) y) = ((s (1:X) y)*(y*(x*(T (b x (1:X)) y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) y)*j)) (e1034 x y))) (e1307 y (L (b x (1:X)) x y))))
theorem e1309 [Identities X] (x y : X) : (s (s ((L (b x (1:X)) x y)*y) (L (b x (1:X)) x y)) y) = (L (x*(T (b x (1:X)) y)) y (s (1:X) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1308 x y))) (e31 y (x*(T (b x (1:X)) y))))
theorem e1310 [Identities X] (x y : X) : (L (x*(T (b x (1:X)) y)) y (s (1:X) y)) = (s (y*(x*(T (b x (1:X)) y))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e1034 x y))) (e1309 x y)))
theorem e1311 [Identities X] (x y : X) : (s (x*((b (x*y) x)*(T (b (b (x*y) x) (1:X)) x))) x) = (L (K y x) x (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (s (1:X) x))) (Eq.symm (e1306 y x)))) (e1310 (b (x*y) x) x)))
theorem e1312 [Identities X] (x y : X) : (L (K x y) y (s (1:X) y)) = (s (y*(K x y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*j) y)) (Eq.symm (e1306 x y)))) (e1311 y x)))
theorem e1313 [Identities X] (x y : X) : (L (K x y) y (s (1:X) y)) = (K x y) :=
  (Eq.trans (e1312 x y) (e1304 y x))
theorem e1314 [Identities X] (x y : X) : ((s (1:X) x)*(x*(K y x))) = (K y x) :=
  (Eq.trans (e31 x (K y x)) (e1313 y x))
theorem e1315 [Identities X] (x y : X) : ((b x (1:X))*(K y (b x (1:X)))) = (b x (K y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1314 (b x (1:X)) y))) (e570 x (1:X) ((b x (1:X))*(K y (b x (1:X)))))))
theorem e1316 [Identities X] (x y z : X) : (s (b x (R x y z)) (R x y z)) = ((b x (1:X))*(K (R x y z) (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e1281 x y z))) (e3 (b x (1:X)) (s (b x (R x y z)) (R x y z)))))
theorem e1317 [Identities X] (x y z : X) : (s (b x (R x y z)) (R x y z)) = (b x (K (R x y z) (b x (1:X)))) :=
  (Eq.trans (e1316 x y z) (e1315 x (R x y z)))
theorem e1318 [Identities X] (x y z : X) : (x*(s (b x (R x y z)) (R x y z))) = (K (R x y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1317 x y z)))) (e3 x (K (R x y z) (b x (1:X)))))
theorem e1319 [Identities X] (x y z : X) : ((T x (R y x (b (y*x) x)))*(b x z)) = (b x ((x*(K x y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*z))) (e1171 x y))) (e875 x (R y x (b (y*x) x)) z)))
theorem e1320 [Identities X] (x y z : X) : (b x ((x*(K x y))*z)) = ((x*(K x y))*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e1171 x y))) (e1319 x y z)))
theorem e1321 [Identities X] (x y : X) : ((x*(K x y))*(b x (1:X))) = (b x (x*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e11 (x*(K x y))))) (e1320 x y (1:X))))
theorem e1322 [Identities X] (x y : X) : ((x*(K x y))*(b x (1:X))) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1321 x y))) (e9 x (K x y)))
theorem e1323 [Identities X] (x y : X) : (s (K x y) (b x (1:X))) = (x*(K x y)) :=
  (e19 (x*(K x y)) (b x (1:X)) (K x y) (e1322 x y))
theorem e1324 [Identities X] (x y : X) : (s (x*(s (y*(b x (1:X))) y)) (b y (1:X))) = (y*(K y (s (s y x) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (1:X)))) (e206 y x))) (e1323 y (s (s y x) y)))
theorem e1325 [Identities X] (x y : X) : (s (x*(s (y*(b x (1:X))) y)) (b y (1:X))) = (T y (s y (y*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1324 x y))) (e1168 y x))
theorem e1326 [Identities X] (x y z : X) : (s (x*(s (b x (R x y z)) (R x y z))) (b (R x y z) (1:X))) = (T (R x y z) (s (R x y z) ((R x y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(s j (R x y z))) (b (R x y z) (1:X)))) (e767 x y z))) (e1325 x (R x y z)))
theorem e1327 [Identities X] (x y z : X) : (T (R x y z) (s (R x y z) ((R x y z)*x))) = (s (K (R x y z) (b x (1:X))) (b (R x y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (R x y z) (1:X)))) (e1318 x y z))) (e1326 x y z)))
theorem e1328 [Identities X] (x y z : X) : (T (R x y z) (s (R x y z) ((R x y z)*x))) = ((R x y z)*(K (R x y z) (b x (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1327 x y z))) (e1323 (R x y z) (b x (1:X))))
theorem e1329 [Identities X] (x y z : X) : (T (R x y z) (s (R x y z) (x*(R x y z)))) = ((R x y z)*(K (R x y z) (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (R x y z) (s (R x y z) j))) (e1303 x y z))) (e1328 x y z))
theorem e1330 [Identities X] (x y z : X) : (R (T x (s (R x y z) (x*(R x y z)))) y z) = ((R x y z)*(K (R x y z) (b x (1:X)))) :=
  (Eq.trans (e55 x (s (R x y z) (x*(R x y z))) y z) (e1329 x y z))
theorem e1331 [Identities X] (x y z : X) : ((R x y z)*(K (R x y z) (b x (1:X)))) = (R (b (b x (1:X)) (1:X)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1302 x (R x y z)))) (e1330 x y z)))
theorem e1332 [Identities X] (x y z : X) : (b (R x y z) (R (b (b x (1:X)) (1:X)) y z)) = (K (R x y z) (b x (1:X))) :=
  (e117 (R x y z) (K (R x y z) (b x (1:X))) (R (b (b x (1:X)) (1:X)) y z) (e1331 x y z))
theorem e1333 [Identities X] (x y z : X) : (b (R x y z) (R (T x (b x (1:X))) y z)) = (K (R x y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) (R j y z))) (Eq.symm (e145 x (1:X))))) (e1332 x y z))
theorem e1334 [Identities X] (x y z u : X) : (b (b (R x y z) (R (T x u) y z)) (1:X)) = (b (T (R x y z) u) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (R x y z) j) (1:X))) (Eq.symm (e55 x u y z)))) (e1244 (R x y z) u))
theorem e1335 [Identities X] (x y z u : X) : (b (b (R x y z) (R (T x u) y z)) (1:X)) = (b (R (T x u) y z) (R x y z)) :=
  (Eq.trans (e1334 x y z u) (congrArg (fun j : X => (b j (R x y z))) (Eq.symm (e55 x u y z))))
theorem e1336 [Identities X] (x y z : X) : (b (R (T x (b x (1:X))) y z) (R x y z)) = (b (K (R x y z) (b x (1:X))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e1333 x y z))) (e1335 x y z (b x (1:X)))))
theorem e1337 [Identities X] (x y z : X) : (b (R x y z) (s (R x y z) x)) = (T (s (1:X) x) (R x y z)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) x) (R x y z)) (congrArg (fun j : X => (b (R x y z) j)) (e927 x y z))))
theorem e1338 [Identities X] (x y : X) : (T (b x (s x y)) ((b x (s x y))*y)) = (b x (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (s x y)) ((b x (s x y))*j))) (e97 x y))) (e580 x (s x y)))
theorem e1339 [Identities X] (x y : X) : (T ((b x (s x y))*y) (b x (s x y))) = ((b x (s x y))*y) :=
  (e1 (b x (s x y)) ((b x (s x y))*y) (e1338 x y))
theorem e1340 (x : X) : (b x (K (b x (1:X)) x)) = (T (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (e13 (b x (1:X)) x) (congrArg (fun j : X => (b x j)) (Eq.symm (e27 x)))))
theorem e1341 [Identities X] (x y : X) : ((K (b x (1:X)) y)*x) = (x*(K (b x (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e523 x y))) (e23 x (K (b x (1:X)) y))))
theorem e1342 [Identities X] (x : X) : ((K (b x (1:X)) x)*x) = (s (1:X) (s (1:X) x)) :=
  (Eq.trans (e1341 x x) (e163 x))
theorem e1343 (x y : X) : (s ((K (b x (1:X)) x)*y) (x*y)) = (R (b x (1:X)) x y) :=
  (Eq.symm (Eq.trans (e48 (b x (1:X)) x y) (congrArg (fun j : X => (s (j*y) (x*y))) (Eq.symm (e27 x)))))
theorem e1344 [Identities X] (x : X) : (s (s (1:X) (s (1:X) x)) (x*x)) = (R (b x (1:X)) x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*x))) (e1342 x))) (e1343 x x))
theorem e1345 [Identities X] (x y z : X) : ((x*x)*(L (b (x*x) (s (1:X) (s (1:X) x))) y z)) = ((L (R (b x (1:X)) x x) y z)*(x*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(x*x))) (e1344 x))) (e178 (s (1:X) (s (1:X) x)) (x*x) y z)))
theorem e1346 [Identities X] (x y z : X) : ((x*x)*(L (b (x*x) (s (1:X) (s (1:X) x))) y z)) = (((L (b x (1:X)) y z)*x)*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1345 x y z))) (e169 (b x (1:X)) x x y z))
theorem e1347 [Identities X] (x y z : X) : (x*(x*(L (b x (b x (s (1:X) (s (1:X) x)))) y z))) = (((L (b x (1:X)) y z)*x)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1346 x y z)) (e214 x x (s (1:X) (s (1:X) x)) y z)))
theorem e1348 [Identities X] (x y z : X) : (x*(x*(L (b x (K (b x (1:X)) x)) y z))) = (((L (b x (1:X)) y z)*x)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(x*(L (b x j) y z)))) (e162 x))) (e1347 x y z))
theorem e1349 [Identities X] (x y z : X) : (x*(x*(L (T (b x (1:X)) x) y z))) = (((L (b x (1:X)) y z)*x)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(x*(L j y z)))) (e1340 x))) (e1348 x y z))
theorem e1350 [Identities X] (x y z : X) : (((L (b x (1:X)) y z)*x)*x) = (x*((L (b x (1:X)) y z)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e77 x (b x (1:X)) y z))) (e1349 x y z)))
theorem e1351 [Identities X] (x y z : X) : (T x ((L (b x (1:X)) y z)*x)) = x :=
  (e25 ((L (b x (1:X)) y z)*x) x x (e1350 x y z))
theorem e1352 [Identities X] (x y : X) : (T (b x y) ((b y x)*(b x y))) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) (j*(b x y)))) (e164 x y))) (e1351 (b x y) (b x y) x))
theorem e1353 [Identities X] (x y : X) : (T (b x (s x y)) (y*(b x (s x y)))) = (b x (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (s x y)) (j*(b x (s x y))))) (e97 x y))) (e1352 x (s x y)))
theorem e1354 [Identities X] (x y : X) : (R (b x (s x y)) y (b x (s x y))) = (T (b x (s x y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (b x (s x y)))) (e1353 x y))) (e137 (b x (s x y)) y))
theorem e1355 [Identities X] (x y z u : X) : (b x ((R x y z)*u)) = ((R x y z)*(b x u)) :=
  (e874 (R x y z) x u x ((R x y z)*(b x u)) (e766 x y z (b x u)))
theorem e1356 [Identities X] (x y z : X) : ((R x y z)*(b x (y*z))) = (b x ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e72 x y z))) (e1355 x y z (y*z))))
theorem e1357 [Identities X] (x y : X) : ((R x y x)*(b x (y*x))) = (T (x*y) x) :=
  (Eq.symm (Eq.trans (e13 (x*y) x) (Eq.symm (e1356 x y x))))
theorem e1358 [Identities X] (x y : X) : ((R x y x)*(T y x)) = (T (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y x)*j)) (Eq.symm (e13 y x)))) (e1357 x y))
theorem e1359 [Identities X] (x y : X) : (b (R x y x) (T (x*y) x)) = (T y x) :=
  (e117 (R x y x) (T y x) (T (x*y) x) (e1358 x y))
theorem e1360 [Identities X] (x y : X) : (b (T (b x (s x y)) y) (T ((b x (s x y))*y) (b x (s x y)))) = (T y (b x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((b x (s x y))*y) (b x (s x y))))) (e1354 x y))) (e1359 (b x (s x y)) y))
theorem e1361 [Identities X] (x y : X) : (b (T (b x (s x y)) y) ((b x (s x y))*y)) = (T y (b x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x (s x y)) y) j)) (e1339 x y))) (e1360 x y))
theorem e1362 [Identities X] (x y : X) : (T x (T (b y (s y x)) x)) = (T x (b y (s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1361 y x)) (e417 (b y (s y x)) x)))
theorem e1363 [Identities X] (x y z : X) : (T x (b (R x y z) (s (R x y z) x))) = (T x (T (T (s (1:X) x) (R x y z)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j x))) (e1337 x y z))) (e1362 x (R x y z))))
theorem e1364 [Identities X] (x y z : X) : (T x (b (R x y z) (s (R x y z) x))) = (T x (T (b x (1:X)) (R x y z))) :=
  (Eq.trans (e1363 x y z) (congrArg (fun j : X => (T x j)) (e467 (1:X) x (R x y z))))
theorem e1365 [Identities X] (x y z : X) : (T x (T (s (1:X) x) (R x y z))) = (T x (T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1337 x y z))) (e1364 x y z))
theorem e1366 [Identities X] (x y z : X) : (s (b x (R x y z)) (b x (1:X))) = (R x y z) :=
  (e19 (R x y z) (b x (1:X)) (b x (R x y z)) (e767 x y z))
theorem e1367 [Identities X] (x y z u : X) : ((b x y)*(R (b (b x y) y) z u)) = ((R x z u)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(R j z u))) (e145 x y))) (e56 (b x y) x z u))
theorem e1368 [Identities X] (x y z : X) : ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) = (b x (R x y z)) :=
  (Eq.trans (e1367 x (1:X) y z) (e767 x y z))
theorem e1369 [Identities X] (x y z : X) : (T (b x (1:X)) (b x (R x y z))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e1368 x y z))) (e872 (b x (1:X)) y z))
theorem e1370 [Identities X] (x y z : X) : (T (b x (R x y z)) (b x (1:X))) = (b x (R x y z)) :=
  (e1 (b x (1:X)) (b x (R x y z)) (e1369 x y z))
theorem e1371 [Identities X] (x y z : X) : ((b x (1:X))*(s (T (b x (R x y z)) (b x (1:X))) (b x (1:X)))) = (T ((b x (1:X))*(R x y z)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(s (T j (b x (1:X))) (b x (1:X))))) (e767 x y z))) (e367 (b x (1:X)) (R x y z)))
theorem e1372 [Identities X] (x y z : X) : ((b x (1:X))*(s (b x (R x y z)) (b x (1:X)))) = (T ((b x (1:X))*(R x y z)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(s j (b x (1:X))))) (e1370 x y z))) (e1371 x y z))
theorem e1373 [Identities X] (x y z : X) : (T ((b x (1:X))*(R x y z)) (b x (1:X))) = ((b x (1:X))*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e1366 x y z))) (e1372 x y z)))
theorem e1374 [Identities X] (x y z : X) : (T (b x (1:X)) ((R x y z)*(b x (1:X)))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e1367 x (1:X) y z))) (e872 (b x (1:X)) y z))
theorem e1375 [Identities X] (x y z : X) : (R (b x (1:X)) (R x y z) (b x (1:X))) = (T (b x (1:X)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (R x y z) (b x (1:X)))) (e1374 x y z))) (e137 (b x (1:X)) (R x y z)))
theorem e1376 [Identities X] (x y z : X) : (b (T (b x (1:X)) (R x y z)) (T ((b x (1:X))*(R x y z)) (b x (1:X)))) = (T (R x y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((b x (1:X))*(R x y z)) (b x (1:X))))) (e1375 x y z))) (e1359 (b x (1:X)) (R x y z)))
theorem e1377 [Identities X] (x y z : X) : (b (T (b x (1:X)) (R x y z)) ((b x (1:X))*(R x y z))) = (T (R x y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x (1:X)) (R x y z)) j)) (e1373 x y z))) (e1376 x y z))
theorem e1378 [Identities X] (x y z : X) : (T (R x y z) (T (b x (1:X)) (R x y z))) = (T (R x y z) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1377 x y z)) (e417 (b x (1:X)) (R x y z))))
theorem e1379 [Identities X] (x y z : X) : (R (T x (T (b x (1:X)) (R x y z))) y z) = (T (R x y z) (b x (1:X))) :=
  (Eq.trans (e55 x (T (b x (1:X)) (R x y z)) y z) (e1378 x y z))
theorem e1380 [Identities X] (x y z : X) : (R (T x (T (b x (1:X)) (R x y z))) y z) = (R (T x (b x (1:X))) y z) :=
  (Eq.symm (Eq.trans (e55 x (b x (1:X)) y z) (Eq.symm (e1379 x y z))))
theorem e1381 [Identities X] (x y z : X) : (R (T x (T (s (1:X) x) (R x y z))) y z) = (R (T x (b x (1:X))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (Eq.symm (e1365 x y z)))) (e1380 x y z))
theorem e1382 [Identities X] (x y : X) : (R x (s (x*(T (b x (1:X)) y)) x) x) = (T x (s (x*(T (b x (1:X)) y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s (x*(T (b x (1:X)) y)) x) x)) (e486 x y))) (e652 x (x*(T (b x (1:X)) y))))
theorem e1383 [Identities X] (x y : X) : (T x (s (x*(T (b x (1:X)) y)) x)) = (R x (T (s (1:X) x) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j x)) (e468 x (1:X) y))) (e1382 x y)))
theorem e1384 [Identities X] (x y : X) : (R x (T (s (1:X) x) y) x) = (T x (T (s (1:X) x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e468 x (1:X) y))) (e1383 x y)))
theorem e1385 [Identities X] (x y z u : X) : (R (R x y z) (T (s (1:X) x) u) x) = (R (T x (T (s (1:X) x) u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1384 x u))) (e547 x (T (s (1:X) x) u) x y z)))
theorem e1386 (x y z : X) : (R x (b x y) z) = (s (y*z) ((b x y)*z)) :=
  (Eq.trans (e48 x (b x y) z) (congrArg (fun j : X => (s (j*z) ((b x y)*z))) (e3 x y)))
theorem e1387 (x y z : X) : ((s x y)*z) = x → z = y :=
  fun h1 => (e24 (s x y) z y (Eq.trans h1 (Eq.symm (e17 x y))))
theorem e1388 (x y z : X) : (b (s ((s x y)*y) z) x) = z :=
  (e1387 ((s x y)*y) z (b (s ((s x y)*y) z) x) (Eq.symm (e130 x y (s ((s x y)*y) z))))
theorem e1389 (x y z : X) : (b (R x (b x (s y z)) z) y) = ((b x (s y z))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e1386 x (s y z) z)))) (e1388 y z ((b x (s y z))*z)))
theorem e1390 [Identities X] (x y z : X) : (b (R (R x y z) (T (s (1:X) x) (R x y z)) x) (R x y z)) = ((b (R x y z) (s (R x y z) x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (R x y z) j x) (R x y z))) (e1337 x y z))) (e1389 (R x y z) (R x y z) x))
theorem e1391 [Identities X] (x y z : X) : (b (R (T x (T (s (1:X) x) (R x y z))) y z) (R x y z)) = ((b (R x y z) (s (R x y z) x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (R x y z))) (e1385 x y z (R x y z)))) (e1390 x y z))
theorem e1392 [Identities X] (x y z : X) : (b (R (T x (b x (1:X))) y z) (R x y z)) = ((b (R x y z) (s (R x y z) x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (R x y z))) (e1381 x y z))) (e1391 x y z))
theorem e1393 [Identities X] (x y z : X) : (b (R (T x (b x (1:X))) y z) (R x y z)) = ((T (s (1:X) x) (R x y z))*x) :=
  (Eq.trans (e1392 x y z) (congrArg (fun j : X => (j*x)) (e1337 x y z)))
theorem e1394 [Identities X] (x y z : X) : (b (R (T x (b x (1:X))) y z) (R x y z)) = (x*(T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1393 x y z))) (e100 (1:X) x (R x y z)))
theorem e1395 [Identities X] (x y z : X) : (b (K (R x y z) (b x (1:X))) (1:X)) = (x*(T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (e1336 x y z)) (e1394 x y z))
theorem e1396 [Identities X] (x y z : X) : (x*(T (b x (1:X)) (R x y z))) = (K (b x (1:X)) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1301 x y z)) (e1395 x y z)))
theorem e1397 [Identities X] (x y z u : X) : (s ((s x y)*(R y z u)) (s x y)) = (R (s x (s x y)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s x y)*(R j z u)) (s x y))) (e97 x y))) (e735 (s x y) x z u))
theorem e1398 [Identities X] (x y z u : X) : (b (R x y z) (s ((s u x)*(R x y z)) (s u x))) = (s (R (s u (s u x)) y z) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R x y z))) (e1397 u x y z))) (e1072 (s u x) (R x y z))))
theorem e1399 [Identities X] (x y z u : X) : (s (R (s x (s x y)) z u) (R y z u)) = (b (R y z u) (R (s x (s x y)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R y z u) j)) (e1397 x y z u))) (e1398 y z u x)))
theorem e1400 [Identities X] (x y z : X) : (L (R x y z) (b x (1:X)) x) = (R (s (1:X) (s (1:X) x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e678 x))) (e168 x (b x (1:X)) x y z)))
theorem e1401 [Identities X] (x y z : X) : (x*(y*(T (b y (b x y)) z))) = ((x*(T (b x (1:X)) z))*y) :=
  (Eq.trans (Eq.symm (e357 x y y z)) (e484 x y z))
theorem e1402 [Identities X] (x y : X) : ((x*(T (b x (1:X)) y))*y) = (x*((b y (b x y))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e23 y (b y (b x y))))) (e1401 x y y)))
theorem e1403 [Identities X] (x y : X) : (s (x*((b y (b x y))*y)) y) = (x*(T (b x (1:X)) y)) :=
  (e19 (x*(T (b x (1:X)) y)) y (x*((b y (b x y))*y)) (e1402 x y))
theorem e1404 [Identities X] (x y z : X) : (s (x*((b x (1:X))*(R x y z))) (R x y z)) = (x*(T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(j*(R x y z))) (R x y z))) (e1142 x y z))) (e1403 x (R x y z)))
theorem e1405 [Identities X] (x y z : X) : (s (L (R x y z) (b x (1:X)) x) (R x y z)) = (x*(T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R x y z))) (e246 x (R x y z)))) (e1404 x y z))
theorem e1406 [Identities X] (x y z : X) : (s (R (s (1:X) (s (1:X) x)) y z) (R x y z)) = (x*(T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R x y z))) (e1400 x y z))) (e1405 x y z))
theorem e1407 [Identities X] (x y z : X) : (b (R x y z) (R (s (1:X) (s (1:X) x)) y z)) = (x*(T (b x (1:X)) (R x y z))) :=
  (Eq.trans (Eq.symm (e1399 (1:X) x y z)) (e1406 x y z))
theorem e1408 [Identities X] (x y z : X) : (b (R x y z) (R (s (1:X) (s (1:X) x)) y z)) = (K (b x (1:X)) (R x y z)) :=
  (Eq.trans (e1407 x y z) (e1396 x y z))
theorem e1409 [Identities X] (x y z : X) : ((R x y z)*(K (b x (1:X)) (R x y z))) = (R (s (1:X) (s (1:X) x)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e1408 x y z))) (e3 (R x y z) (R (s (1:X) (s (1:X) x)) y z)))
theorem e1410 [Identities X] (x y z : X) : (R (R x y z) (s (1:X) x) x) = (R (T x (s (1:X) x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e653 x))) (e547 x (s (1:X) x) x y z)))
theorem e1411 [Identities X] (x y z : X) : (R (R x y z) (s (1:X) x) x) = (R (T x (b x (1:X))) y z) :=
  (Eq.trans (e1410 x y z) (congrArg (fun j : X => (R j y z)) (e128 x)))
theorem e1412 (x y z : X) : (b (x*y) ((x*(s y z))*z)) = (a x (s y z) z) :=
  (Eq.symm (Eq.trans (e267 x (s y z) z) (congrArg (fun j : X => (b (x*j) ((x*(s y z))*z))) (e17 y z))))
theorem e1413 (x y : X) : (b x ((x*(s (1:X) y))*y)) = (a x (s (1:X) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(s (1:X) y))*y))) (e11 x))) (e1412 x (1:X) y))
theorem e1414 (x y : X) : (b x (R x (s (1:X) y) y)) = (a x (s (1:X) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e60 x y))) (e1413 x y))
theorem e1415 [Identities X] (x y z : X) : (b (R x y z) (R (T x (b x (1:X))) y z)) = (a (R x y z) (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) j)) (e1411 x y z))) (e1414 (R x y z) x))
theorem e1416 [Identities X] (x y z : X) : (a (R x y z) (s (1:X) x) x) = (K (R x y z) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1333 x y z)) (e1415 x y z)))
theorem e1417 [Identities X] (x y z : X) : (T (s (1:X) x) ((s (1:X) x)*(R x y z))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) x) ((s (1:X) x)*(R j y z)))) (e97 (1:X) x))) (e872 (s (1:X) x) y z))
theorem e1418 [Identities X] (x y : X) : (s (x*(T y (y*x))) x) = (L y x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e619 y x))) (e65 x (L y x y)))
theorem e1419 [Identities X] (x y z : X) : (s ((R x y z)*(s (1:X) x)) (R x y z)) = (L (s (1:X) x) (R x y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*j) (R x y z))) (e1417 x y z))) (e1418 (R x y z) (s (1:X) x)))
theorem e1420 [Identities X] (x y z : X) : (T (s ((R x y z)*(s (1:X) x)) (R x y z)) x) = (s (b x (R x y z)) (R x y z)) :=
  (Eq.trans (e67 (R x y z) (1:X) x) (congrArg (fun j : X => (s j (R x y z))) (e767 x y z)))
theorem e1421 [Identities X] (x y z : X) : (T (L (s (1:X) x) (R x y z) (s (1:X) x)) x) = (s (b x (R x y z)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1419 x y z))) (e1420 x y z))
theorem e1422 [Identities X] (x y z : X) : (L (b x (1:X)) (R x y z) (s (1:X) x)) = (s (b x (R x y z)) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1421 x y z)) (e331 (1:X) x (R x y z) (s (1:X) x))))
theorem e1423 [Identities X] (x y z : X) : (x*(s (b x (R x y z)) (R x y z))) = (a (R x y z) (s (1:X) x) x) :=
  (Eq.trans (e1318 x y z) (Eq.symm (e1416 x y z)))
theorem e1424 [Identities X] (x y z : X) : (x*(L (b x (1:X)) (R x y z) (s (1:X) x))) = (a (R x y z) (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1422 x y z)))) (e1423 x y z))
theorem e1425 [Identities X] (x y z u : X) : (L (b (R x y z) u) (R x y z) (s (1:X) x)) = (b (s (R x y z) x) ((s (1:X) x)*u)) :=
  (Eq.trans (e209 (R x y z) u (s (1:X) x)) (congrArg (fun j : X => (b j ((s (1:X) x)*u))) (e927 x y z)))
theorem e1426 [Identities X] (x y z u : X) : ((s x y)*(L (b (s x y) (1:X)) z u)) = (s (x*(L (b x y) z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(L (b x j) z u)) y)) (e8 y))) (e184 x (1:X) y z u)))
theorem e1427 [Identities X] (x y z u w : X) : (s (((x*y)*z)*(L (b ((x*y)*z) (y*z)) u w)) (y*z)) = ((R x y z)*(L (b (s ((x*y)*z) (y*z)) (1:X)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (s ((x*y)*z) (y*z)) (1:X)) u w))) (Eq.symm (e48 x y z)))) (e1426 ((x*y)*z) (y*z) u w)))
theorem e1428 [Identities X] (x y z u w : X) : (s (((x*y)*z)*(L (b ((x*y)*z) (y*z)) u w)) (y*z)) = ((R x y z)*(L (b (R x y z) (1:X)) u w)) :=
  (Eq.trans (e1427 x y z u w) (congrArg (fun j : X => ((R x y z)*(L (b j (1:X)) u w))) (Eq.symm (e48 x y z))))
theorem e1429 [Identities X] (x y z u w : X) : (s (((x*y)*(L (b (x*y) y) z u))*w) (y*w)) = ((R x y w)*(L (b (R x y w) (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (y*w))) (e188 (x*y) w y z u))) (e1428 x y w z u))
theorem e1430 [Identities X] (x y z u w : X) : (s (((x*(L (b x (1:X)) y z))*u)*w) (u*w)) = ((R x u w)*(L (b (R x u w) (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*w) (u*w))) (e189 x u y z))) (e1429 x u y z w))
theorem e1431 [Identities X] (x y z u w : X) : ((R x y z)*(L (b (R x y z) (1:X)) u w)) = (R (x*(L (b x (1:X)) u w)) y z) :=
  (Eq.symm (Eq.trans (e48 (x*(L (b x (1:X)) u w)) y z) (e1430 x u w y z)))
theorem e1432 [Identities X] (x y z : X) : ((R x y z)*(b (s (R x y z) x) ((s (1:X) x)*(1:X)))) = (R (x*(L (b x (1:X)) (R x y z) (s (1:X) x))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e1425 x y z (1:X)))) (e1431 x y z (R x y z) (s (1:X) x)))
theorem e1433 [Identities X] (x y z : X) : (R (x*(L (b x (1:X)) (R x y z) (s (1:X) x))) y z) = ((R x y z)*(b (s (R x y z) x) (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(b (s (R x y z) x) j))) (e11 (s (1:X) x)))) (e1432 x y z)))
theorem e1434 [Identities X] (x y z : X) : ((R x y z)*(b (s (R x y z) x) (s (1:X) x))) = (R (a (R x y z) (s (1:X) x) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1424 x y z))) (e1433 x y z)))
theorem e1435 [Identities X] (x y z : X) : ((R x y z)*(b (s (R x y z) x) (s (1:X) x))) = (R (K (R x y z) (b x (1:X))) y z) :=
  (Eq.trans (e1434 x y z) (congrArg (fun j : X => (R j y z)) (e1416 x y z)))
theorem e1436 [Identities X] (x y z : X) : (R (s (x*(s (1:X) y)) x) y z) = (s (x*(s z (y*z))) x) :=
  (Eq.trans (e58 x (s (1:X) y) y z) (congrArg (fun j : X => (s (x*j) x)) (e293 y z)))
theorem e1437 (x y z u : X) : ((R x (R y z u) (z*u))*((y*z)*u)) = ((x*(R y z u))*(z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (R y z u) (z*u))*j)) (e72 y z u))) (e72 x (R y z u) (z*u)))
theorem e1438 [Identities X] (x y z u : X) : ((s (x*(s (y*z) ((R u y z)*(y*z)))) x)*((u*y)*z)) = (((s (x*(s (1:X) (R u y z))) x)*(R u y z))*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((u*y)*z))) (e1436 x (R u y z) (y*z)))) (e1437 (s (x*(s (1:X) (R u y z))) x) u y z))
theorem e1439 [Identities X] (x y z u : X) : (((s (x*(s (1:X) (R y z u))) x)*(R y z u))*(z*u)) = ((s (x*(s (z*u) ((y*z)*u))) x)*((y*z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*(s (z*u) j)) x)*((y*z)*u))) (e72 y z u))) (e1438 x z u y)))
theorem e1440 [Identities X] (x y z u : X) : (((s (x*(s (1:X) (R y z u))) x)*(R y z u))*(z*u)) = (((y*z)*u)*(s (x*(b ((y*z)*u) (z*u))) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1439 x y z u))) (e68 x (z*u) ((y*z)*u)))
theorem e1441 [Identities X] (x y z u : X) : (((s (x*(s (1:X) (R y z u))) x)*(R y z u))*(z*u)) = (((y*z)*(s (x*(b (y*z) z)) x))*u) :=
  (Eq.trans (Eq.symm (Eq.symm (e1440 x y z u))) (e75 (y*z) u x z))
theorem e1442 [Identities X] (x y z u : X) : (((R x y z)*(s (u*(b (R x y z) (1:X))) u))*(y*z)) = (((x*y)*(s (u*(b (x*y) y)) u))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e68 u (1:X) (R x y z)))) (e1441 u x y z))
theorem e1443 [Identities X] (x y z u : X) : (((R x y z)*(s (u*(b (R x y z) (1:X))) u))*(y*z)) = (((x*(s (u*(b x (1:X))) u))*y)*z) :=
  (Eq.trans (e1442 x y z u) (congrArg (fun j : X => (j*z)) (e76 x y u)))
theorem e1444 [Identities X] (x y z u : X) : ((R x y z)*(s (u*(b (R x y z) (1:X))) u)) = (R (x*(s (u*(b x (1:X))) u)) y z) :=
  (e16 (R (x*(s (u*(b x (1:X))) u)) y z) (y*z) (((x*(s (u*(b x (1:X))) u))*y)*z) ((R x y z)*(s (u*(b (R x y z) (1:X))) u)) (e72 (x*(s (u*(b x (1:X))) u)) y z) (e1443 x y z u))
theorem e1445 [Identities X] (x y z : X) : (R (x*(s ((R x y z)*(b x (1:X))) (R x y z))) y z) = ((R x y z)*(s (1:X) (R x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(s j (R x y z)))) (e3 (R x y z) (1:X)))) (e1444 x y z (R x y z))))
theorem e1446 [Identities X] (x y z : X) : (R (x*(s ((R x y z)*(b x (1:X))) (R x y z))) y z) = (K (R x y z) (b (R x y z) (1:X))) :=
  (Eq.symm (Eq.trans (e166 (R x y z)) (Eq.symm (e1445 x y z))))
theorem e1447 [Identities X] (x y z : X) : (R (x*(s (b x (R x y z)) (R x y z))) y z) = (K (R x y z) (b (R x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*(s j (R x y z))) y z)) (e767 x y z))) (e1446 x y z))
theorem e1448 [Identities X] (x y z : X) : (R (K (R x y z) (b x (1:X))) y z) = (K (R x y z) (b (R x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1318 x y z))) (e1447 x y z))
theorem e1449 [Identities X] (x y z : X) : ((R x y z)*(b (s (R x y z) x) (s (1:X) x))) = (K (R x y z) (b (R x y z) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1435 x y z))) (e1448 x y z))
theorem e1450 [Identities X] (x y z : X) : (b (s (R x y z) x) (s (1:X) x)) = (s (1:X) (R x y z)) :=
  (e2 (R x y z) (s (1:X) (R x y z)) (K (R x y z) (b (R x y z) (1:X))) (b (s (R x y z) x) (s (1:X) x)) (Eq.symm (e166 (R x y z))) (e1449 x y z))
theorem e1451 [Identities X] (x y z u : X) : ((R (s x (s x y)) z u)*(s x y)) = ((s x y)*(R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(R j z u))) (e126 x y))) (e56 (s x y) (s x (s x y)) z u)))
theorem e1452 [Identities X] (x y z : X) : ((R (s (1:X) (s (1:X) x)) y z)*(s (1:X) x)) = (s (R x y z) x) :=
  (Eq.trans (e1451 (1:X) x y z) (e927 x y z))
theorem e1453 [Identities X] (x y z : X) : ((s (1:X) x)*(R (b (s (1:X) x) (1:X)) y z)) = (s (R x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1452 x y z)) (e546 (1:X) (s (1:X) x) y z)))
theorem e1454 [Identities X] (x y z : X) : ((K x (b x (1:X)))*y) = (z*(K x (b x (1:X)))) → z = y :=
  fun h1 => (e447 (K x (b x (1:X))) y z (Eq.trans (congrArg (fun j : X => ((K x (b x (1:X)))*j)) (e577 y x)) h1))
theorem e1455 [Identities X] (x y z : X) : ((K x (b x (1:X)))*y) = z → (z*(K (b x (1:X)) x)) = y :=
  fun h1 => (e1454 x y (z*(K (b x (1:X)) x)) (Eq.trans h1 (Eq.symm (e865 z x))))
theorem e1456 [Identities X] (x y z u : X) : ((s x (s x y))*z) = (y*((s x (s x y))*u)) → (y*u) = z :=
  fun h1 => (e24 (s x (s x y)) (y*u) z (Eq.trans (e159 x y u) (Eq.symm h1)))
theorem e1457 [Identities X] (x : X) : ((K x (b x (1:X)))*x) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e125 x))) (e17 (T x (b x (1:X))) x))
theorem e1458 [Identities X] (x y z : X) : ((T x (b x (1:X)))*y) = ((K x (b x (1:X)))*(x*z)) → (L z x (K x (b x (1:X)))) = y :=
  fun h1 => (e230 (K x (b x (1:X))) x y z (Eq.trans (congrArg (fun j : X => (j*y)) (e1457 x)) h1))
theorem e1459 [Identities X] (x y : X) : (L x y (K y (b y (1:X)))) = x :=
  (e1458 y x x (Eq.symm (e942 y x)))
theorem e1460 [Identities X] (x y z : X) : ((T x (b x (1:X)))*y) = (x*((K x (b x (1:X)))*z)) → (L z (K x (b x (1:X))) x) = y :=
  fun h1 => (e230 x (K x (b x (1:X))) y z (Eq.trans (congrArg (fun j : X => (j*y)) (e574 x)) h1))
theorem e1461 [Identities X] (x y : X) : ((K x (b x (1:X)))*(x*y)) = (x*((K x (b x (1:X)))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K x (b x (1:X)))*j))) (e9 x y))) (e649 x (x*y))))
theorem e1462 [Identities X] (x y : X) : ((T x (b x (1:X)))*(L y x (K x (b x (1:X))))) = ((K x (b x (1:X)))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y x (K x (b x (1:X)))))) (e1457 x))) (e37 (K x (b x (1:X))) x y))
theorem e1463 [Identities X] (x y : X) : ((T x (b x (1:X)))*(L y x (K x (b x (1:X))))) = (x*((K x (b x (1:X)))*y)) :=
  (Eq.trans (e1462 x y) (e1461 x y))
theorem e1464 [Identities X] (x y : X) : (L x (K y (b y (1:X))) y) = (L x y (K y (b y (1:X)))) :=
  (e1460 y (L x y (K y (b y (1:X)))) x (e1463 y x))
theorem e1465 [Identities X] (x y : X) : (L x (s (1:X) y) (K (s (1:X) y) (b (s (1:X) y) (1:X)))) = (L x (K (b y (1:X)) y) (s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (s (1:X) y))) (e149 y))) (e1464 x (s (1:X) y))))
theorem e1466 [Identities X] (x y : X) : (L x (s (1:X) (s (1:X) y)) (K (s (1:X) (s (1:X) y)) (b (s (1:X) (s (1:X) y)) (1:X)))) = (L x (K y (b y (1:X))) (s (1:X) (s (1:X) y))) :=
  (Eq.trans (e1465 x (s (1:X) y)) (congrArg (fun j : X => (L x j (s (1:X) (s (1:X) y)))) (e730 (1:X) y)))
theorem e1467 [Identities X] (x y : X) : (L x (K y (b y (1:X))) (s (1:X) (s (1:X) y))) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e1459 x (s (1:X) (s (1:X) y)))) (e1466 x y)))
theorem e1468 [Identities X] (x y : X) : (x*(L y (K x (b x (1:X))) (s (1:X) (s (1:X) x)))) = ((s (1:X) (s (1:X) x))*((K x (b x (1:X)))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y (K x (b x (1:X))) (s (1:X) (s (1:X) x))))) (e838 x))) (e37 (s (1:X) (s (1:X) x)) (K x (b x (1:X))) y))
theorem e1469 [Identities X] (x y : X) : ((s (1:X) (s (1:X) x))*((K x (b x (1:X)))*y)) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1467 y x))) (e1468 x y)))
theorem e1470 [Identities X] (x y : X) : ((K x (b x (1:X)))*((s (1:X) (s (1:X) x))*y)) = (x*y) :=
  (Eq.symm (e1456 (1:X) x ((K x (b x (1:X)))*((s (1:X) (s (1:X) x))*y)) y (e1469 x ((s (1:X) (s (1:X) x))*y))))
theorem e1471 [Identities X] (x y : X) : ((x*y)*(K (b x (1:X)) x)) = ((s (1:X) (s (1:X) x))*y) :=
  (e1455 x ((s (1:X) (s (1:X) x))*y) (x*y) (e1470 x y))
theorem e1472 [Identities X] (x y : X) : ((s (1:X) (s (1:X) x))*(b x y)) = (y*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (e3 x y))) (e1471 x (b x y))))
theorem e1473 [Identities X] (x y : X) : ((R x (s (1:X) (s (1:X) y)) (K y (b y (1:X))))*y) = ((x*(s (1:X) (s (1:X) y)))*(K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (s (1:X) (s (1:X) y)) (K y (b y (1:X))))*j)) (e838 y))) (e72 x (s (1:X) (s (1:X) y)) (K y (b y (1:X)))))
theorem e1474 [Identities X] (x y : X) : ((x*(s (1:X) (s (1:X) y)))*(K y (b y (1:X)))) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e834 x y))) (e1473 x y)))
theorem e1475 [Identities X] (x y : X) : ((x*y)*(K (b y (1:X)) y)) = (x*(s (1:X) (s (1:X) y))) :=
  (e16 (x*(s (1:X) (s (1:X) y))) (K y (b y (1:X))) (x*y) ((x*y)*(K (b y (1:X)) y)) (e1474 x y) (e865 (x*y) y))
theorem e1476 [Identities X] (x y : X) : ((s (1:X) (s (1:X) x))*(b x (y*x))) = (y*(s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1472 x (y*x)))) (e1475 y x))
theorem e1477 [Identities X] (x y : X) : ((s (1:X) (s (1:X) x))*(T y x)) = (y*(s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s (1:X) x))*j)) (Eq.symm (e13 y x)))) (e1476 x y))
theorem e1478 [Identities X] (x y : X) : (T x (s (1:X) (s (1:X) y))) = (T x y) :=
  (Eq.symm (e448 (s (1:X) (s (1:X) y)) x y (T x (s (1:X) (s (1:X) y))) (e1477 y (T x (s (1:X) (s (1:X) y))))))
theorem e1479 [Identities X] (x y : X) : (T x (b (b y (1:X)) (1:X))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e815 (1:X) (1:X) y))) (e1478 x (b (b y (1:X)) (1:X)))))
theorem e1480 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(T y x)) = (y*(b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e1479 y x))) (e23 (b (b x (1:X)) (1:X)) y))
theorem e1481 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(T y x)) = (y*(T x (b x (1:X)))) :=
  (Eq.trans (e1480 x y) (congrArg (fun j : X => (y*j)) (Eq.symm (e145 x (1:X)))))
theorem e1482 [Identities X] (x y : X) : ((T x (b x (1:X)))*(T y x)) = (y*(T x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y x))) (Eq.symm (e145 x (1:X))))) (e1481 x y))
theorem e1483 [Identities X] (x y z u : X) : (T (T (b x (1:X)) y) (b x (R x z u))) = (T (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1369 x z u))) (e63 (b x (1:X)) (b x (R x z u)) y)))
theorem e1484 [Identities X] (x : X) : (b (T x (b x (1:X))) x) = (x*(T (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (e23 x (b x (1:X))) (Eq.symm (e975 x))))
theorem e1485 [Identities X] (x : X) : (b (T x (b x (1:X))) (1:X)) = (T (b x (1:X)) x) :=
  (Eq.symm (e2 x (b (T x (b x (1:X))) (1:X)) (b (T x (b x (1:X))) x) (T (b x (1:X)) x) (e375 x (b x (1:X))) (Eq.symm (e1484 x))))
theorem e1486 [Identities X] (x y z u : X) : (s ((R x y z)*u) (R (T x u) y z)) = u :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*u) j)) (Eq.symm (e55 x u y z)))) (e450 (R x y z) u))
theorem e1487 [Identities X] (x y z : X) : (s (b x (R x y z)) (R (T x (b x (1:X))) y z)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R (T x (b x (1:X))) y z))) (e767 x y z))) (e1486 x y z (b x (1:X))))
theorem e1488 [Identities X] (x y z u : X) : (K (b x (s x (R y z u))) x) = (s (((y*z)*u)*(T (b ((y*z)*u) (z*u)) x)) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (s x j)) x)) (Eq.symm (e48 y z u)))) (e757 x ((y*z)*u) (z*u)))
theorem e1489 [Identities X] (x y z u : X) : (K (b x (s x (R y z u))) x) = (s (((y*z)*(T (b (y*z) z) x))*u) (z*u)) :=
  (Eq.trans (e1488 x y z u) (congrArg (fun j : X => (s j (z*u))) (e391 (y*z) u z x)))
theorem e1490 [Identities X] (x y z u : X) : (K (b x (s x (R y z u))) x) = (s (((y*(T (b y (1:X)) x))*z)*u) (z*u)) :=
  (Eq.trans (e1489 x y z u) (congrArg (fun j : X => (s (j*u) (z*u))) (e484 y z x)))
theorem e1491 [Identities X] (x y z u : X) : (R (x*(T (b x (1:X)) y)) z u) = (K (b y (s y (R x z u))) y) :=
  (Eq.trans (e48 (x*(T (b x (1:X)) y)) z u) (Eq.symm (e1490 y x z u)))
theorem e1492 [Identities X] (x y z : X) : (R ((T x (b x (1:X)))*(T (b (T x (b x (1:X))) (1:X)) (b x (R x y z)))) y z) = (K (b (b x (R x y z)) (b x (1:X))) (b x (R x y z))) :=
  (Eq.trans (e1491 (T x (b x (1:X))) (b x (R x y z)) y z) (congrArg (fun j : X => (K (b (b x (R x y z)) j) (b x (R x y z)))) (e1487 x y z)))
theorem e1493 [Identities X] (x y z : X) : (R ((T x (b x (1:X)))*(T (T (b x (1:X)) x) (b x (R x y z)))) y z) = (K (b (b x (R x y z)) (b x (1:X))) (b x (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R ((T x (b x (1:X)))*(T j (b x (R x y z)))) y z)) (e1485 x))) (e1492 x y z))
theorem e1494 [Identities X] (x y z : X) : (K (b (b x (R x y z)) (b x (1:X))) (b x (R x y z))) = (R ((T x (b x (1:X)))*(T (b x (1:X)) x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R ((T x (b x (1:X)))*j) y z)) (e1483 x x y z))) (e1493 x y z)))
theorem e1495 [Identities X] (x y z : X) : (K (b (b x (R x y z)) (b x (1:X))) (b x (R x y z))) = (R ((b x (1:X))*(T x (b x (1:X)))) y z) :=
  (Eq.trans (e1494 x y z) (congrArg (fun j : X => (R j y z)) (e1482 x (b x (1:X)))))
theorem e1496 [Identities X] (x y z : X) : (K (b (b x (R x y z)) (b x (1:X))) (b x (R x y z))) = (R (1:X) y z) :=
  (Eq.trans (e1495 x y z) (congrArg (fun j : X => (R j y z)) (e1157 x (1:X))))
theorem e1497 (x y : X) : (s (x*y) (x*y)) = (R (1:X) x y) :=
  (Eq.symm (Eq.trans (e48 (1:X) x y) (congrArg (fun j : X => (s (j*y) (x*y))) (e8 x))))
theorem e1498 (x y : X) : (R (1:X) x y) = (1:X) :=
  (Eq.trans (Eq.symm (e1497 x y)) (e299 (x*y)))
theorem e1499 [Identities X] (x y z : X) : (K (b (b x (R x y z)) (b x (1:X))) (b x (R x y z))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e1496 x y z))) (e1498 y z))
theorem e1500 [Identities X] (x y z : X) : ((b (b x (R x y z)) (b x (1:X)))*(b x (R x y z))) = ((b x (1:X))*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e1499 x y z))) (e7 (b x (1:X)) (b x (R x y z)))))
theorem e1501 [Identities X] (x y z : X) : (s (b x (1:X)) (b x (R x y z))) = (b (b x (R x y z)) (b x (1:X))) :=
  (Eq.symm (e16 (s (b x (1:X)) (b x (R x y z))) (b x (R x y z)) ((b x (1:X))*(1:X)) (b (b x (R x y z)) (b x (1:X))) (e129 (b x (1:X)) (b x (R x y z))) (e1500 x y z)))
theorem e1502 [Identities X] (x y z u : X) : ((R x y z)*(T (b (R x y z) (1:X)) u)) = (R (x*(T (b x (1:X)) u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e1491 x u y z))) (e122 u (R x y z))))
theorem e1503 [Identities X] (x y z : X) : (R (x*(T (b x (1:X)) (R x y z))) y z) = ((b (R x y z) (1:X))*(R x y z)) :=
  (Eq.trans (Eq.symm (e1502 x y z (R x y z))) (e23 (R x y z) (b (R x y z) (1:X))))
theorem e1504 [Identities X] (x y z u w : X) : (R (R (s x (s y z)) u w) (s y z) z) = (R (s (x*z) y) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e179 x y z))) (e547 (s x (s y z)) (s y z) z u w)))
theorem e1505 [Identities X] (x y z u w : X) : (((R (s x (s y z)) u w)*(s y z))*z) = ((R (s (x*z) y) u w)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e1504 x y z u w))) (e751 (R (s x (s y z)) u w) y z)))
theorem e1506 [Identities X] (x y z u : X) : (((R (s (1:X) (s x y)) z u)*(s x y))*y) = ((R (s y x) z u)*x) :=
  (Eq.trans (e1505 (1:X) x y z u) (congrArg (fun j : X => ((R (s j x) z u)*x)) (e8 y)))
theorem e1507 [Identities X] (x y z u : X) : (((R (s (1:X) (s x y)) z u)*(s x y))*y) = (x*(R (b x y) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1506 x y z u))) (e546 y x z u))
theorem e1508 [Identities X] (x y z u : X) : (((s x y)*(R (b (s x y) (1:X)) z u))*y) = (x*(R (b x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e546 (1:X) (s x y) z u))) (e1507 x y z u))
theorem e1509 [Identities X] (x y z u : X) : ((s x y)*(R (b (s x y) (1:X)) z u)) = (s (x*(R (b x y) z u)) y) :=
  (Eq.symm (e19 ((s x y)*(R (b (s x y) (1:X)) z u)) y (x*(R (b x y) z u)) (e1508 x y z u)))
theorem e1510 [Identities X] (x y z u w : X) : (s (((x*y)*z)*(R (b ((x*y)*z) (y*z)) u w)) (y*z)) = ((R x y z)*(R (b (s ((x*y)*z) (y*z)) (1:X)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (s ((x*y)*z) (y*z)) (1:X)) u w))) (Eq.symm (e48 x y z)))) (e1509 ((x*y)*z) (y*z) u w)))
theorem e1511 [Identities X] (x y z u w : X) : (s (((x*y)*z)*(R (b ((x*y)*z) (y*z)) u w)) (y*z)) = ((R x y z)*(R (b (R x y z) (1:X)) u w)) :=
  (Eq.trans (e1510 x y z u w) (congrArg (fun j : X => ((R x y z)*(R (b j (1:X)) u w))) (Eq.symm (e48 x y z))))
theorem e1512 [Identities X] (x y z u w : X) : (s (((x*y)*(R (b (x*y) y) z u))*w) (y*w)) = ((R x y w)*(R (b (R x y w) (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (y*w))) (e924 (x*y) w y z u))) (e1511 x y w z u))
theorem e1513 [Identities X] (x y z u w : X) : (s (((x*(R (b x (1:X)) y z))*u)*w) (u*w)) = ((R x u w)*(R (b (R x u w) (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*w) (u*w))) (e551 x u y z))) (e1512 x u y z w))
theorem e1514 [Identities X] (x y z u w : X) : ((R x y z)*(R (b (R x y z) (1:X)) u w)) = (R (x*(R (b x (1:X)) u w)) y z) :=
  (Eq.symm (Eq.trans (e48 (x*(R (b x (1:X)) u w)) y z) (e1513 x u w y z)))
theorem e1515 [Identities X] (x y z : X) : ((R x y z)*(R (b (R x y z) (1:X)) (R x y z) (b x (1:X)))) = ((s (b x (1:X)) (b x (R x y z)))*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x (1:X)) j)*(R x y z))) (e767 x y z))) (e295 (b x (1:X)) (R x y z))))
theorem e1516 [Identities X] (x y z : X) : (R (x*(R (b x (1:X)) (R x y z) (b x (1:X)))) y z) = ((s (b x (1:X)) (b x (R x y z)))*(R x y z)) :=
  (Eq.trans (Eq.symm (e1514 x y z (R x y z) (b x (1:X)))) (e1515 x y z))
theorem e1517 [Identities X] (x y z : X) : ((s (b x (1:X)) (b x (R x y z)))*(R x y z)) = (R (x*(T (b x (1:X)) (R x y z))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*j) y z)) (e1375 x y z))) (e1516 x y z)))
theorem e1518 [Identities X] (x y z : X) : (s (b x (1:X)) (b x (R x y z))) = (b (R x y z) (1:X)) :=
  (e16 (b (R x y z) (1:X)) (R x y z) (R (x*(T (b x (1:X)) (R x y z))) y z) (s (b x (1:X)) (b x (R x y z))) (Eq.symm (e1503 x y z)) (e1517 x y z))
theorem e1519 [Identities X] (x y z : X) : (b (b x (R x y z)) (b x (1:X))) = (b (R x y z) (1:X)) :=
  (Eq.trans (Eq.symm (e1501 x y z)) (e1518 x y z))
theorem e1520 [Identities X] (x y z : X) : (b (b (s (1:X) x) (R (s (1:X) x) y z)) x) = (b (R (s (1:X) x) y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s (1:X) x) (R (s (1:X) x) y z)) j)) (e97 (1:X) x))) (e1519 (s (1:X) x) y z))
theorem e1521 [Identities X] (x y z : X) : (b (x*(R (b x (1:X)) y z)) x) = (b (R (s (1:X) x) y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e769 x y z))) (e1520 x y z))
theorem e1522 [Identities X] (x y z : X) : (b (R (s (1:X) (s (1:X) x)) y z) (1:X)) = (b (s (R x y z) x) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (1:X) x))) (e1453 x y z))) (e1521 (s (1:X) x) y z)))
theorem e1523 [Identities X] (x y z : X) : (b (R (s (1:X) (s (1:X) x)) y z) (1:X)) = (s (1:X) (R x y z)) :=
  (Eq.trans (e1522 x y z) (e1450 x y z))
theorem e1524 [Identities X] (x y z : X) : (R (s (1:X) (s (1:X) x)) y z) = (s (1:X) (s (1:X) (R x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e1523 x y z))) (e165 (1:X) (R (s (1:X) (s (1:X) x)) y z))))
theorem e1525 [Identities X] (x y z : X) : ((R x y z)*(K (b x (1:X)) (R x y z))) = (s (1:X) (s (1:X) (R x y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1409 x y z))) (e1524 x y z))
theorem e1526 [Identities X] (x y z : X) : (K (b (R x y z) (1:X)) (R x y z)) = (K (b x (1:X)) (R x y z)) :=
  (Eq.symm (e2 (R x y z) (K (b (R x y z) (1:X)) (R x y z)) (s (1:X) (s (1:X) (R x y z))) (K (b x (1:X)) (R x y z)) (e163 (R x y z)) (e1525 x y z)))
theorem e1527 [Identities X] (x y z : X) : ((b (R x y z) (1:X))*(R x y z)) = (K (b x (1:X)) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1526 x y z)) (e27 (R x y z))))
theorem e1528 (x y : X) : (b ((b x y)*x) y) = (K x (b x y)) :=
  (Eq.symm (Eq.trans (e5 x (b x y)) (congrArg (fun j : X => (b ((b x y)*x) j)) (e3 x y))))
theorem e1529 (x : X) : (b (K (b x (1:X)) x) (1:X)) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e27 x)))) (e1528 x (1:X)))
theorem e1530 [Identities X] (x y : X) : (K (b (x*y) x) (b (b (x*y) x) (1:X))) = (b (L (K y (b y (1:X))) y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e705 y x)))) (e1529 (b (x*y) x))))
theorem e1531 [Identities X] (x y : X) : (K (b (x*y) x) (b (b (x*y) x) (1:X))) = (K (b (x*y) x) y) :=
  (Eq.trans (e818 (x*y) x) (congrArg (fun j : X => (K (b (x*y) x) j)) (e9 x y)))
theorem e1532 [Identities X] (x y : X) : (K (b (x*y) x) y) = (b (L (K y (b y (1:X))) y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1530 x y)) (e1531 x y)))
theorem e1533 [Identities X] (x y : X) : (b (K x (b (y*x) y)) (1:X)) = (K (b (y*x) y) x) :=
  (Eq.symm (Eq.trans (e1532 y x) (congrArg (fun j : X => (b j (1:X))) (e706 x y))))
theorem e1534 [Identities X] (x y : X) : (b (K x (b (y*x) y)) (1:X)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e694 x y)))) (e1087 x))
theorem e1535 [Identities X] (x y : X) : (K (b (x*y) x) y) = (K (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (e1533 y x)) (e1534 y x))
theorem e1536 [Identities X] (x y : X) : (K (b (T x y) (1:X)) (T x y)) = (K (b (x*y) y) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j y) (T x y))) (e23 y x))) (e1535 y (T x y))))
theorem e1537 [Identities X] (x y : X) : (K (b (x*y) y) (b y (x*y))) = (K (b (T x y) (1:X)) (T x y)) :=
  (Eq.symm (Eq.trans (e1536 x y) (congrArg (fun j : X => (K (b (x*y) y) j)) (e13 x y))))
theorem e1538 [Identities X] (x y : X) : (K (b (x*y) y) (b y (x*y))) = (K (b x (1:X)) x) :=
  (Eq.trans (e1537 x y) (e1121 x y))
theorem e1539 [Identities X] (x y : X) : (x*(T (b x y) (b y x))) = (y*(K (b (b y x) (1:X)) (b y x))) :=
  (Eq.trans (e255 x y (b y x)) (congrArg (fun j : X => (y*(K (b (b y x) j) (b y x)))) (e299 (b y x))))
theorem e1540 [Identities X] (x y : X) : (x*(K (b (b x y) (1:X)) (b x y))) = (y*(b (b (b y x) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e852 y x))) (e1539 y x)))
theorem e1541 [Identities X] (x y : X) : (x*(K (b y x) (b x y))) = (y*(b (b (b y x) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e345 x y))) (e1540 x y))
theorem e1542 [Identities X] (x y : X) : ((x*y)*(b (b (b (x*y) y) (1:X)) (1:X))) = (y*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1538 x y))) (e1541 y (x*y))))
theorem e1543 [Identities X] (x y z : X) : (s (1:X) (s (1:X) (R (b x (1:X)) y z))) = (R (s (1:X) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s (1:X) j) y z)) (e165 (1:X) x))) (e1524 (b x (1:X)) y z)))
theorem e1544 (x y z : X) : (b (b (s x (s y z)) x) y) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e97 x (s y z))))) (e97 y z))
theorem e1545 [Identities X] (x y z : X) : (b (b (R (s (1:X) x) y z) (1:X)) (1:X)) = (R (b x (1:X)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e1543 x y z))) (e1544 (1:X) (1:X) (R (b x (1:X)) y z)))
theorem e1546 [Identities X] (x y : X) : (R (b x (1:X)) x y) = (b (b (s y (x*y)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e293 x y))) (e1545 x x y)))
theorem e1547 [Identities X] (x y z : X) : ((b (b (s (x*y) ((R z x y)*(x*y))) (1:X)) (1:X))*((z*x)*y)) = (((b (R z x y) (1:X))*(R z x y))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((z*x)*y))) (e1546 (R z x y) (x*y)))) (e1437 (b (R z x y) (1:X)) z x y))
theorem e1548 [Identities X] (x y z : X) : ((b (b (s (x*y) ((z*x)*y)) (1:X)) (1:X))*((z*x)*y)) = (((b (R z x y) (1:X))*(R z x y))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b (s (x*y) j) (1:X)) (1:X))*((z*x)*y))) (e72 z x y))) (e1547 x y z))
theorem e1549 [Identities X] (x y : X) : ((b (b (s x y) (1:X)) (1:X))*y) = (y*(b (b (b y x) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(b (b j (1:X)) (1:X)))) (e43 x y))) (e564 y (s x y))))
theorem e1550 [Identities X] (x y z : X) : (((x*y)*z)*(b (b (b ((x*y)*z) (y*z)) (1:X)) (1:X))) = (((b (R x y z) (1:X))*(R x y z))*(y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1548 y z x)) (e1549 (y*z) ((x*y)*z))))
theorem e1551 [Identities X] (x y z : X) : (s (1:X) (R (b (b x (1:X)) (1:X)) y z)) = (b (R x y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j y z) (1:X))) (e815 (1:X) (1:X) x))) (e1523 (b (b x (1:X)) (1:X)) y z)))
theorem e1552 [Identities X] (x y z : X) : (R (b (b x (1:X)) (1:X)) y z) = (b (b (R x y z) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e1551 x y z))) (e97 (1:X) (R (b (b x (1:X)) (1:X)) y z))))
theorem e1553 [Identities X] (x y z : X) : ((b (b (R (s x y) y z) (1:X)) (1:X))*(y*z)) = ((y*z)*(b (b (b (y*z) (x*z)) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*z)*(b (b j (1:X)) (1:X)))) (e897 x y z))) (e564 (y*z) (R (s x y) y z))))
theorem e1554 [Identities X] (x y z : X) : ((R (b (b (s x y) (1:X)) (1:X)) y z)*(y*z)) = ((y*z)*(b (b (b (y*z) (x*z)) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e1552 (s x y) y z)))) (e1553 x y z))
theorem e1555 [Identities X] (x y z : X) : ((x*y)*(b (b (b (x*y) (z*y)) (1:X)) (1:X))) = (((b (b (s z x) (1:X)) (1:X))*x)*y) :=
  (Eq.trans (Eq.symm (e1554 z x y)) (e72 (b (b (s z x) (1:X)) (1:X)) x y))
theorem e1556 [Identities X] (x y z : X) : ((x*y)*(b (b (b (x*y) (z*y)) (1:X)) (1:X))) = ((x*(b (b (b x z) (1:X)) (1:X)))*y) :=
  (Eq.trans (e1555 x y z) (congrArg (fun j : X => (j*y)) (e1549 z x)))
theorem e1557 [Identities X] (x y z : X) : (((b (R x y z) (1:X))*(R x y z))*(y*z)) = (((x*y)*(b (b (b (x*y) y) (1:X)) (1:X)))*z) :=
  (Eq.trans (Eq.symm (e1550 x y z)) (e1556 (x*y) z y))
theorem e1558 [Identities X] (x y z : X) : (((b (R x y z) (1:X))*(R x y z))*(y*z)) = ((y*(K (b x (1:X)) x))*z) :=
  (Eq.trans (e1557 x y z) (congrArg (fun j : X => (j*z)) (e1542 x y)))
theorem e1559 [Identities X] (x y z : X) : ((K (b x (1:X)) (R x y z))*(y*z)) = ((y*(K (b x (1:X)) x))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e1527 x y z))) (e1558 x y z))
theorem e1560 [Identities X] (x y z : X) : ((K x (R (b x (1:X)) y z))*(y*z)) = ((y*(K (b (b x (1:X)) (1:X)) (b x (1:X))))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e1141 x (R (b x (1:X)) y z)))) (e1559 (b x (1:X)) y z))
theorem e1561 [Identities X] (x y z : X) : ((K x (R (b x (1:X)) y z))*(y*z)) = ((y*(K x (b x (1:X))))*z) :=
  (Eq.trans (e1560 x y z) (congrArg (fun j : X => ((y*j)*z)) (e568 x)))
theorem e1562 [Identities X] (x y z : X) : (R (x*(T (b x (1:X)) (R x y z))) y z) = (K (b (R x y z) (1:X)) (R x y z)) :=
  (Eq.trans (e1491 x (R x y z) y z) (congrArg (fun j : X => (K (b (R x y z) j) (R x y z))) (e299 (R x y z))))
theorem e1563 [Identities X] (x y z : X) : (R (K (b x (1:X)) (R x y z)) y z) = (K (b (R x y z) (1:X)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1396 x y z))) (e1562 x y z))
theorem e1564 [Identities X] (x y z : X) : (K (b (R (b x (1:X)) y z) (1:X)) (R (b x (1:X)) y z)) = (R (K x (R (b x (1:X)) y z)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1141 x (R (b x (1:X)) y z)))) (e1563 (b x (1:X)) y z)))
theorem e1565 [Identities X] (x y z : X) : (R (K x (R (b x (1:X)) y z)) y z) = (K (b (b x (1:X)) (1:X)) (R (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (e1564 x y z)) (e1526 (b x (1:X)) y z))
theorem e1566 [Identities X] (x y z : X) : (R (K x (R (b x (1:X)) y z)) y z) = (K x (R (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1565 x y z))) (e1141 x (R (b x (1:X)) y z)))
theorem e1567 [Identities X] (x y z : X) : (((K x (R (b x (1:X)) y z))*y)*z) = ((K x (R (b x (1:X)) y z))*(y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e1566 x y z))) (e72 (K x (R (b x (1:X)) y z)) y z)))
theorem e1568 [Identities X] (x y z : X) : ((K x (R (b x (1:X)) y z))*y) = (y*(K x (b x (1:X)))) :=
  (e16 (y*(K x (b x (1:X)))) z ((K x (R (b x (1:X)) y z))*(y*z)) ((K x (R (b x (1:X)) y z))*y) (Eq.symm (e1561 x y z)) (e1567 x y z))
theorem e1569 [Identities X] (x y z : X) : (K x (R (b x (1:X)) y z)) = (K x (b x (1:X))) :=
  (e16 (K x (b x (1:X))) y (y*(K x (b x (1:X)))) (K x (R (b x (1:X)) y z)) (e944 x y) (e1568 x y z))
theorem e1570 [Identities X] (x y z : X) : (L x y (K z (R (b z (1:X)) y x))) = x :=
  (e230 (K z (R (b z (1:X)) y x)) y x x (e1567 z y x))
theorem e1571 [Identities X] (x y z : X) : (L x y (K z (b z (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e1569 z y x))) (e1570 x y z))
theorem e1572 [Identities X] (x y z : X) : (L x y (K (b z (1:X)) z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e374 z))) (e1571 x y (b z (1:X))))
theorem e1573 [Identities X] (x y z : X) : (((K (b x (1:X)) x)*y)*z) = ((K (b x (1:X)) x)*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K (b x (1:X)) x)*y)*j)) (e1572 z y x))) (e37 (K (b x (1:X)) x) y z))
theorem e1574 [Identities X] (x y z u : X) : (s (((K (b x (1:X)) x)*(y*z))*u) (z*u)) = (R ((K (b x (1:X)) x)*y) z u) :=
  (Eq.symm (Eq.trans (e48 ((K (b x (1:X)) x)*y) z u) (congrArg (fun j : X => (s (j*u) (z*u))) (e1573 x y z))))
theorem e1575 [Identities X] (x y z u : X) : (s ((K (b x (1:X)) x)*((y*z)*u)) (z*u)) = (R ((K (b x (1:X)) x)*y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*u))) (e1573 x (y*z) u))) (e1574 x y z u))
theorem e1576 (x y z : X) : (s (x*(y*z)) (L z y x)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*z)) j)) (Eq.symm (e30 z y x)))) (e165 (x*(y*z)) (x*y)))
theorem e1577 (x y z : X) : (s (x*y) (L z (s y z) x)) = (x*(s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (L z (s y z) x))) (e17 y z))) (e1576 x (s y z) z))
theorem e1578 [Identities X] (x y z : X) : (s ((K (b x (1:X)) x)*y) z) = ((K (b x (1:X)) x)*(s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K (b x (1:X)) x)*y) j)) (e1572 z (s y z) x))) (e1577 (K (b x (1:X)) x) y z))
theorem e1579 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(s ((y*z)*u) (z*u))) = (R ((K (b x (1:X)) x)*y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e1575 x y z u)) (e1578 x ((y*z)*u) (z*u))))
theorem e1580 [Identities X] (x y z u : X) : (R ((K (b x (1:X)) x)*y) z u) = ((K (b x (1:X)) x)*(R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (Eq.symm (e48 y z u)))) (e1579 x y z u)))
theorem e1581 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*y) = (z*(K (b x (1:X)) x)) → y = z :=
  fun h1 => (e24 (K (b x (1:X)) x) y z (Eq.trans h1 (Eq.symm (e579 x z))))
theorem e1582 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*y) = (z*x) → (z*(T x (b x (1:X)))) = y :=
  fun h1 => (Eq.symm (e1581 x y (z*(T x (b x (1:X)))) (Eq.trans h1 (Eq.symm (e1083 z x)))))
theorem e1583 [Identities X] (x y : X) : (((K (b x (1:X)) x)*y)*(b (b x (1:X)) (1:X))) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) (1:X)))) (Eq.symm (e579 x y)))) (e858 y x))
theorem e1584 [Identities X] (x y : X) : (((K (b x (1:X)) x)*y)*(K x (b x (1:X)))) = y :=
  (e16 y x (((K (b x (1:X)) x)*y)*(b (b x (1:X)) (1:X))) (((K (b x (1:X)) x)*y)*(K x (b x (1:X)))) (Eq.symm (e1583 x y)) (e864 ((K (b x (1:X)) x)*y) x))
theorem e1585 [Identities X] (x y : X) : ((K (b x (1:X)) x)*((K x (b x (1:X)))*y)) = y :=
  (e16 y (K x (b x (1:X))) ((K x (b x (1:X)))*y) ((K (b x (1:X)) x)*((K x (b x (1:X)))*y)) (Eq.symm (e944 x y)) (e1584 x ((K x (b x (1:X)))*y)))
theorem e1586 [Identities X] (x y : X) : ((K x (b x (1:X)))*(y*x)) = (y*(T x (b x (1:X)))) :=
  (Eq.symm (e1582 x ((K x (b x (1:X)))*(y*x)) y (e1585 x (y*x))))
theorem e1587 [Identities X] (x y : X) : (b (K (b x (1:X)) x) y) = ((K x (b x (1:X)))*y) :=
  (e117 (K (b x (1:X)) x) ((K x (b x (1:X)))*y) y (e1585 x y))
theorem e1588 [Identities X] (x y z u w : X) : (L (R (b (b x y) z) u w) (b x y) x) = (R (b y (x*z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e215 x y z))) (e168 (b (b x y) z) (b x y) x u w)))
theorem e1589 [Identities X] (x y z u : X) : ((b x (1:X))*(R (b (b x (1:X)) y) z u)) = (b x (R (b (1:X) (x*y)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1588 x (1:X) y z u))) (e247 x (R (b (b x (1:X)) y) z u))))
theorem e1590 [Identities X] (x y z u : X) : ((b x (1:X))*(R (b (b x (1:X)) y) z u)) = (b x (R (x*y) z u)) :=
  (Eq.trans (e1589 x y z u) (congrArg (fun j : X => (b x (R j z u))) (e10 (x*y))))
theorem e1591 [Identities X] (x y z u w : X) : (L (R (b x (b y z)) u w) x y) = (R (b (y*x) z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e212 x y z))) (e168 (b x (b y z)) x y u w)))
theorem e1592 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(R (b ((b x (1:X))*x) y) z u)) = ((b x (1:X))*(x*(R (b x (b (b x (1:X)) y)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e1591 x (b x (1:X)) y z u))) (e601 x (R (b x (b (b x (1:X)) y)) z u)))
theorem e1593 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(R (b (K (b x (1:X)) x) y) z u)) = ((b x (1:X))*(x*(R (b x (b (b x (1:X)) y)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(R (b j y) z u))) (Eq.symm (e27 x)))) (e1592 x y z u))
theorem e1594 [Identities X] (x y z u w : X) : ((x*y)*(R (b (x*y) z) u w)) = (x*(y*(R (b y (b x z)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j u w))) (e212 y x z))) (e284 x y (b y (b x z)) u w))
theorem e1595 [Identities X] (x y z u w : X) : (x*(y*(R (b y (b x (z*y))) u w))) = ((x*(R (b x z) u w))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e924 x y z u w)) (e1594 x y (z*y) u w)))
theorem e1596 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(R (b (K (b x (1:X)) x) (y*x)) z u)) = (((b x (1:X))*(R (b (b x (1:X)) y) z u))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1593 x (y*x) z u))) (e1595 (b x (1:X)) x y z u))
theorem e1597 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(R (b (K (b x (1:X)) x) (y*x)) z u)) = ((b x (R (x*y) z u))*x) :=
  (Eq.trans (e1596 x y z u) (congrArg (fun j : X => (j*x)) (e1590 x y z u)))
theorem e1598 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(R ((K x (b x (1:X)))*(y*x)) z u)) = ((b x (R (x*y) z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(R j z u))) (e1587 x (y*x)))) (e1597 x y z u))
theorem e1599 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(R (y*(T x (b x (1:X)))) z u)) = ((b x (R (x*y) z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(R j z u))) (e1586 x y))) (e1598 x y z u))
theorem e1600 [Identities X] (x y z u : X) : (R ((K (b x (1:X)) x)*(y*(T x (b x (1:X))))) z u) = ((b x (R (x*y) z u))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1580 x (y*(T x (b x (1:X)))) z u))) (e1599 x y z u))
theorem e1601 [Identities X] (x y z u : X) : ((b x (R (x*y) z u))*x) = (R (y*x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e1084 x y))) (e1600 x y z u)))
theorem e1602 [Identities X] (x y z u : X) : (R ((b x y)*x) z u) = ((b x (R y z u))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (R j z u))*x)) (e3 x y))) (e1601 x (b x y) z u)))
theorem e1603 [Identities X] (x y z : X) : (R ((b x (s y (s (1:X) z)))*x) (b z (1:X)) z) = ((b x (y*z))*x) :=
  (Eq.trans (e1602 x (s y (s (1:X) z)) (b z (1:X)) z) (congrArg (fun j : X => ((b x j)*x)) (e1080 y z)))
theorem e1604 [Identities X] (x y : X) : (s (1:X) (b x (s x (b y (1:X))))) = (b (b x (s x (s (1:X) y))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (s x (s (1:X) j))) (1:X))) (e165 (1:X) y))) (e849 x (b y (1:X)))))
theorem e1605 [Identities X] (x y z : X) : (((b x y)*z)*(K (b y x) (b x y))) = ((s (1:X) (s (1:X) (b x y)))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x y)*z)*j)) (e345 x y))) (e1471 (b x y) z))
theorem e1606 [Identities X] (x y z : X) : (((b x (s x y))*z)*(K y (b y (1:X)))) = ((s (1:X) (s (1:X) (b x (s x y))))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (s x y))*z)*j)) (e817 x y x))) (e1605 x (s x y) z))
theorem e1607 [Identities X] (x y z : X) : (((b x (s x (b y (1:X))))*z)*(K (b y (1:X)) y)) = ((s (1:X) (s (1:X) (b x (s x (b y (1:X))))))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (s x (b y (1:X))))*z)*j)) (e374 y))) (e1606 x (b y (1:X)) z))
theorem e1608 [Identities X] (x y z : X) : (((b x (s x (b y (1:X))))*z)*(K (b y (1:X)) y)) = ((s (1:X) (b (b x (s x (s (1:X) y))) (1:X)))*z) :=
  (Eq.trans (e1607 x y z) (congrArg (fun j : X => ((s (1:X) j)*z)) (e1604 x y)))
theorem e1609 [Identities X] (x y z : X) : (((b x (s x (b y (1:X))))*z)*(K (b y (1:X)) y)) = ((b x (s x (s (1:X) y)))*z) :=
  (Eq.trans (e1608 x y z) (congrArg (fun j : X => (j*z)) (e165 (1:X) (b x (s x (s (1:X) y))))))
theorem e1610 [Identities X] (x y : X) : (((b x (s x y))*x)*y) = (x*(y*(T (b y (1:X)) x))) :=
  (Eq.trans (Eq.symm (e1189 x y x)) (e251 x y x))
theorem e1611 [Identities X] (x y : X) : (s (x*(b y (1:X))) (s (1:X) y)) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (e721 x y (1:X)) (e717 x y))
theorem e1612 [Identities X] (x y : X) : (R (x*(K (b y (1:X)) y)) (b y (1:X)) y) = ((x*(b y (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b y (1:X)) y)) (e1611 x y))) (e1080 (x*(b y (1:X))) y))
theorem e1613 [Identities X] (x y : X) : (R (((b x (s x (b y (1:X))))*x)*(K (b y (1:X)) y)) (b y (1:X)) y) = ((x*((b y (1:X))*(T (b (b y (1:X)) (1:X)) x)))*y) :=
  (Eq.trans (e1612 ((b x (s x (b y (1:X))))*x) y) (congrArg (fun j : X => (j*y)) (e1610 x (b y (1:X)))))
theorem e1614 [Identities X] (x y : X) : (R ((b x (s x (s (1:X) y)))*x) (b y (1:X)) y) = ((x*((b y (1:X))*(T (b (b y (1:X)) (1:X)) x)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b y (1:X)) y)) (e1609 x y x))) (e1613 x y))
theorem e1615 [Identities X] (x y : X) : (R ((b x (s x (s (1:X) y)))*x) (b y (1:X)) y) = ((x*(b y (T y x)))*y) :=
  (Eq.trans (e1614 x y) (congrArg (fun j : X => ((x*j)*y)) (e249 y x)))
theorem e1616 [Identities X] (x y : X) : ((b x (x*y))*x) = ((x*(b y (T y x)))*y) :=
  (Eq.trans (Eq.symm (e1603 x x y)) (e1615 x y))
theorem e1617 [Identities X] (x y : X) : ((x*(b y (T y x)))*y) = (y*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e9 x y))) (e1616 x y)))
theorem e1618 [Identities X] (x y : X) : (x*(b y (T y x))) = (s (y*x) y) :=
  (Eq.symm (e19 (x*(b y (T y x))) y (y*x) (e1617 x y)))
theorem e1619 [Identities X] (x y : X) : (s (s (x*y) x) y) = (b x (T x y)) :=
  (Eq.symm (e2 y (s (s (x*y) x) y) (s (x*y) x) (b x (T x y)) (e1073 y x) (e1618 y x)))
theorem e1620 [Identities X] (x y : X) : ((b x (T x y))*y) = (s (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e1619 x y))) (e17 (s (x*y) x) y))
theorem e1621 [Identities X] (x y : X) : (s (s (x*(b y (1:X))) x) (b y (1:X))) = (y*(s (x*(b y (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (x*(b y (1:X))) x))) (e165 (1:X) y))) (e1307 (b y (1:X)) x)))
theorem e1622 [Identities X] (x y : X) : ((b x (1:X))*(x*(s (y*(b x (1:X))) y))) = (s (y*(b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e1621 y x))) (e1073 (b x (1:X)) y))
theorem e1623 [Identities X] (x y : X) : (x*(s (y*(b x (1:X))) y)) = (b y (T y (b x (1:X)))) :=
  (Eq.symm (e2 (b x (1:X)) (x*(s (y*(b x (1:X))) y)) (s (y*(b x (1:X))) y) (b y (T y (b x (1:X)))) (e1622 x y) (e1618 (b x (1:X)) y)))
theorem e1624 [Identities X] (x y : X) : (K x (s (s x y) x)) = (b x (T x (b y (1:X)))) :=
  (Eq.trans (e206 x y) (e1623 y x))
theorem e1625 [Identities X] (x y : X) : (x*(K x (s (s x y) x))) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1624 x y)))) (e3 x (T x (b y (1:X)))))
theorem e1626 [Identities X] (x y : X) : (T x (s x (x*y))) = (T x (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1625 x y)) (e1168 x y)))
theorem e1627 [Identities X] (x y z u : X) : (((s (x*(s (s y z) u)) x)*u)*z) = ((u*z)*(s (x*(b (u*z) y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((u*z)*(s (x*(b (u*z) j)) x))) (e17 y z))) (e74 u z x (s y z))))
theorem e1628 [Identities X] (x y z : X) : ((x*y)*(s (x*(b (x*y) z)) x)) = ((x*(s (s z y) x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e17 (x*(s (s z y) x)) x))) (e1627 x z y x)))
theorem e1629 [Identities X] (x y : X) : ((x*(s (s x y) x))*y) = (T x (s x (x*y))) :=
  (Eq.trans (Eq.symm (e1628 x y x)) (e440 (x*y) x))
theorem e1630 [Identities X] (x y : X) : ((x*(s (s x y) x))*y) = (T x (b y (1:X))) :=
  (Eq.trans (e1629 x y) (e1626 x y))
theorem e1631 [Identities X] (x y z u : X) : (s (R ((b x y)*x) z u) x) = (b x (R y z u)) :=
  (e19 (b x (R y z u)) x (R ((b x y)*x) z u) (Eq.symm (e1602 x y z u)))
theorem e1632 [Identities X] (x y z u : X) : (b x (R (x*(s y x)) z u)) = (s (R y z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R j z u) x)) (e738 x y x))) (e1631 x (x*(s y x)) z u)))
theorem e1633 [Identities X] (x y z u : X) : (R (x*(s y x)) z u) = (x*(s (R y z u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1632 x y z u))) (e3 x (R (x*(s y x)) z u))))
theorem e1634 (x y z : X) : (((s x y)*y)*(b x z)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s j y)*y)*(b x z))) (e165 z x))) (e86 z (b x z) y))
theorem e1635 (x y z : X) : (R (s x y) y (b x z)) = (s z (y*(b x z))) :=
  (Eq.trans (e48 (s x y) y (b x z)) (congrArg (fun j : X => (s j (y*(b x z)))) (e1634 x y z)))
theorem e1636 [Identities X] (x y z u : X) : ((x*y)*(s (z*(b (x*y) u)) z)) = (x*(y*(s (z*(b y (b x u))) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(s (z*j) z))) (e212 y x u))) (e233 x y z (b y (b x u))))
theorem e1637 [Identities X] (x y z : X) : (x*(y*(s (x*(b y (b x z))) x))) = ((x*(s (s z y) x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1628 x y z)) (e1636 x y x z)))
theorem e1638 [Identities X] (x y z u : X) : ((x*(s (R (s y z) z (b y u)) x))*(z*(b y u))) = (x*((z*(b y u))*(s (x*(b (z*(b y u)) (b x u))) x))) :=
  (Eq.symm (Eq.trans (e1637 x (z*(b y u)) u) (congrArg (fun j : X => ((x*(s j x))*(z*(b y u)))) (Eq.symm (e1635 y z u)))))
theorem e1639 [Identities X] (x y z u : X) : ((x*(s (R (s y z) z (b y u)) x))*(z*(b y u))) = ((x*(s (s u (z*(b y u))) x))*(z*(b y u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1638 x y z u))) (e1637 x (z*(b y u)) u))
theorem e1640 [Identities X] (x y z u : X) : ((R (x*(s (s y z) x)) z (b y u))*(z*(b y u))) = ((x*(s (s u (z*(b y u))) x))*(z*(b y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(b y u)))) (Eq.symm (e1633 x (s y z) z (b y u))))) (e1639 x y z u))
theorem e1641 [Identities X] (x y z u : X) : ((x*(s (s y (z*(b u y))) x))*(z*(b u y))) = (((x*(s (s u z) x))*z)*(b u y)) :=
  (Eq.trans (Eq.symm (e1640 x u z y)) (e72 (x*(s (s u z) x)) z (b u y)))
theorem e1642 [Identities X] (x y z : X) : ((x*(s (s y (z*(b x y))) x))*(z*(b x y))) = (x*((z*(s (x*(b z (1:X))) x))*(b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e76 z (b x y) x))) (e1637 x (z*(b x y)) y)))
theorem e1643 [Identities X] (x y z : X) : ((x*(s (s y (z*(b x y))) x))*(z*(b x y))) = (x*((b x (T x (b z (1:X))))*(b x y))) :=
  (Eq.trans (e1642 x y z) (congrArg (fun j : X => (x*(j*(b x y)))) (e1623 z x)))
theorem e1644 [Identities X] (x y z : X) : (((x*(s (s x y) x))*y)*(b x z)) = (x*((b x (T x (b y (1:X))))*(b x z))) :=
  (Eq.trans (Eq.symm (e1641 x z y x)) (e1643 x z y))
theorem e1645 [Identities X] (x y z : X) : (x*((b x (T x (b y (1:X))))*(b x z))) = ((T x (b y (1:X)))*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e1630 x y))) (e1644 x y z)))
theorem e1646 [Identities X] (x y z : X) : ((T x (b (b y (1:X)) (1:X)))*(b x z)) = (x*((b x (T x y))*(b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b x j)*(b x z)))) (e1479 x y))) (e1645 x (b y (1:X)) z)))
theorem e1647 [Identities X] (x y z : X) : (x*((b x (T x y))*(b x z))) = ((T x y)*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e1479 x y))) (e1646 x y z)))
theorem e1648 [Identities X] (x y z : X) : ((T x y)*(b x (x*z))) = (x*((b x (T x y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b x (T x y))*j))) (e9 x z))) (e1647 x y (x*z))))
theorem e1649 [Identities X] (x y z : X) : (x*((b x (T x y))*z)) = ((T x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e9 x z))) (e1648 x y z)))
theorem e1650 [Identities X] (x y : X) : ((T x y)*y) = (x*(s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1620 x y))) (e1649 x y y)))
theorem e1651 [Identities X] (x y : X) : ((T x (T y x))*(T y x)) = (x*y) :=
  (Eq.trans (e1650 x (T y x)) (congrArg (fun j : X => (x*j)) (e65 x y)))
theorem e1652 [Identities X] (x y z : X) : (x*(T y z)) = (z*y) → (T z (T y z)) = x :=
  fun h1 => (e18 (T z (T y z)) (T y z) x (Eq.trans (e1651 z y) (Eq.symm h1)))
theorem e1653 [Identities X] (x y z : X) : ((b x (T x y))*(x*z)) = ((T x y)*z) :=
  (e2 x ((T x y)*z) ((T x y)*(x*z)) ((b x (T x y))*(x*z)) (Eq.symm (e156 x y z)) (e1649 x y (x*z)))
theorem e1654 [Identities X] (x y z : X) : (s ((T x y)*z) (x*z)) = (b x (T x y)) :=
  (e19 (b x (T x y)) (x*z) ((T x y)*z) (e1653 x y z))
theorem e1655 [Identities X] (x y z : X) : (R (b x (T x y)) x z) = (s ((T x y)*z) (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x z)) (e1128 x y))) (e49 (T x y) x z))
theorem e1656 [Identities X] (x y z : X) : (R (b x (T x y)) x z) = (b x (T x y)) :=
  (Eq.trans (e1655 x y z) (e1654 x y z))
theorem e1657 [Identities X] (x y z : X) : (R (b (s x y) (T (s x y) z)) (s x y) y) = (s ((T (s x y) z)*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s x y) y)) (e1128 (s x y) z))) (e179 (T (s x y) z) x y))
theorem e1658 [Identities X] (x y z : X) : (R (b (s x y) (T (s x y) z)) (s x y) y) = (s (y*(T (b y x) z)) x) :=
  (Eq.trans (e1657 x y z) (congrArg (fun j : X => (s j x)) (e100 x y z)))
theorem e1659 [Identities X] (x y z : X) : (s (x*(T (b x y) z)) y) = (b (s y x) (T (s y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1656 (s y x) z x)) (e1658 y x z)))
theorem e1660 [Identities X] (x y z : X) : (s (x*(T (b x (b y x)) z)) (b y x)) = (y*(T (b y (1:X)) z)) :=
  (e19 (y*(T (b y (1:X)) z)) (b y x) (x*(T (b x (b y x)) z)) (e1235 y z x))
theorem e1661 [Identities X] (x y z : X) : (b (s (b x y) y) (T (s (b x y) y) z)) = (x*(T (b x (1:X)) z)) :=
  (Eq.trans (Eq.symm (e1659 y (b x y) z)) (e1660 y x z))
theorem e1662 [Identities X] (x y : X) : (b x (s (y*x) y)) = (b y (T y x)) :=
  (e117 x (b y (T y x)) (s (y*x) y) (e1618 x y))
theorem e1663 [Identities X] (x y : X) : (b (s x y) (T (s x y) y)) = (b y (s x (s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y (s j (s x y)))) (e17 x y))) (e1662 y (s x y))))
theorem e1664 [Identities X] (x y : X) : (b x (s (b y x) (s (b y x) x))) = (y*(T (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1661 y x x)) (e1663 (b y x) x)))
theorem e1665 (x y : X) : (s x (L y (s (1:X) y) x)) = (x*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j (s (1:X) y) x))) (e97 (1:X) y))) (e349 x (s (1:X) y)))
theorem e1666 [Identities X] (x y : X) : (s ((L x (s (1:X) x) y)*y) (L x (s (1:X) x) y)) = ((y*(s (1:X) x))*(T (L x (s (1:X) x) y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (L x (s (1:X) x) y) y))) (e1665 y x))) (e731 y (L x (s (1:X) x) y))))
theorem e1667 [Identities X] (x y : X) : (s ((L x (s (1:X) x) y)*y) (L x (s (1:X) x) y)) = (y*((s (1:X) x)*(T x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1666 x y))) (e153 y (s (1:X) x) x y))
theorem e1668 [Identities X] (x y : X) : (s ((L x (s (1:X) x) y)*y) (L x (s (1:X) x) y)) = (y*(s (T x y) x)) :=
  (Eq.trans (e1667 x y) (congrArg (fun j : X => (y*j)) (e104 x y)))
theorem e1669 [Identities X] (x y z : X) : (b (s (x*y) x) (y*z)) = (y*(b (s (x*y) x) z)) :=
  (Eq.symm (e2 (s (x*y) x) (b (s (x*y) x) (y*z)) (y*((s (x*y) x)*(b (s (x*y) x) z))) (y*(b (s (x*y) x) z)) (e415 (s (x*y) x) y z (s (x*y) x)) (e411 x y (b (s (x*y) x) z))))
theorem e1670 [Identities X] (x y z : X) : (x*(b (s ((L y (s (1:X) y) x)*x) (L y (s (1:X) y) x)) z)) = (b (x*(s (T y x) y)) (x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*z))) (e1668 y x))) (e1669 (L y (s (1:X) y) x) x z)))
theorem e1671 [Identities X] (x y z : X) : (b (x*(s (T y x) y)) (x*z)) = (x*(b (x*(s (T y x) y)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j z))) (e1668 y x))) (e1670 x y z)))
theorem e1672 [Identities X] (x y z : X) : (b (x*(b y (T y x))) (x*z)) = (x*(b (x*(s (T y x) y)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*z))) (e1128 y x))) (e1671 x y z))
theorem e1673 [Identities X] (x y z : X) : (b (x*(b y (T y x))) (x*z)) = (x*(b (x*(b y (T y x))) z)) :=
  (Eq.trans (e1672 x y z) (congrArg (fun j : X => (x*(b (x*j) z))) (e1128 y x)))
theorem e1674 [Identities X] (x y : X) : (b x (T x (R y (b y (1:X)) x))) = (b y (s (x*y) x)) :=
  (Eq.trans (Eq.symm (e1128 x (R y (b y (1:X)) x))) (e426 x y))
theorem e1675 [Identities X] (x y : X) : (T x (b y (s (x*y) x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1674 x y))) (e1160 x (R y (b y (1:X)) x)))
theorem e1676 [Identities X] (x y : X) : (T x (b (T y x) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (T y x) j))) (e65 x y))) (e1675 x (T y x)))
theorem e1677 [Identities X] (x y : X) : ((b (T x y) x)*y) = (y*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) x)*j)) (e1676 y x))) (e23 (b (T x y) x) y))
theorem e1678 [Identities X] (x y : X) : (T x (R (T y x) (b (T y x) (1:X)) x)) = ((b (T y x) y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T y x) j)*x)) (e65 x y))) (e425 (T y x) x)))
theorem e1679 [Identities X] (x y : X) : (T x (R (T y x) (b (T y x) (1:X)) x)) = (x*(b (T y x) y)) :=
  (Eq.trans (e1678 x y) (e1677 y x))
theorem e1680 [Identities X] (x y : X) : (T (K (b x (s x (b y (1:X)))) x) (b (T y x) y)) = (b (b (b y (T y x)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (T y x) y))) (Eq.symm (e916 x y)))) (e852 y (T y x)))
theorem e1681 [Identities X] (x y : X) : (s (1:X) (s (1:X) (K x y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (s (1:X) j))) (e1300 x y))) (e815 (1:X) (1:X) (K x y)))
theorem e1682 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) (b x y))) (b y x)) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (s (1:X) (b x y))) (b j x))) (e3 x y))) (e684 (b x y) x))
theorem e1683 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) (K (b x (s x (b y (1:X)))) x))) (b (T y x) y)) = (b y (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (s (1:X) j)) (b (T y x) y))) (Eq.symm (e916 x y)))) (e1682 y (T y x)))
theorem e1684 [Identities X] (x y : X) : (T (K (b x (s x (b y (1:X)))) x) (b (T y x) y)) = (b y (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (T y x) y))) (e1681 (b x (s x (b y (1:X)))) x))) (e1683 x y))
theorem e1685 [Identities X] (x y : X) : (b (b (b x (T x y)) (1:X)) (1:X)) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (e1680 y x)) (e1684 y x))
theorem e1686 [Identities X] (x y : X) : (s (1:X) (b x (T x y))) = (b (b x (T x y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e1685 x y))) (e165 (1:X) (b (b x (T x y)) (1:X))))
theorem e1687 [Identities X] (x y : X) : (s (1:X) (b x (T x y))) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1686 x y))) (e1244 x y))
theorem e1688 [Identities X] (x y : X) : (b (T x (R y (b y (1:X)) x)) x) = (s (1:X) (b y (s (x*y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e1674 x y))) (e1687 x (R y (b y (1:X)) x))))
theorem e1689 [Identities X] (x y : X) : (b (T (s x y) y) (s x y)) = (b (b (s x y) (b y x)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s x y) j) (1:X))) (e43 x y))) (e1244 (s x y) y)))
theorem e1690 [Identities X] (x y : X) : (b (b (s x y) (b y x)) (1:X)) = (b (b y x) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s x y))) (e43 x y))) (e1689 x y)))
theorem e1691 [Identities X] (x y : X) : (b (b x (x*y)) (s (x*y) x)) = (b (b (s (x*y) x) y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s (x*y) x) j) (1:X))) (e9 x y))) (e1690 (x*y) x)))
theorem e1692 [Identities X] (x y : X) : (b (b (s (x*y) x) y) (1:X)) = (b y (s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (x*y) x))) (e9 x y))) (e1691 x y)))
theorem e1693 [Identities X] (x y : X) : (s (1:X) (b x (s (y*x) y))) = (b (s (y*x) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e1692 y x))) (e165 (1:X) (b (s (y*x) y) x)))
theorem e1694 [Identities X] (x y : X) : (b (T x (R y (b y (1:X)) x)) x) = (b (s (x*y) x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1688 x y))) (e1693 y x))
theorem e1695 [Identities X] (x y : X) : (b (T x (R (T y x) (b (T y x) (1:X)) x)) x) = (b y (T y x)) :=
  (Eq.trans (e1694 x (T y x)) (congrArg (fun j : X => (b j (T y x))) (e65 x y)))
theorem e1696 [Identities X] (x y : X) : (b (x*(b (T y x) y)) x) = (b y (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1679 x y))) (e1695 x y))
theorem e1697 [Identities X] (x y : X) : (b (x*(b ((b (T y x) y)*x) x)) (x*x)) = (T x (R (T y x) (b (T y x) (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b j x)) (x*x))) (e1678 x y))) (e1045 x (R (T y x) (b (T y x) (1:X)) x)))
theorem e1698 [Identities X] (x y : X) : (b (x*(b ((b (T y x) y)*x) x)) (x*x)) = ((b (T y x) y)*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1697 x y))) (e1678 x y))
theorem e1699 [Identities X] (x y : X) : (b (x*(b (x*(b (T y x) y)) x)) (x*x)) = ((b (T y x) y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b j x)) (x*x))) (e1677 y x))) (e1698 x y))
theorem e1700 [Identities X] (x y : X) : (b (x*(b (x*(b (T y x) y)) x)) (x*x)) = (x*(b (T y x) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1699 x y))) (e1677 y x))
theorem e1701 [Identities X] (x y : X) : (b (x*(b y (T y x))) (x*x)) = (x*(b (T y x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*x))) (e1696 x y))) (e1700 x y))
theorem e1702 [Identities X] (x y : X) : (b (x*(b y (T y x))) x) = (b (T y x) y) :=
  (Eq.symm (e2 x (b (x*(b y (T y x))) x) (b (x*(b y (T y x))) (x*x)) (b (T y x) y) (Eq.symm (e1673 x y x)) (Eq.symm (e1701 x y))))
theorem e1703 [Identities X] (x y : X) : (b (s (x*y) x) y) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e1618 y x))) (e1702 y x))
theorem e1704 [Identities X] (x y : X) : (b (T x (T y x)) x) = (b y (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T y x))) (e65 x y))) (e1703 x (T y x))))
theorem e1705 (x y z : X) : ((x*(b x y))*z) = (y*z) :=
  (e20 (x*(b x y)) y z (e3 x y))
theorem e1706 (x y z u : X) : ((x*(b x y))*z) = (y*u) → u = z :=
  fun h1 => (e24 (x*(b x y)) u z (Eq.trans (e1705 x y u) (Eq.symm h1)))
theorem e1707 (x y z u : X) : (x*((b x y)*z)) = (y*u) → (L z (b x y) x) = u :=
  fun h1 => (Eq.symm (e1706 x y (L z (b x y) x) u (Eq.trans (e37 x (b x y) z) h1)))
theorem e1708 [Identities X] (x y z : X) : (L x (b y (T y z)) y) = x :=
  (e1707 y (T y z) x x (e1649 y z x))
theorem e1709 [Identities X] (x y z : X) : (L x (b (T y (T z y)) y) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (Eq.symm (e1704 y z)))) (e1708 x z y))
theorem e1710 [Identities X] (x y z : X) : (L x (b (T y z) y) (s (y*z) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b (T y j) y) (s (y*z) y))) (e53 y z))) (e1709 x y (s (y*z) y)))
theorem e1711 [Identities X] (x y z : X) : (b x ((s (y*x) y)*z)) = ((s (y*x) y)*(b x z)) :=
  (e874 (s (y*x) y) x z x ((s (y*x) y)*(b x z)) (e411 y x (b x z)))
theorem e1712 [Identities X] (x y z : X) : ((s (x*y) x)*(b y ((b (s (x*y) x) y)*z))) = (L z (b (s (x*y) x) y) (s (x*y) x)) :=
  (Eq.trans (Eq.symm (e1711 y x ((b (s (x*y) x) y)*z))) (e1253 y (s (x*y) x) z))
theorem e1713 [Identities X] (x y z : X) : ((s (x*y) x)*(b y ((b (T x y) x)*z))) = (L z (b (s (x*y) x) y) (s (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*y) x)*(b y (j*z)))) (e1703 x y))) (e1712 x y z))
theorem e1714 [Identities X] (x y z : X) : ((s (x*y) x)*(b y ((b (T x y) x)*z))) = (L z (b (T x y) x) (s (x*y) x)) :=
  (Eq.trans (e1713 x y z) (congrArg (fun j : X => (L z j (s (x*y) x))) (e1703 x y)))
theorem e1715 [Identities X] (x y z : X) : (b (s (x*y) x) (L z (b (T x y) x) (s (x*y) x))) = (b y ((b (T x y) x)*z)) :=
  (e117 (s (x*y) x) (b y ((b (T x y) x)*z)) (L z (b (T x y) x) (s (x*y) x)) (e1714 x y z))
theorem e1716 [Identities X] (x y z : X) : (b x ((b (T y x) y)*z)) = (b (s (y*x) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (y*x) y) j)) (e1710 z y x))) (e1715 y x z)))
theorem e1717 [Identities X] (x y z : X) : (x*(b (s (y*x) y) z)) = ((b (T y x) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1716 x y z))) (e3 x ((b (T y x) y)*z)))
theorem e1718 [Identities X] (x y : X) : ((b (T x y) x)*(x*y)) = (y*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e97 (x*y) x))) (e1717 y x (x*y))))
theorem e1719 [Identities X] (x y : X) : (s (x*y) (y*x)) = (b (T y x) y) :=
  (e19 (b (T y x) y) (y*x) (x*y) (e1718 y x))
theorem e1720 [Identities X] (x y : X) : (b (T (s x y) y) (s x y)) = (s (y*(s x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*(s x y)) j)) (e17 x y))) (e1719 y (s x y))))
theorem e1721 [Identities X] (x y : X) : (s (x*(s y x)) y) = (b (b x y) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s y x))) (e43 y x))) (e1720 y x)))
theorem e1722 [Identities X] (x y : X) : ((b x y)*(b x (T x (b x y)))) = (s y x) :=
  (e16 (s y x) x (x*(b x y)) ((b x y)*(b x (T x (b x y)))) (e130 y x x) (e1617 (b x y) x))
theorem e1723 [Identities X] (x y : X) : ((b x y)*(b x (b (b x y) y))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(b x j))) (e145 x y))) (e1722 x y))
theorem e1724 [Identities X] (x y : X) : (b (b x y) (s y x)) = (b x (b (b x y) y)) :=
  (e117 (b x y) (b x (b (b x y) y)) (s y x) (e1723 x y))
theorem e1725 [Identities X] (x y : X) : (s (x*(s y x)) y) = (b x (b (b x y) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1721 x y))) (e1724 x y))
theorem e1726 [Identities X] (x y z : X) : (((s (x*y) x)*z)*(b z x)) = (x*(R y z (b z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e57 x y z (b z x))) (e639 (s (x*y) x) z x)))
theorem e1727 [Identities X] (x y z : X) : (s (x*(R y z (b z x))) (b z x)) = ((s (x*y) x)*z) :=
  (e19 ((s (x*y) x)*z) (b z x) (x*(R y z (b z x))) (e1726 x y z))
theorem e1728 [Identities X] (x y : X) : (s (x*(s (b y x) x)) (b y x)) = ((s (x*(s (1:X) y)) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (b y x))) (e635 y x))) (e1727 x (s (1:X) y) y))
theorem e1729 [Identities X] (x y : X) : (s (x*(s (b y x) x)) (b y x)) = (y*(s (x*(b y (1:X))) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1728 x y))) (e68 x (1:X) y))
theorem e1730 [Identities X] (x y : X) : (s (x*(s (b y x) x)) (b y x)) = (b x (T x (b y (1:X)))) :=
  (Eq.trans (e1729 x y) (e1623 y x))
theorem e1731 [Identities X] (x y : X) : (b x (b (b x (b y x)) (b y x))) = (b x (T x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (e1725 x (b y x))) (e1730 x y))
theorem e1732 [Identities X] (x y : X) : ((b x (b (b x y) y))*x) = (T x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*x)) (e145 x y))) (e1159 x (b x y)))
theorem e1733 [Identities X] (x y : X) : ((b x (T x (b y (1:X))))*x) = (T x (b x (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e1731 x y))) (e1732 x (b y x)))
theorem e1734 [Identities X] (x y : X) : (T x (b x (b y x))) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (e1733 x y)) (e1159 x (b y (1:X))))
theorem e1735 [Identities X] (x y : X) : (b (s x y) (b y x)) = (b y (s x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e43 x y))) (e1663 x y))
theorem e1736 [Identities X] (x y : X) : (b (T x (b x y)) x) = (b (s y x) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j x) (b x y))) (e3 x y))) (e1703 x (b x y))))
theorem e1737 [Identities X] (x y : X) : (b (T x (b x y)) x) = (b x (s y (s y x))) :=
  (Eq.trans (e1736 x y) (e1735 y x))
theorem e1738 [Identities X] (x y : X) : (b x (s (b y x) (s (b y x) x))) = (b (T x (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1734 x y))) (e1737 x (b y x))))
theorem e1739 [Identities X] (x y : X) : (b (T x (b y (1:X))) x) = (y*(T (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1664 x y)) (e1738 x y)))
theorem e1740 [Identities X] (x y : X) : (b (T x (b (b y (1:X)) (1:X))) x) = (b y (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1739 x (b y (1:X))))) (e249 y x))
theorem e1741 [Identities X] (x y : X) : (b (T x y) x) = (b y (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1479 x y))) (e1740 x y))
theorem e1742 [Identities X] (x y z : X) : (x*((b (T y x) y)*z)) = ((T x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*z))) (Eq.symm (e1741 y x)))) (e1649 x y z))
theorem e1743 [Identities X] (x y : X) : ((T x y)*(T y x)) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1029 y x))) (e1742 x y (T y x))))
theorem e1744 [Identities X] (x y : X) : (T x (T y x)) = (T x y) :=
  (e1652 (T x y) y x (e1743 x y))
theorem e1745 [Identities X] (x y : X) : (b (b (T x y) x) x) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1028 x y))) (e97 x (T x y)))
theorem e1746 [Identities X] (x y : X) : (b (b x (T x y)) y) = (T y (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e1704 y x))) (e1745 y (T x y)))
theorem e1747 [Identities X] (x y z : X) : (T x (T (s (b y z) z) x)) = (b (y*(T (b y (1:X)) x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1661 y z x))) (e1746 (s (b y z) z) x)))
theorem e1748 [Identities X] (x y : X) : (b (x*(T (b x (1:X)) y)) y) = (T y (T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e1130 x y))) (e1746 (b x (1:X)) y))
theorem e1749 [Identities X] (x y z : X) : (T x (T (s (b y z) z) x)) = (T x (T (b y (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1747 x y z))) (e1748 y x))
theorem e1750 [Identities X] (x y z : X) : (T x (T (b y (1:X)) x)) = (T x (s (b y z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1744 x (s (b y z) z))) (e1749 x y z)))
theorem e1751 [Identities X] (x y z : X) : (T x (s (b y z) z)) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (e1750 x y z)) (e1744 x (b y (1:X))))
theorem e1752 [Identities X] (x y z : X) : (T x (b (s y z) (1:X))) = (T x (s z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j y))) (e97 y z))) (e1751 x (s y z) y)))
theorem e1753 [Identities X] (x y : X) : ((s (1:X) x)*(T x y)) = (b x (T x y)) :=
  (Eq.trans (e104 x y) (e1128 x y))
theorem e1754 [Identities X] (x y : X) : ((T x y)*(b x (1:X))) = ((s (1:X) x)*(T x y)) :=
  (Eq.trans (e460 x y) (Eq.symm (e1753 x y)))
theorem e1755 [Identities X] (x y : X) : (T (s (1:X) x) (T x y)) = (b x (1:X)) :=
  (e25 (T x y) (b x (1:X)) (s (1:X) x) (e1754 x y))
theorem e1756 [Identities X] (x y z : X) : (T (s x (y*x)) (T y z)) = (R (b y (1:X)) y x) :=
  (Eq.trans (e481 x y (T y z)) (congrArg (fun j : X => (R j y x)) (e1755 y z)))
theorem e1757 [Identities X] (x y z : X) : (T (b x (T x (b y (1:X)))) z) = (K x (s (s x (T y z)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e1623 y x))) (e382 y x z))
theorem e1758 [Identities X] (x y z : X) : (b x (T x (b (T y z) (1:X)))) = (T (b x (T x (b y (1:X)))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e1757 x y z))) (e1624 x (T y z))))
theorem e1759 [Identities X] (x y z u : X) : (T (b x (T x (b (s y (z*y)) (1:X)))) (T z u)) = (b x (T x (b (R (b z (1:X)) z y) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T x (b j (1:X))))) (e1756 y z u))) (e1758 x (s y (z*y)) (T z u))))
theorem e1760 [Identities X] (x y z u : X) : (R (x*(s (y*(b x (1:X))) y)) z u) = (K y (s (s y (R x z u)) y)) :=
  (Eq.symm (Eq.trans (e206 y (R x z u)) (e1444 x z u y)))
theorem e1761 [Identities X] (x y z u : X) : (R (b x (T x (b y (1:X)))) z u) = (K x (s (s x (R y z u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e1623 y x))) (e1760 y x z u))
theorem e1762 [Identities X] (x y z u : X) : (R (b x (T x (b y (1:X)))) z u) = (b x (T x (b (R y z u) (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1761 x y z u))) (e1624 x (R y z u)))
theorem e1763 [Identities X] (x y z u : X) : (T (b x (T x (b (s y (z*y)) (1:X)))) (T z u)) = (R (b x (T x (b (b z (1:X)) (1:X)))) z y) :=
  (Eq.symm (Eq.trans (e1762 x (b z (1:X)) z y) (Eq.symm (e1759 x y z u))))
theorem e1764 [Identities X] (x y z u : X) : (T (b x (T x (b (s y (z*y)) (1:X)))) (T z u)) = (R (b x (T x z)) z y) :=
  (Eq.trans (e1763 x y z u) (congrArg (fun j : X => (R (b x j) z y)) (e1479 x z)))
theorem e1765 [Identities X] (x y z u : X) : (T (b x (T x (s (y*z) z))) (T y u)) = (R (b x (T x y)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x j) (T y u))) (e1752 x z (y*z)))) (e1764 x z y u))
theorem e1766 [Identities X] (x y z u : X) : (T (b x (T x y)) (T y z)) = (R (b x (T x y)) y u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (T x j)) (T y z))) (e15 y u))) (e1765 x y u z))
theorem e1767 [Identities X] (x y : X) : (T x (b y (T y x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e916 x y))) (e1070 x (b x (s x (b y (1:X))))))
theorem e1768 [Identities X] (x y z : X) : ((T x y)*(b z (T z x))) = ((b z (T z x))*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b z (T z x))*(T j y))) (e1767 x z))) (e99 (b z (T z x)) x y)))
theorem e1769 [Identities X] (x y z : X) : (T (b x (T x y)) (T y z)) = (b x (T x y)) :=
  (e25 (T y z) (b x (T x y)) (b x (T x y)) (e1768 y z x))
theorem e1770 [Identities X] (x y z : X) : (R (b x (T x y)) y z) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (e1766 x y (1:X) z)) (e1769 x y (1:X)))
theorem e1771 (x y z : X) : ((s (x*(b x y)) z)*z) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e17 (x*(b x y)) z))) (e3 x y))
theorem e1772 (x y z : X) : (b (s (x*(b x y)) z) y) = z :=
  (e117 (s (x*(b x y)) z) z y (e1771 x y z))
theorem e1773 (x y z : X) : (b (R (s x y) y (b x z)) z) = (y*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e49 x y (b x z))))) (e1772 x z (y*(b x z))))
theorem e1774 [Identities X] (x y z : X) : (b (R (b x (T x y)) y (b (s (x*y) x) z)) z) = (y*(b (s (x*y) x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j y (b (s (x*y) x) z)) z)) (e1619 x y))) (e1773 (s (x*y) x) y z))
theorem e1775 [Identities X] (x y z : X) : (b (R (b x (T x y)) y (b (s (x*y) x) z)) z) = ((b (T x y) x)*z) :=
  (Eq.trans (e1774 x y z) (e1717 y x z))
theorem e1776 [Identities X] (x y z : X) : (b (b x (T x y)) z) = ((b (T x y) x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e1770 x y (b (s (x*y) x) z)))) (e1775 x y z))
theorem e1777 [Identities X] (x y z : X) : (b (b x (T x y)) ((T x y)*z)) = (x*z) :=
  (e117 (b x (T x y)) (x*z) ((T x y)*z) (e1653 x y z))
theorem e1778 [Identities X] (x y z : X) : ((b (T x y) x)*((T x y)*z)) = (x*z) :=
  (Eq.trans (Eq.symm (e1776 x y ((T x y)*z))) (e1777 x y z))
theorem e1779 [Identities X] (x y z : X) : (x*((T x y)*(b x z))) = ((T x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e3 x z))) (e156 x y (b x z))))
theorem e1780 [Identities X] (x y z : X) : ((b x (T x y))*z) = ((T x y)*(b x z)) :=
  (e2 x ((T x y)*(b x z)) ((T x y)*z) ((b x (T x y))*z) (e1779 x y z) (e1649 x y z))
theorem e1781 [Identities X] (x y z : X) : ((T x y)*(b x z)) = ((b (T y x) y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e1741 y x)))) (e1780 x y z)))
theorem e1782 [Identities X] (x y z : X) : ((T x y)*(b x ((T y x)*z))) = (y*z) :=
  (Eq.trans (e1781 x y ((T y x)*z)) (e1778 y x z))
theorem e1783 [Identities X] (x y z : X) : (b (b (T x (b y (1:X))) x) (y*((T (b y (1:X)) x)*z))) = (L z (T (b y (1:X)) x) y) :=
  (Eq.symm (Eq.trans (e30 z (T (b y (1:X)) x) y) (congrArg (fun j : X => (b j (y*((T (b y (1:X)) x)*z)))) (Eq.symm (e1739 x y)))))
theorem e1784 [Identities X] (x y z : X) : (b (b x (T x y)) z) = ((T y x)*(b y z)) :=
  (Eq.symm (Eq.trans (e1781 y x z) (Eq.symm (e1776 x y z))))
theorem e1785 [Identities X] (x y z : X) : (b (b (T x y) x) z) = ((T x y)*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e1741 x y)))) (e1784 y x z))
theorem e1786 [Identities X] (x y z : X) : ((T x (b y (1:X)))*(b x (y*((T (b y (1:X)) x)*z)))) = (L z (T (b y (1:X)) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1783 x y z)) (e1785 x (b y (1:X)) (y*((T (b y (1:X)) x)*z)))))
theorem e1787 [Identities X] (x y z : X) : (x*((x*y)*(s (z*(b (x*y) y)) z))) = ((x*(s (z*(b x (1:X))) z))*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e76 x (x*y) z)) (e234 x (x*y) z y)))
theorem e1788 [Identities X] (x y z : X) : ((x*(s (y*(b x (1:X))) y))*(x*z)) = (x*((x*(s (y*(b x (1:X))) y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e76 x z y))) (e1787 x z y)))
theorem e1789 [Identities X] (x y z : X) : ((K x (s (s x y) x))*(y*z)) = (y*((y*(s (x*(b y (1:X))) x))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e206 x y)))) (e1788 y x z))
theorem e1790 [Identities X] (x y z : X) : ((K x (s (s x y) x))*(y*z)) = (y*((b x (T x (b y (1:X))))*z)) :=
  (Eq.trans (e1789 x y z) (congrArg (fun j : X => (y*(j*z))) (e1623 y x)))
theorem e1791 [Identities X] (x y z : X) : ((b x (T x (b y (1:X))))*(y*z)) = (y*((b x (T x (b y (1:X))))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e1624 x y))) (e1790 x y z))
theorem e1792 [Identities X] (x y z : X) : ((T x (b y (1:X)))*(b x (y*z))) = (y*((b x (T x (b y (1:X))))*z)) :=
  (Eq.trans (Eq.symm (e1780 x (b y (1:X)) (y*z))) (e1791 x y z))
theorem e1793 [Identities X] (x y z : X) : ((T x (b y (1:X)))*(b x (y*z))) = (y*((T x (b y (1:X)))*(b x z))) :=
  (Eq.trans (e1792 x y z) (congrArg (fun j : X => (y*j)) (e1780 x (b y (1:X)) z)))
theorem e1794 [Identities X] (x y z : X) : (x*((T y (b x (1:X)))*(b y ((T (b x (1:X)) y)*z)))) = (L z (T (b x (1:X)) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1786 y x z)) (e1793 y x ((T (b x (1:X)) y)*z))))
theorem e1795 [Identities X] (x y z : X) : (L x (T (b y (1:X)) z) y) = (y*((b y (1:X))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1782 z (b y (1:X)) x))) (e1794 y z x)))
theorem e1796 [Identities X] (x y z : X) : (L x (T (b y (1:X)) z) y) = (L x (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1795 x y z))) (e246 y x))
theorem e1797 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) y))*z) = ((K (b y (1:X)) y)*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e579 y x))) (e1573 y x z))
theorem e1798 [Identities X] (x y z u : X) : (b ((K (b x (1:X)) x)*(y*z)) ((y*(K (b x (1:X)) x))*(z*u))) = (L u z (y*(K (b x (1:X)) x))) :=
  (Eq.symm (Eq.trans (e30 u z (y*(K (b x (1:X)) x))) (congrArg (fun j : X => (b j ((y*(K (b x (1:X)) x))*(z*u)))) (e1797 y x z))))
theorem e1799 [Identities X] (x y z u : X) : (b ((K (b x (1:X)) x)*(y*z)) ((K (b x (1:X)) x)*(y*(z*u)))) = (L u z (y*(K (b x (1:X)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (1:X)) x)*(y*z)) j)) (e1797 y x (z*u)))) (e1798 x y z u))
theorem e1800 (x y z u : X) : (b (x*(y*z)) (x*(y*(z*u)))) = (L (L u z y) (y*z) x) :=
  (Eq.symm (Eq.trans (e30 (L u z y) (y*z) x) (congrArg (fun j : X => (b (x*(y*z)) (x*j))) (e37 y z u))))
theorem e1801 [Identities X] (x y z u : X) : (L (L x y z) (z*y) (K (b u (1:X)) u)) = (L x y (z*(K (b u (1:X)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1799 u z y x)) (e1800 (K (b u (1:X)) u) z y x)))
theorem e1802 [Identities X] (x y z u : X) : (L x y (z*(K (b u (1:X)) u))) = (L x y z) :=
  (Eq.trans (Eq.symm (e1801 x y z u)) (e1572 (L x y z) (z*y) u))
theorem e1803 [Identities X] (x y z : X) : (L x y (b (b z (1:X)) (1:X))) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e978 z))) (e1802 x y (b (b z (1:X)) (1:X)) z)))
theorem e1804 [Identities X] (x y z : X) : (s ((T x y)*z) (T (T x z) y)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((T x y)*z) j)) (e63 x y z))) (e450 (T x y) z))
theorem e1805 [Identities X] (x y z : X) : ((s x (T y z))*(T (b (b y (1:X)) (1:X)) z)) = (x*(K (T y z) (b (T y z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (T y z))*j)) (e563 y z))) (e995 x (T y z)))
theorem e1806 [Identities X] (x y z : X) : (((T x y)*z)*(K (T (T x z) y) (b (T (T x z) y) (1:X)))) = (z*(T (b (b (T x z) (1:X)) (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b (b (T x z) (1:X)) (1:X)) y))) (e1804 x y z))) (e1805 ((T x y)*z) (T x z) y)))
theorem e1807 [Identities X] (x y z : X) : (((T x y)*z)*(K (T (T x z) y) (b (T (T x z) y) (1:X)))) = (z*(T (T (b (b x (1:X)) (1:X)) z) y)) :=
  (Eq.trans (e1806 x y z) (congrArg (fun j : X => (z*(T j y))) (e563 x z)))
theorem e1808 [Identities X] (x y z : X) : (((T x y)*z)*(K (T (T x z) y) (b (T (T x z) y) (1:X)))) = ((T (b (b x (1:X)) (1:X)) y)*z) :=
  (Eq.trans (Eq.symm (Eq.symm (e1807 x y z))) (e99 z (b (b x (1:X)) (1:X)) y))
theorem e1809 [Identities X] (x y z : X) : (((T x y)*z)*(K (T x z) (b (T x z) (1:X)))) = ((T (b (b x (1:X)) (1:X)) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*z)*j)) (e1012 (T x z) y))) (e1808 x y z))
theorem e1810 [Identities X] (x y z : X) : (((T x y)*z)*(K x (b x (1:X)))) = ((T (b (b x (1:X)) (1:X)) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*z)*j)) (e1012 x z))) (e1809 x y z))
theorem e1811 [Identities X] (x y : X) : (x*((K x (b x (1:X)))*y)) = ((T x (b x (1:X)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e942 x y)) (e1461 x y)))
theorem e1812 [Identities X] (x y : X) : (x*(y*(K x (b x (1:X))))) = ((T x (b x (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e944 x y))) (e1811 x y))
theorem e1813 [Identities X] (x y z : X) : ((T x (b x (1:X)))*((T x y)*z)) = (x*((T (b (b x (1:X)) (1:X)) y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1810 x y z))) (e1812 x ((T x y)*z))))
theorem e1814 [Identities X] (x y z : X) : ((s (1:X) x)*((T (b (b (s (1:X) x) (1:X)) (1:X)) y)*z)) = ((b x (1:X))*((T (s (1:X) x) y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T (s (1:X) x) y)*z))) (e146 (1:X) x))) (e1813 (s (1:X) x) y z)))
theorem e1815 [Identities X] (x y z : X) : ((s (1:X) x)*((T (b x (1:X)) y)*z)) = ((b x (1:X))*((T (s (1:X) x) y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*((T (b j (1:X)) y)*z))) (e97 (1:X) x))) (e1814 x y z))
theorem e1816 [Identities X] (x y z : X) : ((x*(K y (b y (1:X))))*z) = ((K y (b y (1:X)))*(x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*z))) (e1569 y x z))) (e1561 y x z)))
theorem e1817 [Identities X] (x y : X) : ((K x (b x (1:X)))*((b x (1:X))*y)) = ((s (1:X) x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e803 x))) (e1816 (b x (1:X)) x y)))
theorem e1818 [Identities X] (x y : X) : (((s (1:X) x)*y)*(K (b x (1:X)) x)) = ((b x (1:X))*y) :=
  (e1455 x ((b x (1:X))*y) ((s (1:X) x)*y) (e1817 x y))
theorem e1819 [Identities X] (x y : X) : (((s (1:X) x)*y)*(K (b x (1:X)) x)) = ((s (1:X) x)*(y*(K (b x (1:X)) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(y*j))) (e149 x))) (e1214 x y)))
theorem e1820 [Identities X] (x y : X) : ((s (1:X) x)*(y*(K (b x (1:X)) x))) = ((b x (1:X))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1818 x y)) (e1819 x y)))
theorem e1821 [Identities X] (x y : X) : ((s (1:X) x)*((K (b x (1:X)) x)*y)) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (Eq.symm (e579 x y)))) (e1820 x y))
theorem e1822 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*((T (s (1:X) x) y)*z)) = ((T (b x (1:X)) y)*z) :=
  (e2 (s (1:X) x) ((T (b x (1:X)) y)*z) ((b x (1:X))*((T (s (1:X) x) y)*z)) ((K (b x (1:X)) x)*((T (s (1:X) x) y)*z)) (e1815 x y z) (e1821 x ((T (s (1:X) x) y)*z)))
theorem e1823 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*y) = (x*((K (b x (1:X)) x)*z)) → (x*z) = y :=
  fun h1 => (e24 (K (b x (1:X)) x) (x*z) y (Eq.trans (e1194 x z) (Eq.symm h1)))
theorem e1824 [Identities X] (x y z : X) : ((K x (b x (1:X)))*y) = z → ((K (b x (1:X)) x)*z) = y :=
  fun h1 => (e1454 x y ((K (b x (1:X)) x)*z) (Eq.trans h1 (Eq.symm (e1584 x z))))
theorem e1825 [Identities X] (x y : X) : ((K (b x (1:X)) x)*((b (b x (1:X)) (1:X))*y)) = (x*y) :=
  (e1824 x (x*y) ((b (b x (1:X)) (1:X))*y) (e943 x y))
theorem e1826 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*((K (b x (1:X)) x)*y)) = (x*y) :=
  (Eq.symm (e1823 x ((b (b x (1:X)) (1:X))*((K (b x (1:X)) x)*y)) y (e1825 x ((K (b x (1:X)) x)*y))))
theorem e1827 [Identities X] (x y z : X) : ((b (b x (1:X)) (1:X))*((T (b x (1:X)) y)*z)) = (x*((T (s (1:X) x) y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e1822 x y z))) (e1826 x ((T (s (1:X) x) y)*z)))
theorem e1828 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (T (s (1:X) x) y)) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e1755 (s (1:X) x) y))) (e97 (1:X) x))
theorem e1829 [Identities X] (x y : X) : (T x (T (s (1:X) x) y)) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e1828 x y))) (e127 x (T (s (1:X) x) y))))
theorem e1830 [Identities X] (x y : X) : (b x (T (x*(s y x)) x)) = (s (T y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j x) x)) (e738 x y x))) (e365 x (x*(s y x)))))
theorem e1831 [Identities X] (x y z : X) : (b x (T (x*(T (b x y) z)) x)) = (T (b x (T y x)) z) :=
  (e117 x (T (b x (T y x)) z) (T (x*(T (b x y) z)) x) (Eq.symm (e363 x y z)))
theorem e1832 [Identities X] (x y z : X) : (b x (T (x*(T y z)) x)) = (T (b x (T (x*y) x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (x*(T j z)) x))) (e9 x y))) (e1831 x (x*y) z))
theorem e1833 [Identities X] (x y z : X) : (b x (T (x*(T (s y x) z)) x)) = (T (s (T y x) x) z) :=
  (Eq.trans (e1832 x (s y x) z) (congrArg (fun j : X => (T j z)) (e1830 x y)))
theorem e1834 [Identities X] (x y z : X) : (T (x*(T (s y x) z)) x) = (x*(T (s (T y x) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1833 x y z))) (e3 x (T (x*(T (s y x) z)) x))))
theorem e1835 [Identities X] (x y : X) : (T (x*(T (s (1:X) x) y)) x) = (x*(T (s (1:X) x) y)) :=
  (Eq.trans (e1834 x (1:X) y) (congrArg (fun j : X => (x*(T (s j x) y))) (e526 x)))
theorem e1836 [Identities X] (x y : X) : ((T x (T (s (1:X) x) y))*(T (T (s (1:X) x) y) x)) = (T (x*(T (s (1:X) x) y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (T (s (1:X) x) y) x))) (e1384 x y))) (e1358 x (T (s (1:X) x) y)))
theorem e1837 [Identities X] (x y : X) : ((T x (T (s (1:X) x) y))*(T (b x (1:X)) y)) = (T (x*(T (s (1:X) x) y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (T (s (1:X) x) y))*j)) (e467 (1:X) x y))) (e1836 x y))
theorem e1838 [Identities X] (x y : X) : ((T x (T (s (1:X) x) y))*(T (b x (1:X)) y)) = (x*(T (s (1:X) x) y)) :=
  (Eq.trans (e1837 x y) (e1835 x y))
theorem e1839 [Identities X] (x y : X) : ((T x (b x (1:X)))*(T (b x (1:X)) y)) = (x*(T (s (1:X) x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b x (1:X)) y))) (e1829 x y))) (e1838 x y))
theorem e1840 (x y z : X) : ((T x (b x y))*z) = ((b (b x y) y)*z) :=
  (e20 (T x (b x y)) (b (b x y) y) z (e145 x y))
theorem e1841 (x y z u : X) : (b ((T x (b x y))*z) ((b (b x y) y)*(z*u))) = (L u z (b (b x y) y)) :=
  (Eq.symm (Eq.trans (e30 u z (b (b x y) y)) (congrArg (fun j : X => (b j ((b (b x y) y)*(z*u)))) (Eq.symm (e1840 x y z)))))
theorem e1842 [Identities X] (x y z : X) : (b (x*(T (s (1:X) x) y)) ((b (b x (1:X)) (1:X))*((T (b x (1:X)) y)*z))) = (L z (T (b x (1:X)) y) (b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (b x (1:X)) (1:X))*((T (b x (1:X)) y)*z)))) (e1839 x y))) (e1841 x (1:X) (T (b x (1:X)) y) z))
theorem e1843 [Identities X] (x y z : X) : (b (x*(T (s (1:X) x) y)) (x*((T (s (1:X) x) y)*z))) = (L z (T (b x (1:X)) y) (b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T (s (1:X) x) y)) j)) (e1827 x y z))) (e1842 x y z))
theorem e1844 [Identities X] (x y z : X) : (L x (T (b y (1:X)) z) (b (b y (1:X)) (1:X))) = (L x (T (s (1:X) y) z) y) :=
  (Eq.symm (Eq.trans (e30 x (T (s (1:X) y) z) y) (e1843 y z x)))
theorem e1845 [Identities X] (x y z : X) : (L x (T (s (1:X) y) z) y) = (L x (T (b y (1:X)) z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1803 x (T (b y (1:X)) z) y)) (e1844 x y z)))
theorem e1846 [Identities X] (x y z : X) : (L (b (T (s (1:X) x) y) z) (T (b x (1:X)) y) x) = (b (x*(T (s (1:X) x) y)) (x*z)) :=
  (Eq.trans (Eq.symm (e1845 (b (T (s (1:X) x) y) z) x y)) (e209 (T (s (1:X) x) y) z x))
theorem e1847 [Identities X] (x y z : X) : (L (b (T (s (1:X) x) y) z) (b x (1:X)) x) = (b (x*(T (s (1:X) x) y)) (x*z)) :=
  (Eq.trans (Eq.symm (e1796 (b (T (s (1:X) x) y) z) x y)) (e1846 x y z))
theorem e1848 [Identities X] (x y : X) : ((b x (1:X))*(b (s (1:X) x) y)) = (y*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (e3 (s (1:X) x) y))) (e1818 x (b (s (1:X) x) y))))
theorem e1849 [Identities X] (x y : X) : (b (b (b x (1:X)) (1:X)) (x*y)) = ((K (b x (1:X)) x)*y) :=
  (e117 (b (b x (1:X)) (1:X)) ((K (b x (1:X)) x)*y) (x*y) (e1826 x y))
theorem e1850 [Identities X] (x y : X) : (b (b (b x (1:X)) (1:X)) (x*y)) = (y*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1849 x y))) (e579 x y))
theorem e1851 [Identities X] (x y z u w : X) : (b x (L (L y (b x (1:X)) x) z u)) = ((b x (1:X))*w) → (L y z u) = w :=
  fun h1 => (e24 (b x (1:X)) (L y z u) w (Eq.trans (Eq.symm (e289 x y z u)) h1))
theorem e1852 [Identities X] (x y : X) : ((K x (b x (1:X)))*(b x (L y (s (1:X) x) x))) = ((s (1:X) x)*y) :=
  (e2 x ((s (1:X) x)*y) ((x*(s (1:X) x))*(L y (s (1:X) x) x)) ((K x (b x (1:X)))*(b x (L y (s (1:X) x) x))) (Eq.symm (e37 x (s (1:X) x) y)) (e648 x (L y (s (1:X) x) x)))
theorem e1853 [Identities X] (x y z : X) : ((K x (b x (1:X)))*y) = ((s (1:X) x)*z) → (b x (L z (s (1:X) x) x)) = y :=
  fun h1 => (e24 (K x (b x (1:X))) (b x (L z (s (1:X) x) x)) y (Eq.trans (e1852 x z) (Eq.symm h1)))
theorem e1854 [Identities X] (x y : X) : (b x (L y (s (1:X) x) x)) = ((b x (1:X))*y) :=
  (e1853 x ((b x (1:X))*y) y (e1817 x y))
theorem e1855 [Identities X] (x y : X) : (L x (s (1:X) y) y) = (L x (b y (1:X)) y) :=
  (e1851 y x (s (1:X) y) y (L x (b y (1:X)) y) (e1854 y (L x (b y (1:X)) y)))
theorem e1856 [Identities X] (x y : X) : (L x (b (b y (1:X)) (1:X)) (b y (1:X))) = (L x y (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (b y (1:X)))) (e165 (1:X) y))) (e1855 x (b y (1:X)))))
theorem e1857 [Identities X] (x y : X) : (L (b (b (b x (1:X)) (1:X)) y) x (b x (1:X))) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (e1856 (b (b (b x (1:X)) (1:X)) y) x)) (e244 (b x (1:X)) y))
theorem e1858 [Identities X] (x y : X) : (L (x*(K (b y (1:X)) y)) y (b y (1:X))) = ((b y (1:X))*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (b y (1:X)))) (e1850 y x))) (e1857 y (y*x)))
theorem e1859 [Identities X] (x y : X) : (L ((b x (1:X))*(b (s (1:X) x) y)) x (b x (1:X))) = ((b x (1:X))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (b x (1:X)))) (Eq.symm (e1848 x y)))) (e1858 y x))
theorem e1860 (x y : X) : ((K (b x (1:X)) x)*(L (b x y) x (b x (1:X)))) = ((b x (1:X))*y) :=
  (Eq.trans (e601 x (b x y)) (congrArg (fun j : X => ((b x (1:X))*j)) (e3 x y)))
theorem e1861 [Identities X] (x y : X) : ((K (b x (1:X)) x)*((s (1:X) x)*y)) = ((b x (1:X))*y) :=
  (e1824 x ((b x (1:X))*y) ((s (1:X) x)*y) (e1817 x y))
theorem e1862 [Identities X] (x y : X) : (L (b x y) x (b x (1:X))) = ((s (1:X) x)*y) :=
  (Eq.symm (e2 (K (b x (1:X)) x) (L (b x y) x (b x (1:X))) ((b x (1:X))*y) ((s (1:X) x)*y) (e1860 x y) (e1861 x y)))
theorem e1863 [Identities X] (x y : X) : (L ((b x (1:X))*y) x (b x (1:X))) = ((s (1:X) x)*(L y (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (b x (1:X)))) (e247 x y))) (e1862 x (L y (b x (1:X)) x)))
theorem e1864 [Identities X] (x y z : X) : (T (L ((b x (1:X))*(b (s (1:X) x) (s (y*z) y))) x (b x (1:X))) y) = ((T (s (1:X) x) y)*(L (b (T (s (1:X) x) y) z) (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e1863 x (b (s (1:X) x) (s (y*z) y)))))) (e1263 (s (1:X) x) y z (b x (1:X)) x))
theorem e1865 [Identities X] (x y z : X) : (T ((b x (1:X))*(x*(s (y*z) y))) y) = ((T (s (1:X) x) y)*(L (b (T (s (1:X) x) y) z) (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1859 x (s (y*z) y)))) (e1864 x y z))
theorem e1866 [Identities X] (x y z : X) : (T ((b x (1:X))*(x*(s (y*z) y))) y) = ((T (s (1:X) x) y)*(b (x*(T (s (1:X) x) y)) (x*z))) :=
  (Eq.trans (e1865 x y z) (congrArg (fun j : X => ((T (s (1:X) x) y)*j)) (e1847 x y z)))
theorem e1867 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(T (b x (1:X)) y)) = (x*(T (s (1:X) x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b x (1:X)) y))) (e145 x (1:X)))) (e1839 x y))
theorem e1868 [Identities X] (x y : X) : ((K x (b x (1:X)))*(y*(K (b x (1:X)) x))) = y :=
  (Eq.trans (e944 x (y*(K (b x (1:X)) x))) (e865 y x))
theorem e1869 [Identities X] (x y z : X) : (b ((K x (b x (1:X)))*y) ((K x (b x (1:X)))*z)) = (b y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e1571 (b y z) y x)) (e209 y z (K x (b x (1:X))))))
theorem e1870 [Identities X] (x y z : X) : (b ((K x (b x (1:X)))*y) z) = (b y (z*(K (b x (1:X)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K x (b x (1:X)))*y) j)) (e1868 x z))) (e1869 x y (z*(K (b x (1:X)) x))))
theorem e1871 [Identities X] (x y : X) : (b x (y*(K (b x (1:X)) x))) = (b (T x (b x (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e1457 x))) (e1870 x x y)))
theorem e1872 [Identities X] (x y : X) : (T (b x (1:X)) (T x y)) = (T (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1755 x y))) (e467 (1:X) x (T x y))))
theorem e1873 [Identities X] (x y : X) : (b (T x y) (s (T x y) x)) = (T (s (1:X) x) (T x y)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) x) (T x y)) (congrArg (fun j : X => (b (T x y) j)) (e104 x y))))
theorem e1874 [Identities X] (x y : X) : (K (T (s (1:X) x) (T x y)) (T x y)) = (x*(T (b x (1:X)) (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x y))) (e1873 x y))) (e122 (T x y) x))
theorem e1875 [Identities X] (x y : X) : (x*(T (b x (1:X)) (T x y))) = (K (b x (1:X)) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x y))) (e1755 x y))) (e1874 x y)))
theorem e1876 [Identities X] (x y : X) : (K (b x (1:X)) (T x y)) = (x*(T (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1872 x y))) (e1875 x y)))
theorem e1877 [Identities X] (x y : X) : (K (b x (1:X)) (T x y)) = ((b x (1:X))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1876 x y))) (e23 x (b x (1:X))))
theorem e1878 [Identities X] (x y : X) : (K (b x (1:X)) (T x y)) = (K (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (e27 x) (Eq.symm (e1877 x y))))
theorem e1879 [Identities X] (x y : X) : ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) = (b x (T x y)) :=
  (Eq.trans (e103 x y) (e1128 x y))
theorem e1880 [Identities X] (x y : X) : (b (x*(T (b x (1:X)) y)) (1:X)) = (b (T (b x (1:X)) y) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e1130 x y))) (e1244 (b x (1:X)) y))
theorem e1881 [Identities X] (x y z : X) : (b (T (b (b x y) (1:X)) z) (b (b x y) (1:X))) = (b (b x (y*(T (b y x) z))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e581 x y z))) (e1880 (b x y) z)))
theorem e1882 [Identities X] (x y : X) : (K (s (1:X) (s (1:X) x)) y) = (K x y) :=
  (Eq.trans (e1140 (s (1:X) x) y) (congrArg (fun j : X => (K j y)) (e97 (1:X) x)))
theorem e1883 [Identities X] (x y : X) : (L ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) x y) = (K (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) j y)) (e97 (1:X) x))) (e1139 (s (1:X) x) y))
theorem e1884 [Identities X] (x y : X) : (L (s (T x y) x) x y) = (K (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e103 x y))) (e1883 x y))
theorem e1885 [Identities X] (x y : X) : (L (s (T x y) x) x y) = (s (x*(K x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (Eq.symm (e516 x y)))) (e332 x (T x y) x y)))
theorem e1886 [Identities X] (x y : X) : (K (s (1:X) (s (1:X) x)) y) = (s (x*(K x y)) x) :=
  (Eq.trans (Eq.symm (e1884 x y)) (e1885 x y))
theorem e1887 [Identities X] (x y : X) : (T (K (s (1:X) (s (1:X) x)) y) x) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e1886 x y)))) (e53 x (K x y)))
theorem e1888 [Identities X] (x y : X) : (T (K x y) x) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1882 x y))) (e1887 x y))
theorem e1889 [Identities X] (x y : X) : (T (b (b (x*y) x) (1:X)) x) = (b (b (x*y) x) (K y x)) :=
  (Eq.symm (e117 (b (x*y) x) (T (b (b (x*y) x) (1:X)) x) (K y x) (Eq.symm (e1306 y x))))
theorem e1890 [Identities X] (x y : X) : (T (b (L (b x (1:X)) x y) (1:X)) y) = (b (b (y*x) y) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b j (1:X)) y)) (Eq.symm (e38 x y)))) (e1889 y x))
theorem e1891 (x y z : X) : (x*(b (b (s y x) y) z)) = z :=
  (Eq.trans (Eq.symm (e350 y x (b (b (s y x) y) z))) (e3 (b (s y x) y) z))
theorem e1892 (x y z : X) : ((L (b x (1:X)) x y)*(b (b (y*x) y) z)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x y)*(b (b j y) z))) (e349 y x))) (e1891 (L (b x (1:X)) x y) y z))
theorem e1893 [Identities X] (x y : X) : (K x y) = ((L (b x (1:X)) x y)*(T (b (L (b x (1:X)) x y) (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x y)*j)) (Eq.symm (e1890 x y)))) (e1892 x y (K x y))))
theorem e1894 [Identities X] (x y z : X) : (K (b x (s x (T (L (b y (1:X)) y x) z))) x) = (T (K y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e1893 y x)))) (e1114 (L (b y (1:X)) y x) x z)))
theorem e1895 [Identities X] (x y z : X) : (K (b x (s x (T (b y x) z))) x) = (T (K (b x y) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (s x (T j z))) x)) (e164 x y))) (e1894 x (b x y) z))

end AimBound.Cert
