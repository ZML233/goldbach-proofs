import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq003

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:1755. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e1896 [Identities X] (x y z : X) : (T (K (b x y) x) (b (b y x) z)) = (K (b x (s x (b (b (b y x) z) z))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (s x j)) x)) (e145 (b y x) z))) (e1895 x y (b (b y x) z))))
theorem e1897 [Identities X] (x y : X) : (K (b x (s x (T (b y x) (b x y)))) x) = (T (K (b x y) x) (b (b y x) (1:X))) :=
  (Eq.symm (Eq.trans (e1896 x y (1:X)) (congrArg (fun j : X => (K (b x (s x j)) x)) (Eq.symm (e852 y x)))))
theorem e1898 [Identities X] (x y : X) : (T (K (b x y) x) (b (b y x) (1:X))) = (T (K (b x y) x) (b x y)) :=
  (Eq.trans (Eq.symm (e1897 x y)) (e1895 x y (b x y)))
theorem e1899 [Identities X] (x y : X) : (T (K (b x (x*y)) x) (b x (x*y))) = (T (K y x) (b (b (x*y) x) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K j x) (b (b (x*y) x) (1:X)))) (e9 x y))) (e1898 x (x*y))))
theorem e1900 [Identities X] (x y : X) : (T (K x y) (b (b (y*x) y) (1:X))) = (T (K x y) (b y (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K j y) (b y (y*x)))) (e9 y x))) (e1899 y x)))
theorem e1901 [Identities X] (x y : X) : (T (K x y) (b (b (y*x) y) (1:X))) = (T (K x y) x) :=
  (Eq.trans (e1900 x y) (congrArg (fun j : X => (T (K x y) j)) (e9 y x)))
theorem e1902 [Identities X] (x y : X) : (s (b (b (x*y) x) (K y x)) (b (b (x*y) x) (1:X))) = ((b (x*y) x)*(T (b (b (x*y) x) (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (b (x*y) x) (1:X)))) (e1889 x y))) (e1129 (b (x*y) x) x))
theorem e1903 [Identities X] (x y : X) : (s (b (b (x*y) x) (K y x)) (b (b (x*y) x) (1:X))) = (K y x) :=
  (Eq.symm (Eq.trans (e1306 y x) (Eq.symm (e1902 x y))))
theorem e1904 [Identities X] (x y : X) : (b (b (b (x*y) x) (1:X)) (b (b (x*y) x) (K y x))) = (T (K y x) (b (b (x*y) x) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (b (x*y) x) (1:X)))) (e1903 x y))) (e43 (b (b (x*y) x) (K y x)) (b (b (x*y) x) (1:X)))))
theorem e1905 [Identities X] (x y : X) : (b (b (b (x*y) x) (1:X)) (b (b (x*y) x) (K y x))) = (T (K y x) y) :=
  (Eq.trans (e1904 x y) (e1901 y x))
theorem e1906 [Identities X] (x y : X) : (b (b (b (x*y) x) (1:X)) (b (b (x*y) x) (K y x))) = (K y x) :=
  (Eq.trans (e1905 x y) (e1888 y x))
theorem e1907 [Identities X] (x y : X) : (s x (b y (T y x))) = (x*(b (T y x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e1696 x y))) (e165 x (x*(b (T y x) y))))
theorem e1908 [Identities X] (x y : X) : (s x (b (b (b (x*y) x) (1:X)) (b (b (x*y) x) (K y x)))) = (x*(b (T (b (b (x*y) x) (1:X)) x) (b (b (x*y) x) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b (b (b (x*y) x) (1:X)) j))) (e1889 x y))) (e1907 x (b (b (x*y) x) (1:X))))
theorem e1909 [Identities X] (x y : X) : (x*(b (T (b (b (x*y) x) (1:X)) x) (b (b (x*y) x) (1:X)))) = (s x (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e1906 x y))) (e1908 x y)))
theorem e1910 [Identities X] (x y : X) : (x*(b (b (x*y) (x*(T (b x (x*y)) x))) (1:X))) = (s x (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1881 (x*y) x x))) (e1909 x y))
theorem e1911 [Identities X] (x y : X) : (x*(b (b (x*y) (x*(T y x))) (1:X))) = (s x (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (b (x*y) (x*(T j x))) (1:X)))) (e9 x y))) (e1910 x y))
theorem e1912 [Identities X] (x y : X) : (x*(b (b (x*y) (y*x)) (1:X))) = (s x (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (b (x*y) j) (1:X)))) (e23 x y))) (e1911 x y))
theorem e1913 [Identities X] (x y : X) : (x*(b (K y x) (1:X))) = (s x (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (1:X)))) (Eq.symm (e5 y x)))) (e1912 x y))
theorem e1914 (x y : X) : (s (x*y) (x*(K x y))) = (R y x (K x y)) :=
  (Eq.symm (Eq.trans (e48 y x (K x y)) (congrArg (fun j : X => (s j (x*(K x y)))) (e6 y x))))
theorem e1915 [Identities X] (x y z : X) : ((x*(K x y))*(T (b (x*(K x y)) (x*y)) z)) = ((T (R y x (K x y)) z)*(x*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j z)*(x*(K x y)))) (e1914 x y))) (e100 (x*y) (x*(K x y)) z)))
theorem e1916 [Identities X] (x y z : X) : ((x*(K x y))*(T (b (x*(K x y)) (x*y)) z)) = (((T y z)*x)*(K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1915 x y z))) (e359 y x (K x y) z))
theorem e1917 [Identities X] (x y z : X) : (x*((K x y)*(T (b (K x y) y) z))) = (((T y z)*x)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1916 x y z)) (e257 x (K x y) y z)))
theorem e1918 [Identities X] (x y : X) : (((T x (K y x))*y)*(K y x)) = (y*((b (K y x) x)*(K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e23 (K y x) (b (K y x) x)))) (e1917 y x (K y x))))
theorem e1919 [Identities X] (x y : X) : (x*((b (K x y) y)*(K x y))) = ((y*x)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*(K x y))) (e1070 y x))) (e1918 y x)))
theorem e1920 [Identities X] (x y : X) : ((b (K x y) y)*(K x y)) = y :=
  (e2 x y ((y*x)*(K x y)) ((b (K x y) y)*(K x y)) (Eq.symm (e6 y x)) (e1919 x y))
theorem e1921 [Identities X] (x y : X) : (s x (K y x)) = (b (K y x) x) :=
  (e19 (b (K y x) x) (K y x) x (e1920 y x))
theorem e1922 [Identities X] (x y : X) : (x*(b (K y x) (1:X))) = (b (K y x) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1913 x y))) (e1921 x y))
theorem e1923 [Identities X] (x y z : X) : (b (K x y) y) = (y*z) → (b (K x y) (1:X)) = z :=
  fun h1 => (e24 y (b (K x y) (1:X)) z (Eq.trans (e1922 y x) h1))
theorem e1924 [Identities X] (x y : X) : (K (b x (s x y)) x) = (b (T x (b y (1:X))) x) :=
  (Eq.trans (e122 x y) (Eq.symm (e1739 x y)))
theorem e1925 [Identities X] (x y : X) : (b (K (b x (s x y)) x) x) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e1924 x y)))) (e1745 x (b y (1:X))))
theorem e1926 [Identities X] (x y : X) : (T x (b (b y x) (1:X))) = (b (K (b x y) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (b x j) x) x)) (e165 x y))) (e1925 x (b y x))))
theorem e1927 [Identities X] (x y : X) : (T x (b (b y x) (1:X))) = (x*(K x (s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K x (s j x)))) (e165 x y))) (e1625 x (b y x))))
theorem e1928 [Identities X] (x y : X) : (b (K (b x y) x) x) = (x*(K x (s y x))) :=
  (Eq.trans (Eq.symm (e1926 x y)) (e1927 x y))
theorem e1929 [Identities X] (x y : X) : (b (K (b x y) x) (1:X)) = (K x (s y x)) :=
  (e1923 (b x y) x (K x (s y x)) (e1928 x y))
theorem e1930 [Identities X] (x y : X) : (K x (s (x*y) x)) = (b (K y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K j x) (1:X))) (e9 x y))) (e1929 x (x*y))))
theorem e1931 [Identities X] (x y : X) : (b (K (T x y) y) (1:X)) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y j)) (e65 y x))) (e1930 y (T x y))))
theorem e1932 [Identities X] (x y : X) : (b x (b (K y x) x)) = (b (K y x) (1:X)) :=
  (e117 x (b (K y x) (1:X)) (b (K y x) x) (e1922 x y))
theorem e1933 [Identities X] (x y : X) : (T x (T (b (L (b y (1:X)) y x) (1:X)) x)) = (b (K y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e1893 y x)))) (e1748 (L (b y (1:X)) y x) x)))
theorem e1934 [Identities X] (x y z : X) : (s ((T x y)*z) ((b x (T x y))*z)) = x :=
  (e19 x ((b x (T x y))*z) ((T x y)*z) (e1649 x y z))
theorem e1935 [Identities X] (x y z : X) : (R x (b x (T x y)) z) = x :=
  (Eq.trans (e1386 x (T x y) z) (e1934 x y z))
theorem e1936 [Identities X] (x y z : X) : (R x (b x (b (K y x) x)) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b x j) z)) (e1933 x y))) (e1935 x (T (b (L (b y (1:X)) y x) (1:X)) x) z))
theorem e1937 [Identities X] (x y z : X) : (R x (b (K y x) (1:X)) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j z)) (e1932 x y))) (e1936 x y z))
theorem e1938 [Identities X] (x y z : X) : (R x (K x y) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j z)) (e1931 y x))) (e1937 x (T y x) z))
theorem e1939 [Identities X] (x y : X) : (R (s (1:X) x) (K (b x (1:X)) x) y) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s (1:X) x) j y)) (e148 x))) (e1938 (s (1:X) x) (s (1:X) (s (1:X) x)) y))
theorem e1940 [Identities X] (x y z : X) : (R ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) (K (b x (1:X)) x) z) = ((s (1:X) x)*(T (b (R (s (1:X) x) (K (b x (1:X)) x) z) (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b (R (s (1:X) x) (K (b x (1:X)) x) z) (1:X)) y))) (e1939 x z))) (e1502 (s (1:X) x) (K (b x (1:X)) x) z y)))
theorem e1941 [Identities X] (x y z : X) : (R ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) (K (b x (1:X)) x) z) = ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) :=
  (Eq.trans (e1940 x y z) (congrArg (fun j : X => ((s (1:X) x)*(T (b j (1:X)) y))) (e1939 x z)))
theorem e1942 [Identities X] (x y z : X) : (R ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) (K (b x (1:X)) x) z) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1941 x y z))) (e1879 x y))
theorem e1943 [Identities X] (x y z : X) : (R (b x (T x y)) (K (b x (1:X)) x) z) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (K (b x (1:X)) x) z)) (e1879 x y))) (e1942 x y z))
theorem e1944 (x y z : X) : (b (R (x*y) (K y x) z) ((y*x)*z)) = ((K y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*y) (K y x) z) (j*z))) (e6 x y))) (e809 (x*y) (K y x) z))
theorem e1945 [Identities X] (x y z : X) : (b (R (b x (T x y)) (K (b x (1:X)) (T x y)) z) (((b x (1:X))*(T x y))*z)) = ((K (b x (1:X)) (T x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j (K (b x (1:X)) (T x y)) z) (((b x (1:X))*(T x y))*z))) (e460 x y))) (e1944 (T x y) (b x (1:X)) z))
theorem e1946 [Identities X] (x y z : X) : (b (R (b x (T x y)) (K (b x (1:X)) x) z) (((b x (1:X))*(T x y))*z)) = ((K (b x (1:X)) (T x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (b x (T x y)) j z) (((b x (1:X))*(T x y))*z))) (e1878 x y))) (e1945 x y z))
theorem e1947 [Identities X] (x y z : X) : (b (b x (T x y)) (((b x (1:X))*(T x y))*z)) = ((K (b x (1:X)) (T x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((b x (1:X))*(T x y))*z))) (e1943 x y z))) (e1946 x y z))
theorem e1948 [Identities X] (x y z : X) : (b (b x (T x y)) (((b x (1:X))*(T x y))*z)) = ((K (b x (1:X)) x)*z) :=
  (Eq.trans (e1947 x y z) (congrArg (fun j : X => (j*z)) (e1878 x y)))
theorem e1949 [Identities X] (x y z : X) : ((b x (T x y))*((K (b x (1:X)) x)*z)) = (((b x (1:X))*(T x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T x y))*j)) (e1948 x y z))) (e3 (b x (T x y)) (((b x (1:X))*(T x y))*z)))
theorem e1950 [Identities X] (x y z : X) : ((b x (T x y))*(z*(K (b x (1:X)) x))) = (((b x (1:X))*(T x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T x y))*j)) (e579 x z))) (e1949 x y z))
theorem e1951 [Identities X] (x y z : X) : ((T x y)*(b x (z*(K (b x (1:X)) x)))) = (((b x (1:X))*(T x y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e1950 x y z)) (e1780 x y (z*(K (b x (1:X)) x)))))
theorem e1952 [Identities X] (x y z : X) : ((T x y)*(b (T x (b x (1:X))) z)) = (((b x (1:X))*(T x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e1871 x z))) (e1951 x y z))
theorem e1953 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*y) = z → ((K x (b x (1:X)))*z) = y :=
  fun h1 => (e24 (K (b x (1:X)) x) ((K x (b x (1:X)))*z) y (Eq.trans (e1585 x z) (Eq.symm h1)))
theorem e1954 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(b x y)) = (b (b (b x (1:X)) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) (1:X)) j)) (e3 x y))) (e1849 x (b x y))))
theorem e1955 [Identities X] (x y : X) : ((K x (b x (1:X)))*(b (b (b x (1:X)) (1:X)) y)) = (b x y) :=
  (e1953 x (b x y) (b (b (b x (1:X)) (1:X)) y) (e1954 x y))
theorem e1956 [Identities X] (x y z : X) : (b (b x y) ((K x (b x (1:X)))*z)) = (b (b (b (b x (1:X)) (1:X)) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x (b x (1:X)))*z))) (e1955 x y))) (e1869 x (b (b (b x (1:X)) (1:X)) y) z))
theorem e1957 [Identities X] (x y : X) : ((b x (1:X))*((K x (b x (1:X)))*(b (b x (1:X)) y))) = ((K (b (b x (1:X)) (1:X)) (b x (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*(b (b x (1:X)) y)))) (e568 x))) (e1193 (b x (1:X)) y))
theorem e1958 [Identities X] (x y : X) : ((b x (1:X))*((K x (b x (1:X)))*(b (b x (1:X)) y))) = ((K x (b x (1:X)))*y) :=
  (Eq.trans (e1957 x y) (congrArg (fun j : X => (j*y)) (e568 x)))
theorem e1959 [Identities X] (x y : X) : (b (b x (1:X)) ((K x (b x (1:X)))*y)) = ((K x (b x (1:X)))*(b (b x (1:X)) y)) :=
  (e117 (b x (1:X)) ((K x (b x (1:X)))*(b (b x (1:X)) y)) ((K x (b x (1:X)))*y) (e1958 x y))
theorem e1960 [Identities X] (x y z : X) : (x*(K (b y (1:X)) y)) = z → ((K y (b y (1:X)))*z) = x :=
  fun h1 => (e1581 y ((K y (b y (1:X)))*z) x (Eq.trans (e1585 y z) (Eq.symm h1)))
theorem e1961 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(y*(K x (b x (1:X))))) = y :=
  (Eq.symm (e16 ((K (b x (1:X)) x)*(y*(K x (b x (1:X))))) (b (b x (1:X)) (1:X)) ((y*(K x (b x (1:X))))*x) y (e1583 x (y*(K x (b x (1:X))))) (Eq.symm (e864 y x))))
theorem e1962 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*y) = z → (z*(K x (b x (1:X)))) = y :=
  fun h1 => (e24 (K (b x (1:X)) x) (z*(K x (b x (1:X)))) y (Eq.trans (e1961 x z) (Eq.symm h1)))
theorem e1963 [Identities X] (x y : X) : ((K x (b x (1:X)))*((K (b x (1:X)) x)*y)) = y :=
  (Eq.trans (e944 x ((K (b x (1:X)) x)*y)) (e1584 x y))
theorem e1964 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*y)) = ((s (1:X) (s (1:X) x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s (1:X) x))*j)) (e1963 x y))) (e1469 x ((K (b x (1:X)) x)*y))))
theorem e1965 [Identities X] (x y z : X) : ((T x y)*((K (b x (1:X)) x)*z)) = ((s (1:X) (s (1:X) (T x y)))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(j*z))) (e1121 x y))) (e1964 (T x y) z))
theorem e1966 [Identities X] (x y z : X) : ((T x y)*((K (b x (1:X)) x)*z)) = ((T (s (1:X) (s (1:X) x)) y)*z) :=
  (Eq.trans (e1965 x y z) (congrArg (fun j : X => (j*z)) (e1124 x y)))
theorem e1967 [Identities X] (x y z : X) : (s ((T (s (1:X) (s (1:X) x)) y)*z) ((K (b x (1:X)) x)*z)) = (T x y) :=
  (e19 (T x y) ((K (b x (1:X)) x)*z) ((T (s (1:X) (s (1:X) x)) y)*z) (e1966 x y z))
theorem e1968 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b (T (s (1:X) (s (1:X) x)) y) z)) = (b (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e1967 x y (b (T (s (1:X) (s (1:X) x)) y) z)))) (e1772 (T (s (1:X) (s (1:X) x)) y) z ((K (b x (1:X)) x)*(b (T (s (1:X) (s (1:X) x)) y) z)))))
theorem e1969 [Identities X] (x y z : X) : ((b (T x y) z)*(K x (b x (1:X)))) = (b (T (s (1:X) (s (1:X) x)) y) z) :=
  (e1962 x (b (T (s (1:X) (s (1:X) x)) y) z) (b (T x y) z) (e1968 x y z))
theorem e1970 [Identities X] (x y z : X) : ((b (T (b x (1:X)) y) z)*(K (b x (1:X)) x)) = (b (T (s (1:X) (s (1:X) (b x (1:X)))) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T (b x (1:X)) y) z)*j)) (e374 x))) (e1969 (b x (1:X)) y z))
theorem e1971 [Identities X] (x y z : X) : ((b (T (b x (1:X)) y) z)*(K (b x (1:X)) x)) = (b (T (s (1:X) x) y) z) :=
  (Eq.trans (e1970 x y z) (congrArg (fun j : X => (b (T (s (1:X) j) y) z)) (e165 (1:X) x)))
theorem e1972 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(b (T (s (1:X) x) y) z)) = (b (T (b x (1:X)) y) z) :=
  (e1960 (b (T (b x (1:X)) y) z) x (b (T (s (1:X) x) y) z) (e1971 x y z))
theorem e1973 [Identities X] (x y z : X) : (b (T (b x (1:X)) y) ((T (s (1:X) x) y)*z)) = ((K x (b x (1:X)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*j)) (e9 (T (s (1:X) x) y) z))) (e1972 x y ((T (s (1:X) x) y)*z))))
theorem e1974 [Identities X] (x y z : X) : ((T (b x (1:X)) y)*((K x (b x (1:X)))*z)) = ((T (s (1:X) x) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) y)*j)) (e1973 x y z))) (e3 (T (b x (1:X)) y) ((T (s (1:X) x) y)*z)))
theorem e1975 [Identities X] (x y z : X) : ((T (b x (1:X)) y)*(b (b x (1:X)) ((K x (b x (1:X)))*z))) = ((T (s (1:X) x) y)*(b (b x (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) y)*j)) (Eq.symm (e1959 x z)))) (e1974 x y (b (b x (1:X)) z)))
theorem e1976 [Identities X] (x y z : X) : ((T (b x (1:X)) y)*(b (b (b (b x (1:X)) (1:X)) (1:X)) z)) = ((T (s (1:X) x) y)*(b (b x (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) y)*j)) (e1956 x (1:X) z))) (e1975 x y z))
theorem e1977 [Identities X] (x y z : X) : ((T (b x (1:X)) y)*(b (T (b x (1:X)) (b (b x (1:X)) (1:X))) z)) = ((T (s (1:X) x) y)*(b (b x (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) y)*(b j z))) (Eq.symm (e145 (b x (1:X)) (1:X))))) (e1976 x y z))
theorem e1978 [Identities X] (x y z : X) : (((b (b x (1:X)) (1:X))*(T (b x (1:X)) y))*z) = ((T (s (1:X) x) y)*(b (b x (1:X)) z)) :=
  (Eq.trans (Eq.symm (e1952 (b x (1:X)) y z)) (e1977 x y z))
theorem e1979 [Identities X] (x y z : X) : ((T (s (1:X) x) y)*(b (b x (1:X)) z)) = ((x*(T (s (1:X) x) y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e1867 x y))) (e1978 x y z)))
theorem e1980 [Identities X] (x y : X) : ((s (1:X) x)*(b (b x (1:X)) y)) = ((K x (b x (1:X)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*j)) (e3 (b x (1:X)) y))) (e1817 x (b (b x (1:X)) y))))
theorem e1981 [Identities X] (x y z : X) : ((s x y)*((b y x)*z)) = ((b y x)*((s x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(j*z))) (e43 x y))) (e157 x y z))
theorem e1982 [Identities X] (x y z : X) : (b (b x y) ((s y x)*z)) = ((s y x)*(b (b x y) z)) :=
  (e874 (s y x) (b x y) z (b x y) ((s y x)*(b (b x y) z)) (e1981 y x (b (b x y) z)))
theorem e1983 [Identities X] (x y : X) : (b (b x (1:X)) ((s (1:X) x)*y)) = ((K x (b x (1:X)))*y) :=
  (Eq.trans (e1982 x (1:X) y) (e1980 x y))
theorem e1984 [Identities X] (x y : X) : ((K x (b x (1:X)))*(b (s (1:X) x) y)) = (b (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e3 (s (1:X) x) y))) (e1983 x (b (s (1:X) x) y))))
theorem e1985 [Identities X] (x y z : X) : ((T (s (1:X) x) y)*(b (s (1:X) x) z)) = ((T (b x (1:X)) y)*(b (b x (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) y)*j)) (e1984 x z))) (e1974 x y (b (s (1:X) x) z))))
theorem e1986 [Identities X] (x y z : X) : ((s (1:X) x)*((T (b x (1:X)) y)*(b (b x (1:X)) z))) = ((T (s (1:X) x) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e1985 x y z))) (e1779 (s (1:X) x) y z))
theorem e1987 [Identities X] (x y z : X) : ((b x (1:X))*((T (s (1:X) x) y)*(b (b x (1:X)) z))) = ((T (s (1:X) x) y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e1986 x y z)) (e1815 x y (b (b x (1:X)) z))))
theorem e1988 [Identities X] (x y z : X) : (s ((T (s (1:X) x) y)*z) ((T (s (1:X) x) y)*(b (b x (1:X)) z))) = (b x (1:X)) :=
  (e19 (b x (1:X)) ((T (s (1:X) x) y)*(b (b x (1:X)) z)) ((T (s (1:X) x) y)*z) (e1987 x y z))
theorem e1989 [Identities X] (x y z : X) : (s ((T (s (1:X) x) y)*z) ((x*(T (s (1:X) x) y))*z)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((T (s (1:X) x) y)*z) j)) (e1979 x y z))) (e1988 x y z))
theorem e1990 [Identities X] (x y z : X) : ((T (s (1:X) x) y)*(b (x*(T (s (1:X) x) y)) z)) = ((b x (1:X))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e1989 x y (b (x*(T (s (1:X) x) y)) z)))) (e638 ((T (s (1:X) x) y)*(b (x*(T (s (1:X) x) y)) z)) (x*(T (s (1:X) x) y)) z)))
theorem e1991 [Identities X] (x y z : X) : (T ((b x (1:X))*(x*(s (y*z) y))) y) = ((b x (1:X))*(x*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1866 x y z))) (e1990 x y (x*z)))
theorem e1992 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(L y x (s (1:X) x))) = ((b x (1:X))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e31 x y))) (e1861 x (x*y)))
theorem e1993 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(s (y*((s (1:X) x)*z)) y)) = ((b x (1:X))*(x*(s (y*(b x z)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e429 y x z))) (e1992 x (s (y*(b x z)) y)))
theorem e1994 [Identities X] (x y z : X) : (T ((K (b x (1:X)) x)*(s y z)) z) = (b z ((K (b x (1:X)) x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e1578 x y z))) (e43 ((K (b x (1:X)) x)*y) z))
theorem e1995 [Identities X] (x y z : X) : (T ((b x (1:X))*(x*(s (y*(b x z)) y))) y) = (b y ((K (b x (1:X)) x)*(y*((s (1:X) x)*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1993 x y z))) (e1994 x (y*((s (1:X) x)*z)) y))
theorem e1996 [Identities X] (x y z : X) : (b (x*(K y (b y (1:X)))) (x*((s (1:X) y)*z))) = (L ((b y (1:X))*z) (K y (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (e30 ((b y (1:X))*z) (K y (b y (1:X))) x) (congrArg (fun j : X => (b (x*(K y (b y (1:X)))) (x*j))) (e1817 y z))))
theorem e1997 [Identities X] (x y z : X) : (b ((K (b x (1:X)) x)*y) ((K (b x (1:X)) x)*z)) = (b y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e1572 (b y z) y x)) (e209 y z (K (b x (1:X)) x))))
theorem e1998 [Identities X] (x y z : X) : (b (x*(K y (b y (1:X)))) z) = (b x ((K (b y (1:X)) y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K (b y (1:X)) y)*z))) (e1961 y x))) (e1997 y (x*(K y (b y (1:X)))) z)))
theorem e1999 [Identities X] (x y z : X) : (b x ((K (b y (1:X)) y)*(x*((s (1:X) y)*z)))) = (L ((b y (1:X))*z) (K y (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1996 x y z)) (e1998 x y (x*((s (1:X) y)*z)))))
theorem e2000 [Identities X] (x y z : X) : (T ((b x (1:X))*(x*(s (y*(b x z)) y))) y) = (L ((b x (1:X))*z) (K x (b x (1:X))) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1995 x y z))) (e1999 y x z))
theorem e2001 [Identities X] (x y z : X) : (L ((b x (1:X))*y) (K x (b x (1:X))) z) = ((b x (1:X))*(x*(b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1991 x z (b x y))) (e2000 x z y)))
theorem e2002 [Identities X] (x y z : X) : (L ((b x (1:X))*y) (K x (b x (1:X))) z) = ((b x (1:X))*y) :=
  (Eq.trans (e2001 x y z) (congrArg (fun j : X => ((b x (1:X))*j)) (e3 x y)))
theorem e2003 [Identities X] (x y z : X) : (s (x*((s (1:X) y)*z)) (L ((b y (1:X))*z) (K y (b y (1:X))) x)) = (x*(K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (L ((b y (1:X))*z) (K y (b y (1:X))) x))) (e1817 y z))) (e1576 x (K y (b y (1:X))) ((b y (1:X))*z)))
theorem e2004 [Identities X] (x y z : X) : (s (x*((s (1:X) y)*z)) ((b y (1:X))*z)) = (x*(K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*((s (1:X) y)*z)) j)) (e2002 y z x))) (e2003 x y z))
theorem e2005 [Identities X] (x y z : X) : (s ((x*(K (b y (1:X)) y))*((s (1:X) y)*z)) ((b y (1:X))*z)) = (R x (K (b y (1:X)) y) ((s (1:X) y)*z)) :=
  (Eq.symm (Eq.trans (e48 x (K (b y (1:X)) y) ((s (1:X) y)*z)) (congrArg (fun j : X => (s ((x*(K (b y (1:X)) y))*((s (1:X) y)*z)) j)) (e1861 y z))))
theorem e2006 [Identities X] (x y z : X) : (s ((K (b x (1:X)) x)*(y*((s (1:X) x)*z))) ((b x (1:X))*z)) = (R y (K (b x (1:X)) x) ((s (1:X) x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((b x (1:X))*z))) (e1797 y x ((s (1:X) x)*z)))) (e2005 y x z))
theorem e2007 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(s (y*((s (1:X) x)*z)) ((b x (1:X))*z))) = (R y (K (b x (1:X)) x) ((s (1:X) x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2006 x y z)) (e1578 x (y*((s (1:X) x)*z)) ((b x (1:X))*z))))
theorem e2008 [Identities X] (x y z : X) : (R x (K (b y (1:X)) y) ((s (1:X) y)*z)) = ((K (b y (1:X)) y)*(x*(K y (b y (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b y (1:X)) y)*j)) (e2004 x y z))) (e2007 y x z)))
theorem e2009 [Identities X] (x y z : X) : (R x (K (b y (1:X)) y) ((s (1:X) y)*z)) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e2008 x y z))) (e1961 y x))
theorem e2010 [Identities X] (x y z : X) : (R x (K (b y (1:X)) y) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K (b y (1:X)) y) j)) (e3 (s (1:X) y) z))) (e2009 x y (b (s (1:X) y) z)))
theorem e2011 [Identities X] (x y z : X) : (s ((K x (b x (1:X)))*(y*z)) ((K x (b x (1:X)))*z)) = (R y (K x (b x (1:X))) z) :=
  (Eq.symm (Eq.trans (e48 y (K x (b x (1:X))) z) (congrArg (fun j : X => (s j ((K x (b x (1:X)))*z))) (e1816 y x z))))
theorem e2012 [Identities X] (x y z : X) : (s ((x*y)*(K z (b z (1:X)))) ((K z (b z (1:X)))*y)) = (R x y (K z (b z (1:X)))) :=
  (Eq.symm (Eq.trans (e48 x y (K z (b z (1:X)))) (congrArg (fun j : X => (s ((x*y)*(K z (b z (1:X)))) j)) (Eq.symm (e944 z y)))))
theorem e2013 [Identities X] (x y z : X) : (s ((K x (b x (1:X)))*(y*z)) ((K x (b x (1:X)))*z)) = (R y z (K x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K x (b x (1:X)))*z))) (Eq.symm (e944 x (y*z))))) (e2012 y z x))
theorem e2014 [Identities X] (x y z : X) : (R x (K y (b y (1:X))) z) = (R x z (K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (e2011 y x z)) (e2013 y x z))
theorem e2015 [Identities X] (x y z : X) : (R x y (K (b z (1:X)) (b (b z (1:X)) (1:X)))) = (R x (K (b z (1:X)) z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j y)) (e374 z))) (e2014 x (b z (1:X)) y)))
theorem e2016 [Identities X] (x y z : X) : (R x (K (b y (1:X)) y) z) = (R x z (K (b y (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x z j)) (e374 y))) (e2015 x z y)))
theorem e2017 [Identities X] (x y z : X) : (R x y (K (b z (1:X)) z)) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e2010 x z y)) (e2016 x z y)))
theorem e2018 [Identities X] (x y z : X) : (R x y (K z (b z (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e730 (1:X) z))) (e2017 x y (s (1:X) z)))
theorem e2019 (x y z : X) : (b (x*y) ((z*x)*y)) = (T (R z x y) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*y))) (Eq.symm (e48 z x y)))) (e43 ((z*x)*y) (x*y))))
theorem e2020 [Identities X] (x y z : X) : (b (x*y) ((z*x)*y)) = (R (T z (x*y)) x y) :=
  (Eq.symm (Eq.trans (e55 z (x*y) x y) (Eq.symm (e2019 x y z))))
theorem e2021 [Identities X] (x y z : X) : (b ((K x (b x (1:X)))*y) ((z*y)*(K x (b x (1:X))))) = (R (T z (y*(K x (b x (1:X))))) y (K x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((z*y)*(K x (b x (1:X)))))) (Eq.symm (e944 x y)))) (e2020 y (K x (b x (1:X))) z))
theorem e2022 [Identities X] (x y z : X) : (b ((K x (b x (1:X)))*y) ((z*y)*(K x (b x (1:X))))) = (L (T z y) y (K x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K x (b x (1:X)))*y) j)) (e944 x (z*y)))) (e151 (K x (b x (1:X))) y z))
theorem e2023 [Identities X] (x y z : X) : (R (T x (y*(K z (b z (1:X))))) y (K z (b z (1:X)))) = (L (T x y) y (K z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (e2021 z y x)) (e2022 z y x))
theorem e2024 [Identities X] (x y z : X) : (R (T x (y*(K z (b z (1:X))))) y (K z (b z (1:X)))) = (T x y) :=
  (Eq.trans (e2023 x y z) (e1571 (T x y) y z))
theorem e2025 [Identities X] (x y z : X) : (T x (y*(K z (b z (1:X))))) = (T x y) :=
  (Eq.trans (Eq.symm (e2018 (T x (y*(K z (b z (1:X))))) y z)) (e2024 x y z))
theorem e2026 [Identities X] (x y z : X) : (T x (y*(K (b z (1:X)) z))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e374 z))) (e2025 x y (b z (1:X))))
theorem e2027 [Identities X] (x y z : X) : (T x (s y (s (1:X) z))) = (T x (s y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e723 y z))) (e2026 x (s y (b z (1:X))) z))
theorem e2028 [Identities X] (x y z : X) : (b (b x (T x y)) z) = (x*(b (T x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (T x y)) j)) (e1708 z x y))) (e1268 x y z))
theorem e2029 [Identities X] (x y z : X) : ((b (T x y) x)*z) = (x*(b (T x y) z)) :=
  (Eq.trans (Eq.symm (e1776 x y z)) (e2028 x y z))
theorem e2030 [Identities X] (x y z : X) : ((s x y)*((T (s x y) z)*y)) = ((T (s x y) z)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x y) z)*j)) (e17 x y))) (e156 (s x y) z y)))
theorem e2031 [Identities X] (x y z : X) : ((s x y)*(y*(T (b y x) z))) = ((T (s x y) z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e100 x y z))) (e2030 x y z))
theorem e2032 [Identities X] (x y z : X) : ((b (T x (s y z)) x)*y) = (z*(T (b z y) x)) :=
  (e2 (s y z) (z*(T (b z y) x)) ((T (s y z) x)*y) ((b (T x (s y z)) x)*y) (e2031 y z x) (e1742 (s y z) x y))
theorem e2033 [Identities X] (x y z : X) : (x*(K (b y (s y (b x z))) y)) = ((b (T y (s x z)) y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2032 y x z))) (e255 z x y)))
theorem e2034 [Identities X] (x y z : X) : (s (T (x*y) z) y) = (x*(K (b z (s z (b x (s (1:X) y)))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e255 (s (1:X) y) x z)) (e102 y x z)))
theorem e2035 [Identities X] (x y z : X) : ((s x y)*(K (b z (s z (b (s x y) (s (1:X) y)))) z)) = (s (T x z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j z) y)) (e17 x y))) (e2034 (s x y) y z)))
theorem e2036 [Identities X] (x y z : X) : ((b (T x (s (s y z) (s (1:X) z))) x)*(s y z)) = (s (T y x) z) :=
  (Eq.trans (Eq.symm (e2033 (s y z) x (s (1:X) z))) (e2035 y z x))
theorem e2037 [Identities X] (x y z : X) : (x*(b (T x (s (s y z) (s (1:X) z))) (s y z))) = (s (T y x) z) :=
  (Eq.trans (Eq.symm (e2029 x (s (s y z) (s (1:X) z)) (s y z))) (e2036 x y z))
theorem e2038 [Identities X] (x y z : X) : (x*(b (T x (s (s y z) (b z (1:X)))) (s y z))) = (s (T y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (s y z)))) (e2027 x (s y z) z))) (e2037 x y z))
theorem e2039 [Identities X] (x y z : X) : (x*(T (b x y) z)) = (z*(b (T z (s y x)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2029 z (s y x) y)) (e2032 z y x)))
theorem e2040 [Identities X] (x y z : X) : (b x (T (x*y) z)) = (z*(b (T z (s y (b x (1:X)))) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2039 (b x (1:X)) y z)) (e248 x y z)))
theorem e2041 [Identities X] (x y z : X) : (b x (T (x*(s y x)) z)) = (s (T y z) x) :=
  (Eq.trans (e2040 x (s y x) z) (e2038 z y x))
theorem e2042 [Identities X] (x y z : X) : (s (T (x*y) z) y) = (b y (T (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y (T (y*j) z))) (e15 x y))) (e2041 y (x*y) z)))
theorem e2043 [Identities X] (x y z : X) : (s (T ((b x y)*x) z) x) = (b x (T y z)) :=
  (Eq.trans (e2042 (b x y) x z) (congrArg (fun j : X => (b x (T j z))) (e3 x y)))
theorem e2044 [Identities X] (x y z : X) : (T ((b x y)*x) z) = ((b x (T y z))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2043 x y z))) (e17 (T ((b x y)*x) z) x)))
theorem e2045 [Identities X] (x y : X) : (T ((b x y)*x) y) = ((b x y)*x) :=
  (Eq.trans (e2044 x y y) (congrArg (fun j : X => ((b x j)*x)) (e14 y)))
theorem e2046 [Identities X] (x y z : X) : ((b x (T (x*(s y z)) z))*z) = ((b x (1:X))*((b z (b (b x (1:X)) y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e23 z (b z (b (b x (1:X)) y))))) (e1237 x z y z)))
theorem e2047 [Identities X] (x y : X) : (T ((b x y)*x) x) = ((b x (T y x))*x) :=
  (Eq.trans (Eq.symm (e364 x y)) (e23 x (b x (T y x))))
theorem e2048 [Identities X] (x y : X) : (T ((b x (x*(s y x)))*x) x) = ((b x (1:X))*((b x (b (b x (1:X)) y))*x)) :=
  (Eq.trans (e2047 x (x*(s y x))) (e2046 x y x))
theorem e2049 [Identities X] (x y : X) : (T x y) = ((b y (1:X))*((b y (b (b y (1:X)) x))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e738 y x y))) (e2048 y x))
theorem e2050 [Identities X] (x y : X) : ((b x (1:X))*((b x y)*x)) = (T ((b x (1:X))*y) x) :=
  (Eq.symm (Eq.trans (e2049 ((b x (1:X))*y) x) (congrArg (fun j : X => ((b x (1:X))*((b x j)*x))) (e9 (b x (1:X)) y))))
theorem e2051 [Identities X] (x y : X) : (((b x (1:X))*y)*(K x (b x (1:X)))) = ((s (1:X) x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1817 x y)) (e944 x ((b x (1:X))*y))))
theorem e2052 [Identities X] (x y : X) : (T x ((s (1:X) x)*y)) = (T x ((b x (1:X))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2051 x y))) (e903 x ((b x (1:X))*y)))
theorem e2053 [Identities X] (x y : X) : (x*(b (T x (R y (b y (1:X)) x)) x)) = (b (b y (s (x*y) x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1674 x y))) (e1269 x (R y (b y (1:X)) x))))
theorem e2054 [Identities X] (x y : X) : (b (b x (s (y*x) y)) y) = (y*(b (s (y*x) y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1694 y x))) (e2053 y x)))
theorem e2055 [Identities X] (x y : X) : (x*(b (s (x*(T y x)) x) (T y x))) = (b (b (T y x) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (T y x) j) x)) (e65 x y))) (e2054 (T y x) x)))
theorem e2056 [Identities X] (x y : X) : (b (b (T x y) x) y) = (y*(b x (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(b j (T x y)))) (e65 y x))) (e2055 y x)))
theorem e2057 [Identities X] (x y : X) : ((b (T x y) x)*(y*(b x (T x y)))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) x)*j)) (e2056 x y))) (e3 (b (T x y) x) y))
theorem e2058 [Identities X] (x y : X) : ((b (T x y) x)*(s (x*y) x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) x)*j)) (e1618 y x))) (e2057 x y))
theorem e2059 [Identities X] (x y z u : X) : (x*(L (b x (y*x)) z u)) = ((L y z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j z u))) (e13 y x))) (e77 x y z u))
theorem e2060 [Identities X] (x y : X) : (x*((s (1:X) x)*(y*x))) = ((L y x (b x (1:X)))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1862 x (y*x)))) (e2059 x y x (b x (1:X))))
theorem e2061 [Identities X] (x y : X) : ((b (s (x*y) x) y)*(s (x*y) x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s (x*y) x) y)*j)) (e1163 x y))) (e3 (b (s (x*y) x) y) y))
theorem e2062 [Identities X] (x y : X) : ((b (s ((L x y (b y (1:X)))*y) y) ((s (1:X) y)*(x*y)))*(s (y*((s (1:X) y)*(x*y))) y)) = ((s (1:X) y)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s j y) ((s (1:X) y)*(x*y)))*(s (y*((s (1:X) y)*(x*y))) y))) (e2060 y x))) (e2061 y ((s (1:X) y)*(x*y))))
theorem e2063 [Identities X] (x y : X) : ((b (L x y (b y (1:X))) ((s (1:X) y)*(x*y)))*(s (y*((s (1:X) y)*(x*y))) y)) = ((s (1:X) y)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j ((s (1:X) y)*(x*y)))*(s (y*((s (1:X) y)*(x*y))) y))) (e15 (L x y (b y (1:X))) y))) (e2062 x y))
theorem e2064 [Identities X] (x y : X) : (b (L x y (b y (1:X))) ((s (1:X) y)*(x*y))) = (b (T y ((s (1:X) y)*(x*y))) y) :=
  (e16 (b (T y ((s (1:X) y)*(x*y))) y) (s (y*((s (1:X) y)*(x*y))) y) ((s (1:X) y)*(x*y)) (b (L x y (b y (1:X))) ((s (1:X) y)*(x*y))) (e2058 y ((s (1:X) y)*(x*y))) (e2063 x y))
theorem e2065 [Identities X] (x y z : X) : (L x y (s (1:X) z)) = (L x y (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e46 z))) (e1802 x y (s (1:X) z) z)))
theorem e2066 [Identities X] (x y : X) : ((s (1:X) x)*(x*y)) = (L y x (b x (1:X))) :=
  (e2 (K (b x (1:X)) x) (L y x (b x (1:X))) ((b x (1:X))*(x*y)) ((s (1:X) x)*(x*y)) (e601 x y) (e1861 x (x*y)))
theorem e2067 (x y z : X) : (b (x*(y*z)) (x*(z*y))) = (L (K z y) (y*z) x) :=
  (Eq.symm (Eq.trans (e30 (K z y) (y*z) x) (congrArg (fun j : X => (b (x*(y*z)) (x*j))) (e6 y z))))
theorem e2068 [Identities X] (x y : X) : (b (L x y (b y (1:X))) ((s (1:X) y)*(x*y))) = (L (K x y) (y*x) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s (1:X) y)*(x*y)))) (e2066 y x))) (e2067 (s (1:X) y) y x))
theorem e2069 [Identities X] (x y : X) : (b (L x y (b y (1:X))) ((s (1:X) y)*(x*y))) = (L (K x y) (y*x) (b y (1:X))) :=
  (Eq.trans (e2068 x y) (e2065 (K x y) (y*x) y))
theorem e2070 [Identities X] (x y : X) : (L (K x y) (y*x) (b y (1:X))) = (b (T y ((s (1:X) y)*(x*y))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2064 x y)) (e2069 x y)))
theorem e2071 [Identities X] (x y : X) : (L (K x y) (y*x) (b y (1:X))) = (b (T y ((b y (1:X))*(x*y))) y) :=
  (Eq.trans (e2070 x y) (congrArg (fun j : X => (b j y)) (e2052 y (x*y))))
theorem e2072 (x y : X) : ((x*(b x (1:X)))*y) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e3 x (1:X))))) (e8 y))
theorem e2073 (x y : X) : (R x (b x (1:X)) y) = (s y ((b x (1:X))*y)) :=
  (Eq.trans (e48 x (b x (1:X)) y) (congrArg (fun j : X => (s j ((b x (1:X))*y))) (e2072 x y)))
theorem e2074 (x y : X) : (L (T x (b y (1:X))) (b y (1:X)) y) = (y*(x*(b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e23 (b y (1:X)) x))) (e246 y (T x (b y (1:X))))))
theorem e2075 [Identities X] (x y : X) : (x*((b (b x (1:X)) y)*(b x (1:X)))) = (T (x*y) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e245 x y (b x (1:X)))) (e2074 (b (b x (1:X)) y) x)))
theorem e2076 [Identities X] (x y : X) : (b x (T x (s x (x*y)))) = (y*(s (x*(b y (1:X))) x)) :=
  (e117 x (y*(s (x*(b y (1:X))) x)) (T x (s x (x*y))) (e441 x y))
theorem e2077 [Identities X] (x y : X) : (T x (R (s (1:X) y) y x)) = ((b x (T x (s x (x*y))))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e2076 x y)))) (e433 y x)))
theorem e2078 [Identities X] (x y : X) : (T x (R (s (1:X) y) y x)) = (T x (s x (x*y))) :=
  (Eq.trans (e2077 x y) (e1159 x (s x (x*y))))
theorem e2079 [Identities X] (x y : X) : (T x (s x (y*x))) = (T x (s x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e293 y x))) (e2078 x y))
theorem e2080 [Identities X] (x y : X) : (T x (s x (y*x))) = (T x (b y (1:X))) :=
  (Eq.trans (e2079 x y) (e1626 x y))
theorem e2081 [Identities X] (x y z : X) : (L (s (b x y) z) z x) = (s (z*(b (x*z) y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (z*j) z)) (e212 z x y))) (e332 z (b x y) z x)))
theorem e2082 [Identities X] (x y : X) : ((x*y)*(L (s (b x y) y) y x)) = (T y (s y (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e2081 x y y)))) (e440 (x*y) y))
theorem e2083 [Identities X] (x y : X) : (x*(y*(s (b x y) y))) = (T y (s y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2082 x y)) (e37 x y (s (b x y) y))))
theorem e2084 [Identities X] (x y : X) : (x*(y*(s (b x y) y))) = (T y (b x (1:X))) :=
  (Eq.trans (e2083 x y) (e2080 y x))
theorem e2085 [Identities X] (x y : X) : (x*((x*y)*(s y (x*y)))) = (T (x*y) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((x*y)*(s j (x*y))))) (e9 x y))) (e2084 x (x*y)))
theorem e2086 [Identities X] (x y : X) : ((b (b x (1:X)) y)*(b x (1:X))) = ((x*y)*(s y (x*y))) :=
  (Eq.symm (e2 x ((b (b x (1:X)) y)*(b x (1:X))) (T (x*y) (b x (1:X))) ((x*y)*(s y (x*y))) (e2075 x y) (e2085 x y)))
theorem e2087 [Identities X] (x y : X) : ((b (b (b x (1:X)) (1:X)) y)*(b (b x (1:X)) (1:X))) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) (1:X)))) (e1954 x y))) (e1583 x (b x y)))
theorem e2088 [Identities X] (x y : X) : (((b x (1:X))*y)*(s y ((b x (1:X))*y))) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (e2086 (b x (1:X)) y)) (e2087 x y))
theorem e2089 [Identities X] (x y : X) : (((b x (1:X))*y)*(R x (b x (1:X)) y)) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*j)) (Eq.symm (e2073 x y)))) (e2088 x y))
theorem e2090 (x y z : X) : (s ((R x y z)*(y*z)) z) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*(y*z)) z)) (Eq.symm (e48 x y z)))) (e400 (x*y) z (y*z)))
theorem e2091 [Identities X] (x y z : X) : (s ((x*y)*(R z x y)) y) = ((s ((x*y)*z) (x*y))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e57 (x*y) z x y))) (e2090 (s ((x*y)*z) (x*y)) x y))
theorem e2092 [Identities X] (x y : X) : ((s (((b x (1:X))*y)*x) ((b x (1:X))*y))*(b x (1:X))) = (s ((b x y)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2089 x y))) (e2091 (b x (1:X)) y x)))
theorem e2093 [Identities X] (x y : X) : ((s (x*y) x)*(b y (1:X))) = (b x (T x y)) :=
  (Eq.trans (e412 x y) (e1662 y x))
theorem e2094 [Identities X] (x y : X) : (b ((b x (1:X))*y) (T ((b x (1:X))*y) x)) = (s ((b x y)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2092 x y)) (e2093 ((b x (1:X))*y) x)))
theorem e2095 (x y z : X) : (b (x*y) (x*((b z y)*z))) = (L (K (b z y) z) y x) :=
  (Eq.symm (Eq.trans (e30 (K (b z y) z) y x) (congrArg (fun j : X => (b (x*y) (x*j))) (e7 y z))))
theorem e2096 [Identities X] (x y : X) : (b ((b x (1:X))*y) (T ((b x (1:X))*y) x)) = (L (K (b x y) x) y (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (1:X))*y) j)) (e2050 x y))) (e2095 (b x (1:X)) y x))
theorem e2097 [Identities X] (x y : X) : (L (K (b x y) x) y (b x (1:X))) = (s ((b x y)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2094 x y)) (e2096 x y)))
theorem e2098 [Identities X] (x y : X) : (s ((b x (x*y))*x) (x*y)) = (L (K y x) (x*y) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j x) (x*y) (b x (1:X)))) (e9 x y))) (e2097 x (x*y))))
theorem e2099 [Identities X] (x y : X) : (L (K x y) (y*x) (b y (1:X))) = (s (x*y) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*y) (y*x))) (e9 y x))) (e2098 y x)))
theorem e2100 [Identities X] (x y : X) : (b (T x ((b x (1:X))*(y*x))) x) = (s (y*x) (x*y)) :=
  (Eq.trans (Eq.symm (e2071 y x)) (e2099 y x))
theorem e2101 [Identities X] (x y : X) : (x*(b (b (T x y) x) (1:X))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (1:X)))) (e1687 x y))) (e711 x (1:X) (T x y)))
theorem e2102 [Identities X] (x y : X) : (x*(b (s (y*x) (x*y)) (1:X))) = (T x ((b x (1:X))*(y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (1:X)))) (e2100 x y))) (e2101 x ((b x (1:X))*(y*x))))
theorem e2103 [Identities X] (x y : X) : (T x y) = (x*(b (s (y*x) (x*y)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (1:X)))) (Eq.symm (e1719 y x)))) (e2101 x y)))
theorem e2104 [Identities X] (x y : X) : (T x ((b x (1:X))*(y*x))) = (T x y) :=
  (Eq.symm (Eq.trans (e2103 x y) (e2102 x y)))
theorem e2105 [Identities X] (x y : X) : (T x (T ((b x (1:X))*y) x)) = (T x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2050 x y))) (e2104 x (b x y)))
theorem e2106 [Identities X] (x y : X) : (T x ((b x (1:X))*y)) = (T x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2105 x y)) (e1744 x ((b x (1:X))*y))))
theorem e2107 [Identities X] (x y : X) : (b (x*(s (1:X) (s (1:X) (b x y)))) x) = (s (1:X) (s (1:X) (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e1134 x y))) (e97 x (s (1:X) (s (1:X) (b y x)))))
theorem e2108 [Identities X] (x y : X) : (b (x*(K (b x y) (b y x))) y) = (s (1:X) (s (1:X) (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e828 x y)))) (e2107 y x))
theorem e2109 [Identities X] (x y : X) : (b ((x*y)*(K (b x (1:X)) x)) y) = (s (1:X) (s (1:X) (b (x*y) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*j) y)) (e1538 x y))) (e2108 (x*y) y))
theorem e2110 [Identities X] (x y : X) : (s (1:X) (s (1:X) (b (x*y) y))) = (b ((s (1:X) (s (1:X) x))*y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e1471 x y))) (e2109 x y)))
theorem e2111 [Identities X] (x y : X) : (b (b ((s (1:X) (s (1:X) x))*y) y) (1:X)) = (s (1:X) (b (x*y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2110 x y))) (e97 (1:X) (s (1:X) (b (x*y) y))))
theorem e2112 [Identities X] (x y : X) : (s (1:X) (b ((b x (1:X))*y) y)) = (b (b ((s (1:X) x)*y) y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b ((s (1:X) j)*y) y) (1:X))) (e165 (1:X) x))) (e2111 (b x (1:X)) y)))
theorem e2113 [Identities X] (x y : X) : (b (b (b ((s (1:X) x)*y) y) (1:X)) (1:X)) = (b ((b x (1:X))*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2112 x y))) (e97 (1:X) (b ((b x (1:X))*y) y)))
theorem e2114 [Identities X] (x y z : X) : (K (b ((s (1:X) x)*y) y) z) = (K (b ((b x (1:X))*y) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2113 x y))) (e1141 (b ((s (1:X) x)*y) y) z)))
theorem e2115 [Identities X] (x y z : X) : (b ((b x (1:X))*y) ((K (b x (1:X)) x)*z)) = (b ((s (1:X) x)*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K (b x (1:X)) x)*z))) (e1861 x y))) (e1997 x ((s (1:X) x)*y) z))
theorem e2116 [Identities X] (x y : X) : (T ((K x (b x (1:X)))*y) x) = ((K x (b x (1:X)))*(T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*(T j x))) (e9 (K x (b x (1:X))) y))) (e886 x ((K x (b x (1:X)))*y))))
theorem e2117 [Identities X] (x y : X) : (x*((K x (b x (1:X)))*(T y x))) = ((K x (b x (1:X)))*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K x (b x (1:X)))*j))) (Eq.symm (e13 y x)))) (e649 x (y*x)))
theorem e2118 [Identities X] (x y : X) : (x*(T ((K x (b x (1:X)))*y) x)) = ((K x (b x (1:X)))*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2116 x y)))) (e2117 x y))
theorem e2119 [Identities X] (x y : X) : (((K x (b x (1:X)))*y)*x) = ((K x (b x (1:X)))*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2118 x y)) (e23 x ((K x (b x (1:X)))*y))))
theorem e2120 [Identities X] (x y : X) : (L x y (K x (b x (1:X)))) = x :=
  (e230 (K x (b x (1:X))) y x x (e2119 x y))
theorem e2121 [Identities X] (x y : X) : (L (s (1:X) x) y (K (b x (1:X)) x)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s (1:X) x) y j)) (e149 x))) (e2120 (s (1:X) x) y))
theorem e2122 [Identities X] (x y z : X) : (L (T (s (1:X) x) y) z (K (b x (1:X)) x)) = (T (s (1:X) x) y) :=
  (Eq.trans (e41 (s (1:X) x) y z (K (b x (1:X)) x)) (congrArg (fun j : X => (T j y)) (e2121 x z)))
theorem e2123 (x y z : X) : (s (x*(y*z)) (L (T y z) z x)) = (x*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (L (T y z) z x))) (e23 z y))) (e1576 x z (T y z)))
theorem e2124 [Identities X] (x y : X) : (s ((b x (1:X))*y) (L (T (s (1:X) x) y) y (K (b x (1:X)) x))) = ((K (b x (1:X)) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (L (T (s (1:X) x) y) y (K (b x (1:X)) x)))) (e1861 x y))) (e2123 (K (b x (1:X)) x) (s (1:X) x) y))
theorem e2125 [Identities X] (x y : X) : (s ((b x (1:X))*y) (T (s (1:X) x) y)) = ((K (b x (1:X)) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*y) j)) (e2122 x y y))) (e2124 x y))
theorem e2126 [Identities X] (x y z : X) : ((x*(T (b x (1:X)) y))*z) = (z*(K (b y (s y (T x z))) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e1114 x y z))) (e23 z (x*(T (b x (1:X)) y)))))
theorem e2127 [Identities X] (x y : X) : (x*(K (b ((b y (1:X))*x) ((K (b y (1:X)) y)*x)) ((b y (1:X))*x))) = (((s (1:X) y)*(T (b (s (1:X) y) (1:X)) ((b y (1:X))*x)))*x) :=
  (Eq.symm (Eq.trans (e2126 (s (1:X) y) ((b y (1:X))*x) x) (congrArg (fun j : X => (x*(K (b ((b y (1:X))*x) j) ((b y (1:X))*x)))) (e2125 y x))))
theorem e2128 [Identities X] (x y : X) : (x*(K (b ((b y (1:X))*x) ((K (b y (1:X)) y)*x)) ((b y (1:X))*x))) = ((b y (T y ((b y (1:X))*x)))*x) :=
  (Eq.trans (e2127 x y) (congrArg (fun j : X => (j*x)) (e1879 y ((b y (1:X))*x))))
theorem e2129 [Identities X] (x y : X) : ((b x (T x ((b x (1:X))*y)))*y) = (y*(K (b ((s (1:X) x)*y) y) ((b x (1:X))*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(K j ((b x (1:X))*y)))) (e2115 x y y))) (e2128 y x)))
theorem e2130 [Identities X] (x y : X) : ((b x (T x ((b x (1:X))*y)))*y) = (y*(K (b ((b x (1:X))*y) y) ((b x (1:X))*y))) :=
  (Eq.trans (e2129 x y) (congrArg (fun j : X => (y*j)) (e2114 x y ((b x (1:X))*y))))
theorem e2131 [Identities X] (x y : X) : ((b ((b x (1:X))*y) y)*((b x (1:X))*y)) = ((b x (T x ((b x (1:X))*y)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2130 x y))) (e7 y ((b x (1:X))*y))))
theorem e2132 [Identities X] (x y : X) : ((b ((b x (1:X))*y) y)*((b x (1:X))*y)) = ((b x (T x (b x y)))*y) :=
  (Eq.trans (e2131 x y) (congrArg (fun j : X => ((b x j)*y)) (e2106 x y)))
theorem e2133 [Identities X] (x y : X) : ((T x (b x y))*(b x y)) = (x*(s y x)) :=
  (Eq.trans (e1650 x (b x y)) (congrArg (fun j : X => (x*(s j x))) (e3 x y)))
theorem e2134 [Identities X] (x y : X) : ((b x (T x (b x y)))*y) = (x*(s y x)) :=
  (Eq.trans (e1780 x (b x y) y) (e2133 x y))
theorem e2135 [Identities X] (x y : X) : ((b ((b x (1:X))*y) y)*((b x (1:X))*y)) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2132 x y))) (e2134 x y))
theorem e2136 [Identities X] (x y z : X) : (T (x*(s y x)) z) = (x*(s (T y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2041 x y z))) (e3 x (T (x*(s y x)) z))))
theorem e2137 [Identities X] (x y : X) : (T (x*(s y x)) y) = (x*(s y x)) :=
  (Eq.trans (e2136 x y y) (congrArg (fun j : X => (x*(s j x))) (e14 y)))
theorem e2138 (x y z : X) : (b (R (s x y) y z) (x*z)) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*z))) (Eq.symm (e49 x y z)))) (e97 (x*z) (y*z)))
theorem e2139 [Identities X] (x y z : X) : (b (R (b x (T x y)) y z) ((s (x*y) x)*z)) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j y z) ((s (x*y) x)*z))) (e1619 x y))) (e2138 (s (x*y) x) y z))
theorem e2140 [Identities X] (x y z : X) : (b (b x (T x y)) ((s (x*y) x)*z)) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s (x*y) x)*z))) (e1770 x y z))) (e2139 x y z))
theorem e2141 [Identities X] (x y : X) : (b (b x (T x (b x y))) y) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (T x (b x y))) j)) (e1771 x y x))) (e2140 x (b x y) x))
theorem e2142 [Identities X] (x y : X) : (b (b x (b (b x y) y)) y) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) y)) (e145 x y))) (e2141 x y))
theorem e2143 [Identities X] (x y : X) : (s x ((b y x)*y)) = (b y (b (b y x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2142 y x))) (e165 x (b y (b (b y x) x))))
theorem e2144 [Identities X] (x y : X) : (s (x*(s y x)) y) = (s y ((b x y)*x)) :=
  (Eq.trans (e1725 x y) (Eq.symm (e2143 y x)))
theorem e2145 [Identities X] (x y : X) : (s (T (x*(s y x)) y) y) = (s y ((b x y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e2137 x y)))) (e2144 x y))
theorem e2146 [Identities X] (x y : X) : (s x ((b ((b y (1:X))*x) x)*((b y (1:X))*x))) = (s (T ((b y x)*y) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j x) x)) (e2088 y x))) (e2145 ((b y (1:X))*x) x)))
theorem e2147 [Identities X] (x y : X) : (s (T ((b x y)*x) y) y) = (s y (x*(s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e2135 x y))) (e2146 y x)))
theorem e2148 [Identities X] (x y : X) : (s ((b x y)*x) y) = (s y (x*(s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2045 x y))) (e2147 x y))
theorem e2149 [Identities X] (x y : X) : (b (T x (s y x)) x) = (b x (s y (s y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1741 x (s y x)))) (e1663 y x))
theorem e2150 [Identities X] (x y : X) : (b (T x (s y x)) x) = (s y (x*(s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(s y x)))) (e17 y x))) (e1719 (s y x) x)))
theorem e2151 [Identities X] (x y : X) : (s x (y*(s x y))) = (b y (s x (s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2149 y x)) (e2150 y x)))
theorem e2152 [Identities X] (x y : X) : (s ((b x y)*x) y) = (b x (s y (s y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2148 x y))) (e2151 y x))
theorem e2153 [Identities X] (x y z : X) : (x*((b y (T z x))*y)) = (((b y z)*y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2044 y z x))) (e23 x ((b y z)*y)))
theorem e2154 [Identities X] (x y z : X) : ((b x y)*((b z (b (b x y) y))*z)) = (((b z x)*z)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*((b z j)*z))) (e145 x y))) (e2153 (b x y) z x))
theorem e2155 [Identities X] (x y z : X) : ((s x y)*y) = ((x*(K z (b z (1:X))))*(K (b z (1:X)) z)) :=
  (Eq.symm (e16 ((s x y)*y) (K z (b z (1:X))) (x*(K z (b z (1:X)))) ((x*(K z (b z (1:X))))*(K (b z (1:X)) z)) (e21 x y (K z (b z (1:X)))) (e865 (x*(K z (b z (1:X)))) z)))
theorem e2156 (x y z : X) : (b x ((x*y)*(L z y x))) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((x*y)*j))) (Eq.symm (e30 z y x)))) (e33 x (x*y) (y*z)))
theorem e2157 [Identities X] (x y : X) : (b x (T y (s y (x*y)))) = (y*(s (b x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2082 x y))) (e2156 x y (s (b x y) y)))
theorem e2158 [Identities X] (x y : X) : (b x (T y (b x (1:X)))) = (y*(s (b x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2080 y x))) (e2157 x y))
theorem e2159 [Identities X] (x y : X) : (b x (b y (T x (b y (1:X))))) = (s (b y x) x) :=
  (e117 x (s (b y x) x) (b y (T x (b y (1:X)))) (Eq.symm (e2158 y x)))
theorem e2160 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(s (b (b x (1:X)) (1:X)) y)) = (s x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e979 x))) (e1578 x (b (b x (1:X)) (1:X)) y)))
theorem e2161 [Identities X] (x y : X) : ((s x y)*(K x (b x (1:X)))) = (s (b (b x (1:X)) (1:X)) y) :=
  (e1962 x (s (b (b x (1:X)) (1:X)) y) (s x y) (e2160 x y))
theorem e2162 [Identities X] (x y : X) : (b x (T y (s y (y*x)))) = (T (y*(s (s y x) y)) x) :=
  (Eq.symm (Eq.trans (e13 (y*(s (s y x) y)) x) (congrArg (fun j : X => (b x j)) (e1629 y x))))
theorem e2163 [Identities X] (x y : X) : (T (x*(s (s x y) x)) y) = (b y (T x (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e1626 x y))) (e2162 y x)))
theorem e2164 [Identities X] (x y z : X) : (s (T (x*(b (b y (1:X)) (1:X))) z) (b (b y (1:X)) (1:X))) = (b y (T (y*x) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1103 x (b y (1:X)) z))) (e248 y x z))
theorem e2165 [Identities X] (x y z : X) : ((T (x*(b (b y (1:X)) (1:X))) z)*(K (b y (1:X)) y)) = ((b y (T (y*x) z))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e2164 x y z))) (e856 (T (x*(b (b y (1:X)) (1:X))) z) y)))
theorem e2166 [Identities X] (x y : X) : ((T ((s (s x y) x)*(b (b x (1:X)) (1:X))) y)*(K (b x (1:X)) x)) = ((b x (b y (T x (b y (1:X)))))*x) :=
  (Eq.trans (e2165 (s (s x y) x) x y) (congrArg (fun j : X => ((b x j)*x)) (e2163 x y)))
theorem e2167 [Identities X] (x y : X) : ((T ((s x y)*(K x (b x (1:X)))) y)*(K (b x (1:X)) x)) = ((b x (b y (T x (b y (1:X)))))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j y)*(K (b x (1:X)) x))) (e995 (s x y) x))) (e2166 x y))
theorem e2168 [Identities X] (x y : X) : ((T (s (b (b x (1:X)) (1:X)) y) y)*(K (b x (1:X)) x)) = ((b x (b y (T x (b y (1:X)))))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j y)*(K (b x (1:X)) x))) (e2161 x y))) (e2167 x y))
theorem e2169 [Identities X] (x y : X) : ((b x (b (b y (1:X)) (1:X)))*(K (b y (1:X)) y)) = ((b y (b x (T y (b x (1:X)))))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y (1:X)) y))) (e43 (b (b y (1:X)) (1:X)) x))) (e2168 y x))
theorem e2170 [Identities X] (x y : X) : ((b x (b (b y (1:X)) (1:X)))*(K (b y (1:X)) y)) = ((s (b x y) y)*y) :=
  (Eq.trans (e2169 x y) (congrArg (fun j : X => (j*y)) (e2159 y x)))
theorem e2171 [Identities X] (x y : X) : ((b x y)*(K y (b y (1:X)))) = (b x (b (b y (1:X)) (1:X))) :=
  (Eq.symm (e16 ((b x y)*(K y (b y (1:X)))) (K (b y (1:X)) y) ((s (b x y) y)*y) (b x (b (b y (1:X)) (1:X))) (Eq.symm (e2155 (b x y) y y)) (e2170 x y)))
theorem e2172 [Identities X] (x y z : X) : ((K x (b x (1:X)))*((b y x)*z)) = ((b y (b (b x (1:X)) (1:X)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2171 y x))) (e1816 (b y x) x z)))
theorem e2173 [Identities X] (x y : X) : (((K x (b x (1:X)))*y)*(K (b x (1:X)) x)) = y :=
  (e16 y (K x (b x (1:X))) ((K x (b x (1:X)))*y) (((K x (b x (1:X)))*y)*(K (b x (1:X)) x)) (Eq.symm (e944 x y)) (e865 ((K x (b x (1:X)))*y) x))
theorem e2174 [Identities X] (x y : X) : ((b x (1:X))*((K x (b x (1:X)))*y)) = ((s (1:X) x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e2173 x y))) (e1820 x ((K x (b x (1:X)))*y))))
theorem e2175 [Identities X] (x y z : X) : ((b x (1:X))*((b y (b (b x (1:X)) (1:X)))*z)) = ((s (1:X) x)*((b y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e2172 x y z))) (e2174 x ((b y x)*z)))
theorem e2176 [Identities X] (x y : X) : (((b x y)*x)*(b y (1:X))) = ((s (1:X) y)*((b x y)*x)) :=
  (Eq.trans (Eq.symm (e2154 y (1:X) x)) (e2175 y x x))
theorem e2177 (x y z : X) : (b x (x*y)) = (z*(b z y)) :=
  (e117 x (z*(b z y)) (x*y) (e637 x z y))
theorem e2178 (x y z : X) : (b (b x y) y) = (z*(b z (T x (b x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e1157 x y))) (e2177 (b x y) (T x (b x y)) z))
theorem e2179 (x y z : X) : (b x (T y (b y z))) = (b x (b (b y z) z)) :=
  (Eq.symm (e117 x (b x (T y (b y z))) (b (b y z) z) (Eq.symm (e2178 y z x))))
theorem e2180 (x y z : X) : (s (b (b x y) y) (T z (b z (T x (b x y))))) = (b z (b (b x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (b x y) y) (T z j))) (Eq.symm (e2179 z x y)))) (e451 (b (b x y) y) z))
theorem e2181 [Identities X] (x y z : X) : (s ((K x (b x (1:X)))*y) z) = ((K x (b x (1:X)))*(s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x (b x (1:X)))*y) j)) (e1571 z (s y z) x))) (e1577 (K x (b x (1:X))) y z))
theorem e2182 [Identities X] (x y : X) : ((K x (b x (1:X)))*(s (b x (1:X)) y)) = (s (s (1:X) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e801 x))) (e2181 x (b x (1:X)) y)))
theorem e2183 [Identities X] (x y : X) : ((s (b x (1:X)) y)*(K x (b x (1:X)))) = (s (s (1:X) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2182 x y)) (e944 x (s (b x (1:X)) y))))
theorem e2184 [Identities X] (x y : X) : (s (s (1:X) (b x (1:X))) (T y (b y (T x (b x (1:X)))))) = ((b y (b (b x (1:X)) (1:X)))*(K (b x (1:X)) (b (b x (1:X)) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) (b (b x (1:X)) (1:X))))) (e2180 x (1:X) y))) (e2183 (b x (1:X)) (T y (b y (T x (b x (1:X))))))))
theorem e2185 [Identities X] (x y : X) : (s (s (1:X) (b x (1:X))) (T y (b y (T x (b x (1:X)))))) = ((b y (b (b x (1:X)) (1:X)))*(K (b x (1:X)) x)) :=
  (Eq.trans (e2184 x y) (congrArg (fun j : X => ((b y (b (b x (1:X)) (1:X)))*j)) (e374 x)))
theorem e2186 [Identities X] (x y : X) : (s x (T y (b y (T x (b x (1:X)))))) = ((b y (b (b x (1:X)) (1:X)))*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T y (b y (T x (b x (1:X))))))) (e165 (1:X) x))) (e2185 x y))
theorem e2187 [Identities X] (x y : X) : ((b x (b (b y (1:X)) (1:X)))*(K (b y (1:X)) y)) = (b x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2170 x y))) (e17 (b x y) y))
theorem e2188 [Identities X] (x y : X) : (s x (T y (b y (T x (b x (1:X)))))) = (b y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e2186 x y))) (e2187 y x))
theorem e2189 [Identities X] (x y : X) : (s (s (1:X) (s (1:X) x)) (T y (b y x))) = (b y (s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (1:X) (s (1:X) x)) (T y (b y j)))) (e1122 (1:X) x (1:X)))) (e2188 (s (1:X) (s (1:X) x)) y))
theorem e2190 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(s x y)) = (s (s (1:X) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e1342 x))) (e1578 x x y)))
theorem e2191 [Identities X] (x y : X) : (s (s (1:X) (s (1:X) x)) (T y (b y x))) = ((K (b x (1:X)) x)*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e451 x y))) (e2190 x (T y (b y x)))))
theorem e2192 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(b y x)) = (b y (s (1:X) (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2189 x y)) (e2191 x y)))
theorem e2193 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(((K (b x (1:X)) x)*y)*z)) = (y*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e1584 x y))) (e1816 ((K (b x (1:X)) x)*y) x z)))
theorem e2194 [Identities X] (x y z : X) : ((K x (b x (1:X)))*((b y (s (1:X) (s (1:X) x)))*z)) = ((b y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*(j*z))) (e2192 x y))) (e2193 x (b y x) z))
theorem e2195 [Identities X] (x y : X) : ((K x (b x (1:X)))*((b y (s (1:X) (s (1:X) x)))*y)) = (x*(K (b y (s (1:X) (s (1:X) x))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*j)) (e7 (s (1:X) (s (1:X) x)) y))) (e1470 x (K (b y (s (1:X) (s (1:X) x))) y)))
theorem e2196 [Identities X] (x y : X) : (x*(K (b y (s (1:X) (s (1:X) x))) y)) = ((b y x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2194 x y y)) (e2195 x y)))
theorem e2197 [Identities X] (x y : X) : ((x*(K (b y (1:X)) y))*(s (1:X) y)) = (x*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) y))) (e1611 x y))) (e17 (x*(b y (1:X))) (s (1:X) y)))
theorem e2198 [Identities X] (x y : X) : (((s (1:X) (s (1:X) x))*y)*(s (1:X) x)) = ((x*y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e1471 x y))) (e2197 (x*y) x))
theorem e2199 [Identities X] (x y : X) : ((x*(K (b y (s (1:X) (s (1:X) x))) y))*(b x (1:X))) = (((b y (s (1:X) (s (1:X) x)))*y)*(s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e7 (s (1:X) (s (1:X) x)) y))) (e2198 x (K (b y (s (1:X) (s (1:X) x))) y))))
theorem e2200 [Identities X] (x y : X) : (s (R ((b x (s (1:X) (s (1:X) y)))*x) (s (1:X) y) (b (s (1:X) y) (1:X))) (b (s (1:X) y) (1:X))) = ((y*(K (b x (s (1:X) (s (1:X) y))) x))*(b y (1:X))) :=
  (Eq.trans (e315 ((b x (s (1:X) (s (1:X) y)))*x) (s (1:X) y)) (Eq.symm (e2199 y x)))
theorem e2201 [Identities X] (x y : X) : (s (R ((b x (s (1:X) (s (1:X) y)))*x) (s (1:X) y) y) (b (s (1:X) y) (1:X))) = ((y*(K (b x (s (1:X) (s (1:X) y))) x))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R ((b x (s (1:X) (s (1:X) y)))*x) (s (1:X) y) j) (b (s (1:X) y) (1:X)))) (e97 (1:X) y))) (e2200 x y))
theorem e2202 [Identities X] (x y : X) : (s (R ((b x (s (1:X) (s (1:X) y)))*x) (b y (1:X)) y) (b (s (1:X) y) (1:X))) = ((y*(K (b x (s (1:X) (s (1:X) y))) x))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s (1:X) y) (1:X)))) (e1079 ((b x (s (1:X) (s (1:X) y)))*x) y))) (e2201 x y))
theorem e2203 [Identities X] (x y : X) : ((x*(K (b y (s (1:X) (s (1:X) x))) y))*(b x (1:X))) = (s ((b y ((1:X)*x))*y) (b (s (1:X) x) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s (1:X) x) (1:X)))) (e1603 y (1:X) x))) (e2202 y x)))
theorem e2204 [Identities X] (x y : X) : ((x*(K (b y (s (1:X) (s (1:X) x))) y))*(b x (1:X))) = (s ((b y x)*y) (b (s (1:X) x) (1:X))) :=
  (Eq.trans (e2203 x y) (congrArg (fun j : X => (s ((b y j)*y) (b (s (1:X) x) (1:X)))) (e8 x)))
theorem e2205 [Identities X] (x y : X) : ((x*(K (b y (s (1:X) (s (1:X) x))) y))*(b x (1:X))) = (s ((b y x)*y) x) :=
  (Eq.trans (e2204 x y) (congrArg (fun j : X => (s ((b y x)*y) j)) (e97 (1:X) x)))
theorem e2206 [Identities X] (x y : X) : (((b x y)*x)*(b y (1:X))) = (s ((b x y)*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (e2196 y x))) (e2205 y x))
theorem e2207 [Identities X] (x y : X) : ((s (1:X) x)*((b y x)*y)) = (s ((b y x)*y) x) :=
  (Eq.trans (Eq.symm (e2176 y x)) (e2206 y x))
theorem e2208 [Identities X] (x y : X) : ((s (1:X) x)*((b y x)*y)) = (b y (s x (s x y))) :=
  (Eq.trans (e2207 x y) (e2152 y x))
theorem e2209 [Identities X] (x y : X) : (L ((K x (b x (1:X)))*y) (b x (1:X)) x) = (x*((s (1:X) x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) x)) (e1983 x y))) (e244 x ((s (1:X) x)*y)))
theorem e2210 [Identities X] (x y z : X) : (L ((b x (b (b y (1:X)) (1:X)))*z) (b y (1:X)) y) = (y*((s (1:X) y)*((b x y)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y (1:X)) y)) (e2172 y x z))) (e2209 y ((b x y)*z)))
theorem e2211 [Identities X] (x y : X) : (L ((b x (b (b y (1:X)) (1:X)))*x) (b y (1:X)) y) = (y*(b x (s y (s y x)))) :=
  (Eq.trans (e2210 x y x) (congrArg (fun j : X => (y*j)) (e2208 y x)))
theorem e2212 [Identities X] (x y z : X) : (x*(K y (b y (1:X)))) = z → ((K (b y (1:X)) y)*z) = x :=
  fun h1 => (e18 ((K (b y (1:X)) y)*z) (K y (b y (1:X))) x (Eq.trans (e1584 y z) (Eq.symm h1)))
theorem e2213 [Identities X] (x y z : X) : ((x*y)*(K z (b z (1:X)))) = (x*(y*(K z (b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K z (b z (1:X)))))) (e2018 x y z))) (e72 x y (K z (b z (1:X))))))
theorem e2214 (x y z u : X) : (b (R (x*y) (L z y x) u) ((x*(y*z))*u)) = ((L z y x)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*y) (L z y x) u) (j*u))) (e37 x y z))) (e809 (x*y) (L z y x) u))
theorem e2215 [Identities X] (x y z u : X) : (b (R (x*y) (L z y x) (K u (b u (1:X)))) (x*((y*z)*(K u (b u (1:X)))))) = ((L z y x)*(K u (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*y) (L z y x) (K u (b u (1:X)))) j)) (e2213 x (y*z) u))) (e2214 x y z (K u (b u (1:X)))))
theorem e2216 [Identities X] (x y z u : X) : (b (x*y) (x*((y*z)*(K u (b u (1:X)))))) = ((L z y x)*(K u (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*((y*z)*(K u (b u (1:X))))))) (e2018 (x*y) (L z y x) u))) (e2215 x y z u))
theorem e2217 [Identities X] (x y z u : X) : (b (x*y) (x*(y*(z*(K u (b u (1:X))))))) = ((L z y x)*(K u (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*j))) (e2213 y z u))) (e2216 x y z u))
theorem e2218 [Identities X] (x y z u : X) : (L (x*(K y (b y (1:X)))) z u) = ((L x z u)*(K y (b y (1:X)))) :=
  (Eq.trans (e30 (x*(K y (b y (1:X)))) z u) (e2217 u z x y))
theorem e2219 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (y*(K x (b x (1:X)))) z u)) = (L y z u) :=
  (e2212 (L y z u) x (L (y*(K x (b x (1:X)))) z u) (Eq.symm (e2218 y x z u)))
theorem e2220 [Identities X] (x y z u w : X) : (L (L (b x (b y z)) u w) x y) = (L (b (y*x) z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e212 x y z))) (e190 (b x (b y z)) x y u w)))
theorem e2221 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (b ((b x (1:X))*x) y) z u)) = ((b x (1:X))*(x*(L (b x (b (b x (1:X)) y)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e2220 x (b x (1:X)) y z u))) (e601 x (L (b x (b (b x (1:X)) y)) z u)))
theorem e2222 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (b (K (b x (1:X)) x) y) z u)) = ((b x (1:X))*(x*(L (b x (b (b x (1:X)) y)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(L (b j y) z u))) (Eq.symm (e27 x)))) (e2221 x y z u))
theorem e2223 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (b (K (b x (1:X)) x) (y*x)) z u)) = (((b x (1:X))*(L (b (b x (1:X)) y) z u))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e2222 x (y*x) z u))) (e1260 (b x (1:X)) x y z u))
theorem e2224 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (b (K (b x (1:X)) x) (y*x)) z u)) = ((b x (L (x*y) z u))*x) :=
  (Eq.trans (e2223 x y z u) (congrArg (fun j : X => (j*x)) (e290 x y z u)))
theorem e2225 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L ((K x (b x (1:X)))*(y*x)) z u)) = ((b x (L (x*y) z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(L j z u))) (e1587 x (y*x)))) (e2224 x y z u))
theorem e2226 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (y*(T x (b x (1:X)))) z u)) = ((b x (L (x*y) z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(L j z u))) (e1586 x y))) (e2225 x y z u))
theorem e2227 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(L (y*(K x (b x (1:X)))) z u)) = ((b x (L (x*(s y x)) z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(L j z u))) (e996 y x))) (e2226 x (s y x) z u))
theorem e2228 [Identities X] (x y z u : X) : ((b x (L (x*(s y x)) z u))*x) = (L y z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e2219 x y z u)) (e2227 x y z u)))
theorem e2229 [Identities X] (x y z u : X) : ((b x (L (x*y) z u))*x) = (L (y*x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L (x*j) z u))*x)) (e15 y x))) (e2228 x (y*x) z u))
theorem e2230 [Identities X] (x y z u : X) : (L ((b x y)*x) z u) = ((b x (L y z u))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L j z u))*x)) (e3 x y))) (e2229 x (b x y) z u)))
theorem e2231 [Identities X] (x y z u : X) : (L ((b x (b (b y z) u))*x) (b y z) y) = ((b x (b z (y*u)))*x) :=
  (Eq.trans (e2230 x (b (b y z) u) (b y z) y) (congrArg (fun j : X => ((b x j)*x)) (e215 y z u)))
theorem e2232 [Identities X] (x y : X) : ((b x (b (1:X) (y*(1:X))))*x) = (y*(b x (s y (s y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2211 x y)) (e2231 x y (1:X) (1:X))))
theorem e2233 [Identities X] (x y : X) : (x*(b y (s x (s x y)))) = ((b y (b (1:X) x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (b (1:X) j))*y)) (e11 x))) (e2232 y x)))
theorem e2234 [Identities X] (x y : X) : (x*(b y (s x (s x y)))) = ((b y x)*y) :=
  (Eq.trans (e2233 x y) (congrArg (fun j : X => ((b y j)*y)) (e10 x)))
theorem e2235 [Identities X] (x y : X) : (b x (s y (s y x))) = (K (b x y) x) :=
  (e2 y (K (b x y) x) ((b x y)*x) (b x (s y (s y x))) (e7 y x) (e2234 y x))
theorem e2236 [Identities X] (x y : X) : (s x (s x y)) = (y*(K (b y x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2235 y x))) (e3 y (s x (s x y)))))
theorem e2237 [Identities X] (x y : X) : ((x*(K (b x y) x))*(s y x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e2236 y x))) (e17 y (s y x)))
theorem e2238 [Identities X] (x y : X) : (T x (s y x)) = (T x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e43 y x))) (e1744 x (s y x))))
theorem e2239 [Identities X] (x y : X) : (T x (s y x)) = (b (b x y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2238 x y))) (e145 x y))
theorem e2240 [Identities X] (x y : X) : ((s x y)*(b (b y x) x)) = (y*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e2239 y x))) (e23 (s x y) y))
theorem e2241 [Identities X] (x y : X) : ((s x (s x y))*(b y x)) = ((s x y)*(s x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (s x y))*(b j x))) (e97 x y))) (e2240 x (s x y)))
theorem e2242 [Identities X] (x y : X) : (s x (s x y)) = (y*(b (T y (b y x)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (Eq.symm (e1737 y x)))) (e3 y (s x (s x y)))))
theorem e2243 [Identities X] (x y : X) : (s (x*y) x) = (y*(b (T y x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (Eq.symm (e1741 y x)))) (e1618 y x)))
theorem e2244 [Identities X] (x y : X) : (T (x*(b (T x y) x)) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2243 y x))) (e53 y x))
theorem e2245 [Identities X] (x y : X) : (T (s x (s x y)) (b y x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b y x))) (Eq.symm (e2242 x y)))) (e2244 y (b y x)))
theorem e2246 [Identities X] (x y : X) : ((s x (s x y))*(b y x)) = ((b y x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*j)) (e2245 x y))) (e23 (b y x) (s x (s x y)))))
theorem e2247 [Identities X] (x y : X) : ((s x y)*(s x (s x y))) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (e2241 x y)) (e2246 x y))
theorem e2248 [Identities X] (x y : X) : ((s x y)*(y*(K (b y x) y))) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e2236 x y))) (e2247 x y))
theorem e2249 [Identities X] (x y : X) : (s (x*(b y x)) (s x y)) = ((b y x)*y) :=
  (Eq.trans (e721 x y x) (e2246 x y))
theorem e2250 [Identities X] (x y : X) : (((b x y)*x)*(s y x)) = (y*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e2249 y x))) (e17 (y*(b x y)) (s y x)))
theorem e2251 [Identities X] (x y : X) : (((s x y)*(y*(K (b y x) y)))*(s x y)) = (x*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s x y))) (Eq.symm (e2248 x y)))) (e2250 y x))
theorem e2252 [Identities X] (x y z : X) : (T (T x y) (T z x)) = (T (T x z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1744 x z))) (e63 x (T z x) y)))
theorem e2253 [Identities X] (x y : X) : (T (b x (1:X)) ((b (b x (1:X)) (1:X))*y)) = (T (b x (1:X)) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) (j*y))) (e165 (1:X) x))) (e2052 (b x (1:X)) y)))
theorem e2254 [Identities X] (x y : X) : (T (b x (1:X)) (b (b x (1:X)) y)) = (T (b x (1:X)) (x*y)) :=
  (Eq.trans (Eq.symm (e2106 (b x (1:X)) y)) (e2253 x y))
theorem e2255 [Identities X] (x y : X) : (s ((b x y)*x) (b x y)) = (s y (s y x)) :=
  (Eq.symm (Eq.trans (e2242 y x) (Eq.symm (e2243 (b x y) x))))
theorem e2256 [Identities X] (x y : X) : (T (s x (s x y)) x) = (L y (b y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e2255 y x))) (e1247 y x))
theorem e2257 [Identities X] (x y : X) : (x*(T (s x (s x y)) x)) = (y*((b y x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2256 x y)))) (e217 x y y))
theorem e2258 [Identities X] (x y : X) : ((s x (s x y))*x) = (y*((b y x)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2257 x y)) (e23 x (s x (s x y)))))
theorem e2259 (x y z : X) : ((R x y (T z y))*(z*y)) = ((x*y)*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y (T z y))*j)) (e23 y z))) (e72 x y (T z y)))
theorem e2260 [Identities X] (x y : X) : ((s x y)*(s (x*y) x)) = (T x (s x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(s (x*j) x))) (e97 x y))) (e440 (s x y) x))
theorem e2261 [Identities X] (x y z : X) : ((x*(b y (y*z)))*(s (y*z) y)) = ((x*(s (y*z) y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s (y*z) y))*j)) (e53 y z))) (e719 x (y*z) y)))
theorem e2262 [Identities X] (x y z : X) : ((x*(s (y*z) y))*z) = ((x*z)*(s (y*z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(s (y*z) y))) (e9 y z))) (e2261 x y z)))
theorem e2263 [Identities X] (x y : X) : (((s x y)*y)*(s (x*y) x)) = ((T x (s x (s x y)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e2260 x y))) (e2262 (s x y) x y)))
theorem e2264 [Identities X] (x y : X) : ((T x (s x (s x y)))*y) = (x*(s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (x*y) x))) (e17 x y))) (e2263 x y)))
theorem e2265 [Identities X] (x y : X) : (T x (s x (s x y))) = (T x y) :=
  (Eq.symm (e16 (T x (s x (s x y))) y (x*(s (x*y) x)) (T x y) (e2264 x y) (e1650 x y)))
theorem e2266 [Identities X] (x y z u : X) : ((T x y)*z) = (x*u) → ((T x y)*(b x z)) = u :=
  fun h1 => (e24 x ((T x y)*(b x z)) u (Eq.trans (e1779 x y z) h1))
theorem e2267 [Identities X] (x y : X) : ((T x (s x (s x y)))*(b x y)) = (s (x*y) x) :=
  (e2266 x (s x (s x y)) y (s (x*y) x) (e2264 x y))
theorem e2268 [Identities X] (x y : X) : (s (s (x*y) x) (b x y)) = (T x (s x (s x y))) :=
  (e19 (T x (s x (s x y))) (b x y) (s (x*y) x) (e2267 x y))
theorem e2269 [Identities X] (x y : X) : (s (s (x*(x*y)) x) y) = (T x (s x (s (1:X) y))) :=
  (Eq.trans (Eq.symm (e62 x x y)) (e439 x (s (1:X) y)))
theorem e2270 [Identities X] (x y : X) : (T x (s x (s (1:X) (b x y)))) = (s (s (x*y) x) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (x*j) x) (b x y))) (e3 x y))) (e2269 x (b x y))))
theorem e2271 [Identities X] (x y : X) : (T x (s x (s (1:X) (b x y)))) = (T x (s x (s x y))) :=
  (Eq.trans (e2270 x y) (e2268 x y))
theorem e2272 [Identities X] (x y : X) : (T x (s x (s x (x*y)))) = (T x (s x (s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s x (s (1:X) j)))) (e9 x y))) (e2271 x (x*y))))
theorem e2273 [Identities X] (x y : X) : (T x (s x (s (1:X) y))) = (T x (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2265 x (x*y))) (e2272 x y)))
theorem e2274 [Identities X] (x y : X) : ((T x (s x (s x (T y x))))*(T y x)) = (x*y) :=
  (Eq.trans (e2264 x (T y x)) (congrArg (fun j : X => (x*j)) (e65 x y)))
theorem e2275 [Identities X] (x y : X) : ((T x (s x (s x (T y x))))*(y*x)) = (x*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2274 x y))) (e1047 x (s x (s x (T y x))) y)))
theorem e2276 [Identities X] (x y : X) : (T x (s x (s x (T y x)))) = (s (x*(x*y)) (y*x)) :=
  (Eq.symm (e19 (T x (s x (s x (T y x)))) (y*x) (x*(x*y)) (e2275 x y)))
theorem e2277 [Identities X] (x y : X) : (T x (s x (s x (T y x)))) = ((s x (T y x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (T y x))*j)) (e65 x y))) (e2260 x (T y x))))
theorem e2278 [Identities X] (x y : X) : (s (x*(x*y)) (y*x)) = ((s x (T y x))*y) :=
  (Eq.trans (Eq.symm (e2276 x y)) (e2277 x y))
theorem e2279 [Identities X] (x y : X) : (R (s (s (x*(x*y)) x) y) y x) = ((s x (T y x))*y) :=
  (Eq.trans (e87 (x*(x*y)) x y) (e2278 x y))
theorem e2280 [Identities X] (x y : X) : (R (T x (s x (s (1:X) y))) y x) = ((s x (T y x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y x)) (e2269 x y))) (e2279 x y))
theorem e2281 [Identities X] (x y : X) : (R (T x (x*y)) y x) = ((s x (T y x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y x)) (e2273 x y))) (e2280 x y))
theorem e2282 [Identities X] (x y : X) : ((s x (T y x))*y) = (T x (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2265 x (T y x))) (e2277 x y)))
theorem e2283 [Identities X] (x y : X) : (R (T x (x*y)) y x) = (T x (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2281 x y))) (e2282 x y))
theorem e2284 [Identities X] (x y : X) : (R (T x (x*y)) y x) = (T x y) :=
  (Eq.trans (e2283 x y) (e1744 x y))
theorem e2285 [Identities X] (x y : X) : ((R x y x)*(x*y)) = ((x*y)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2284 x y))) (e56 (x*y) x y x)))
theorem e2286 [Identities X] (x y : X) : (R x y (T x y)) = (R x y x) :=
  (Eq.symm (e16 (R x y (T x y)) (x*y) ((x*y)*(T x y)) (R x y x) (e2259 x y x) (e2285 x y)))
theorem e2287 [Identities X] (x y : X) : (s (T x y) (b y x)) = (s (x*y) x) :=
  (e19 (s (x*y) x) (b y x) (T x y) (Eq.symm (e422 x y)))
theorem e2288 [Identities X] (x y : X) : (s ((x*y)*x) (x*y)) = (s (T (x*y) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (x*y) x) j)) (e9 x y))) (e2287 (x*y) x)))
theorem e2289 (x y z : X) : (s ((x*y)*(T z y)) (z*y)) = (R x y (T z y)) :=
  (Eq.symm (Eq.trans (e48 x y (T z y)) (congrArg (fun j : X => (s ((x*y)*(T z y)) j)) (e23 y z))))
theorem e2290 [Identities X] (x y : X) : (T (s ((x*y)*x) (x*y)) y) = (R x y (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2289 x y x)) (e66 (x*y) x y)))
theorem e2291 [Identities X] (x y : X) : (T (s (T (x*y) x) y) y) = (R x y (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2288 x y))) (e2290 x y))
theorem e2292 [Identities X] (x y : X) : (b x (T (y*x) y)) = (R y x (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2291 y x)) (e43 (T (y*x) y) x)))
theorem e2293 (x y : X) : (L (b x (T (y*x) y)) x y) = y :=
  (e2 (y*x) y (y*(x*(b x (T (y*x) y)))) (L (b x (T (y*x) y)) x y) (Eq.symm (e512 y x (y*x))) (e37 y x (b x (T (y*x) y))))
theorem e2294 [Identities X] (x y : X) : (L (R x y (T x y)) y x) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e2292 y x))) (e2293 y x))
theorem e2295 [Identities X] (x y : X) : (L (R x y x) y x) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e2286 x y))) (e2294 x y))
theorem e2296 [Identities X] (x y : X) : (((L x y x)*y)*x) = (x*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (e2295 x y))) (e169 x y x y x)))
theorem e2297 [Identities X] (x y : X) : (s (x*(y*x)) x) = ((L x y x)*y) :=
  (e19 ((L x y x)*y) x (x*(y*x)) (e2296 x y))
theorem e2298 [Identities X] (x y : X) : ((L x (b x y) x)*(b x y)) = ((b x y)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(T x j))) (e3 x y))) (e175 (b x y) x)))
theorem e2299 [Identities X] (x y : X) : (s (x*((b x y)*x)) x) = ((b x y)*(T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2297 x (b x y)))) (e2298 x y))
theorem e2300 [Identities X] (x y : X) : (s ((s x (s x y))*x) y) = ((b y x)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e2258 x y)))) (e2299 y x))
theorem e2301 [Identities X] (x y : X) : (T x (s (x*y) x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e53 x y))) (e1744 x (s (x*y) x))))
theorem e2302 [Identities X] (x y : X) : (T x (s ((s y (s y x))*y) x)) = (T x ((b x y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j x))) (Eq.symm (e2258 y x)))) (e2301 x ((b x y)*x)))
theorem e2303 [Identities X] (x y : X) : ((x*(T y (x*y)))*y) = (y*(x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e393 x y (x*y)))) (e23 (x*y) y))
theorem e2304 [Identities X] (x y : X) : (x*(T y (x*y))) = ((L y x y)*x) :=
  (Eq.symm (e16 (x*(T y (x*y))) y (y*(x*y)) ((L y x y)*x) (e2303 x y) (e2296 y x)))
theorem e2305 [Identities X] (x y : X) : (T x ((b x y)*x)) = (T x y) :=
  (e2 (b x y) (T x y) ((L x (b x y) x)*(b x y)) (T x ((b x y)*x)) (Eq.symm (e2298 x y)) (e2304 (b x y) x))
theorem e2306 [Identities X] (x y : X) : (T x (s ((s y (s y x))*y) x)) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2302 x y))) (e2305 x y))
theorem e2307 [Identities X] (x y : X) : (T x ((b x y)*(T x y))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2300 y x))) (e2306 x y))
theorem e2308 [Identities X] (x y z : X) : (b (x*(T y z)) ((x*y)*(T y z))) = y :=
  (e117 (x*(T y z)) y ((x*y)*(T y z)) (e393 x y z))
theorem e2309 [Identities X] (x y z : X) : (R (T x (y*(T x z))) y (T x z)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2308 y x z))) (e901 y (T x z) x)))
theorem e2310 [Identities X] (x y : X) : (R (T x y) (b x y) (T x y)) = (T x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x y) (T x y))) (e2307 x y))) (e2309 x (b x y) y))
theorem e2311 [Identities X] (x y z u : X) : ((T x y)*(R (T y x) z u)) = ((R y z u)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(R j z u))) (e1744 y x))) (e56 (T x y) y z u))
theorem e2312 [Identities X] (x y : X) : ((R x y x)*(T (x*y) x)) = ((T (x*y) x)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (x*y) x)*j)) (e2284 x y))) (e2311 (x*y) x y x)))
theorem e2313 (x y : X) : (x*(T (s y x) x)) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e23 x (s y x)))) (e17 y x))
theorem e2314 [Identities X] (x y : X) : (x*(R y x (T y x))) = (T (y*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2291 y x))) (e2313 x (T (y*x) y)))
theorem e2315 [Identities X] (x y : X) : (x*(R y x y)) = (T (y*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2286 y x))) (e2314 x y))
theorem e2316 [Identities X] (x y z u : X) : (b (x*(R y z u)) ((x*y)*(R y z u))) = y :=
  (e117 (x*(R y z u)) y ((x*y)*(R y z u)) (e926 x y z u))
theorem e2317 [Identities X] (x y z u : X) : (R (T x (y*(R x z u))) y (R x z u)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2316 y x z u))) (e901 y (R x z u) x)))
theorem e2318 [Identities X] (x y z u : X) : ((x*(R y z u))*(T y x)) = ((y*x)*(R y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(R y z u))*j)) (e2317 y x z u))) (e138 x (R y z u) y))
theorem e2319 [Identities X] (x y : X) : ((T (x*y) x)*(T x y)) = ((x*y)*(R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e2315 y x))) (e2318 y x y x))
theorem e2320 [Identities X] (x y : X) : ((R x y x)*(T (x*y) x)) = ((x*y)*(R x y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2312 x y))) (e2319 x y))
theorem e2321 [Identities X] (x y : X) : (b x (T (y*x) y)) = (R y x y) :=
  (Eq.trans (e2292 x y) (e2286 y x))
theorem e2322 [Identities X] (x y z : X) : (b (x*y) (x*(T (z*y) z))) = (L (R z y z) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e2321 y z))) (e209 y (T (z*y) z) x)))
theorem e2323 [Identities X] (x y : X) : (b ((R x y x)*y) ((x*y)*(R x y x))) = (L (R x y x) y (R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((R x y x)*y) j)) (e2320 x y))) (e2322 (R x y x) y x))
theorem e2324 [Identities X] (x y : X) : (R (T x y) (s y x) x) = (T x (b x y)) :=
  (Eq.trans (e652 x y) (e2238 x y))
theorem e2325 [Identities X] (x y : X) : ((R x (s y x) x)*(T y x)) = ((T y x)*(T x (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y x)*j)) (e2324 x y))) (e2311 y x (s y x) x)))
theorem e2326 [Identities X] (x y : X) : (R (T x y) (b x y) x) = (T x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x j) (b x y) x)) (e3 x y))) (e2284 x (b x y)))
theorem e2327 [Identities X] (x y : X) : ((R x (b x y) x)*(T y x)) = ((T y x)*(T x (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y x)*j)) (e2326 x y))) (e2311 y x (b x y) x)))
theorem e2328 [Identities X] (x y : X) : (R x (s y x) x) = (R x (b x y) x) :=
  (Eq.symm (e16 (R x (s y x) x) (T y x) ((T y x)*(T x (b x y))) (R x (b x y) x) (e2325 x y) (e2327 x y)))
theorem e2329 [Identities X] (x y : X) : (R x (s (x*y) x) x) = (R x y x) :=
  (Eq.trans (e2328 x (x*y)) (congrArg (fun j : X => (R x j x)) (e9 x y)))
theorem e2330 [Identities X] (x y : X) : (R x (T y x) x) = (R x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j x)) (e65 x y))) (e2329 x (T y x))))
theorem e2331 [Identities X] (x y : X) : (R x (T y x) (T x y)) = (R x (T y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (T y x) j)) (e1744 x y))) (e2286 x (T y x)))
theorem e2332 [Identities X] (x y : X) : (R x (T y x) (T x y)) = (R x y x) :=
  (Eq.trans (e2331 x y) (e2330 x y))
theorem e2333 [Identities X] (x y z u : X) : (R (R x y z) (T u x) (T x u)) = (R (R x u x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e2332 x u))) (e547 x (T u x) (T x u) y z)))
theorem e2334 [Identities X] (x y z : X) : ((R x (T y z) (T z y))*(y*z)) = ((x*(T y z))*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (T y z) (T z y))*j)) (e1743 y z))) (e72 x (T y z) (T z y)))
theorem e2335 [Identities X] (x y z u : X) : (((R x y z)*(T u x))*(T x u)) = ((R (R x u x) y z)*(u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*x))) (e2333 x y z u))) (e2334 (R x y z) u x)))
theorem e2336 [Identities X] (x y z u : X) : (((R x y z)*(T u x))*(T x u)) = (((R x y z)*u)*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e2335 x y z u))) (e921 x u x y z))
theorem e2337 [Identities X] (x y : X) : ((T (x*y) x)*(T x y)) = (((R x y x)*y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e1358 x y))) (e2336 x y x y))
theorem e2338 [Identities X] (x y : X) : (((R x y x)*y)*x) = ((x*y)*(R x y x)) :=
  (Eq.trans (Eq.symm (e2337 x y)) (e2319 x y))
theorem e2339 [Identities X] (x y : X) : (b ((R x y x)*y) ((x*y)*(R x y x))) = x :=
  (e117 ((R x y x)*y) x ((x*y)*(R x y x)) (e2338 x y))
theorem e2340 [Identities X] (x y : X) : (L (R x y x) y (R x y x)) = x :=
  (Eq.trans (Eq.symm (e2323 x y)) (e2339 x y))
theorem e2341 (x y : X) : (b (x*(1:X)) (x*y)) = (L y (1:X) x) :=
  (Eq.symm (Eq.trans (e30 y (1:X) x) (congrArg (fun j : X => (b (x*(1:X)) (x*j))) (e8 y))))
theorem e2342 (x y : X) : (b x (x*y)) = (L y (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e11 x))) (e2341 x y))
theorem e2343 (x y : X) : (L x (1:X) y) = x :=
  (Eq.trans (Eq.symm (e2342 y x)) (e9 y x))
theorem e2344 [Identities X] (x y : X) : (s (x*y) (s (x*y) x)) = (x*(b (T x y) x)) :=
  (Eq.trans (e2242 (x*y) x) (congrArg (fun j : X => (x*(b (T x j) x))) (e9 x y)))
theorem e2345 [Identities X] (x y z : X) : (s (x*y) (s (x*y) x)) = (x*z) → (b (T x y) x) = z :=
  fun h1 => (e24 x (b (T x y) x) z (Eq.trans (Eq.symm (e2344 x y)) h1))
theorem e2346 [Identities X] (x y : X) : (s (x*y) (s (x*y) x)) = (x*(K y x)) :=
  (Eq.trans (e2236 (x*y) x) (congrArg (fun j : X => (x*(K j x))) (e9 x y)))
theorem e2347 [Identities X] (x y : X) : (K x y) = (b (T y x) y) :=
  (Eq.symm (e2345 y x (K x y) (e2346 y x)))
theorem e2348 [Identities X] (x y : X) : (K x y) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2347 x y))) (e1741 y x))
theorem e2349 [Identities X] (x y : X) : (T x y) = (x*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2348 x y)))) (e3 x (T x y))))
theorem e2350 [Identities X] (x y : X) : (s (x*y) x) = (y*(K x y)) :=
  (Eq.trans (e2243 x y) (congrArg (fun j : X => (y*j)) (Eq.symm (e2347 x y))))
theorem e2351 [Identities X] (x y z : X) : (s (x*y) (s (z*y) z)) = ((s x (s (z*y) z))*y) :=
  (e718 x (s (z*y) z) y ((s x (s (z*y) z))*y) (s (z*y) z) (e2262 (s x (s (z*y) z)) z y))
theorem e2352 [Identities X] (x y z : X) : (s (x*y) (s (z*y) z)) = ((s x (y*(K z y)))*y) :=
  (Eq.trans (e2351 x y z) (congrArg (fun j : X => ((s x j)*y)) (e2350 z y)))
theorem e2353 [Identities X] (x y z : X) : (s (x*y) (y*(K z y))) = ((s x (y*(K z y)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e2350 z y))) (e2352 x y z))
theorem e2354 [Identities X] (x y : X) : ((K x y)*y) = (y*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1069 x y))) (e23 y (K x y))))
theorem e2355 [Identities X] (x y z : X) : (s ((x*(K y z))*z) (z*(K y z))) = (R x (K y z) z) :=
  (Eq.symm (Eq.trans (e48 x (K y z) z) (congrArg (fun j : X => (s ((x*(K y z))*z) j)) (e2354 y z))))
theorem e2356 [Identities X] (x y z : X) : ((s (x*(K y z)) (z*(K y z)))*z) = (R x (K y z) z) :=
  (Eq.trans (Eq.symm (e2353 (x*(K y z)) z y)) (e2355 x y z))
theorem e2357 [Identities X] (x y z : X) : (R (x*y) (K z y) y) = ((R x y (K z y))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e48 x y (K z y))))) (e2356 (x*y) z y)))
theorem e2358 [Identities X] (x y z u : X) : (R (x*y) (K z y) y) = (u*y) → (R x y (K z y)) = u :=
  fun h1 => (e18 (R x y (K z y)) y u (Eq.trans (Eq.symm (e2357 x y z)) h1))
theorem e2359 [Identities X] (x y z u : X) : ((x*(K y z))*z) = (u*(z*(K y z))) → (R x (K y z) z) = u :=
  fun h1 => (e830 x (K y z) z u (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (u*j)) (e2354 y z)))))
theorem e2360 [Identities X] (x y : X) : (x*(T (b x (1:X)) y)) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2347 (b x (1:X)) y))) (e1739 y x)))
theorem e2361 [Identities X] (x y z : X) : (x*(T (b x y) z)) = (y*(K (b (b y x) (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2360 (b y x) z))) (e254 y x z)))
theorem e2362 [Identities X] (x y z : X) : (((b x (s y z))*x)*z) = (y*(K (b (b y (x*z)) (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2361 (x*z) y x)) (e1189 x z y)))
theorem e2363 [Identities X] (x y z : X) : (((b x (s y z))*x)*z) = (z*((b x (b z y))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*((b x j)*x))) (e43 y z))) (e2153 z x (s y z))))
theorem e2364 [Identities X] (x y z : X) : (x*(K (b (b x (y*z)) (1:X)) y)) = (z*((b y (b z x))*y)) :=
  (Eq.trans (Eq.symm (e2362 y x z)) (e2363 y x z))
theorem e2365 [Identities X] (x y : X) : (x*((b y (b x y))*y)) = (y*(K (b x (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(K (b j (1:X)) y))) (e9 y x))) (e2364 y y x)))
theorem e2366 [Identities X] (x y z u : X) : (((x*y)*(T (b (x*y) x) z))*u) = ((x*y)*(u*(T (b u (L (b y u) y x)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(u*(T (b u j) z)))) (Eq.symm (e209 y u x)))) (e361 (x*y) u x z)))
theorem e2367 [Identities X] (x y z u : X) : ((x*y)*(z*(T (b z (L (b y z) y x)) u))) = ((x*(y*(T (b y (1:X)) u)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e251 x y u))) (e2366 x y u z)))
theorem e2368 [Identities X] (x y z : X) : ((x*y)*((b z (L (b y z) y x))*z)) = ((x*(y*(T (b y (1:X)) z)))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e23 z (b z (L (b y z) y x))))) (e2367 x y z z))
theorem e2369 [Identities X] (x y z : X) : ((x*y)*((b z (L (b y z) y x))*z)) = ((x*(K (b y (1:X)) z))*z) :=
  (Eq.trans (e2368 x y z) (congrArg (fun j : X => ((x*j)*z)) (e2360 y z)))
theorem e2370 [Identities X] (x y z : X) : ((x*y)*(L ((b z (b y z))*z) y x)) = ((x*(K (b y (1:X)) z))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e2230 z (b y z) y x)))) (e2369 x y z))
theorem e2371 [Identities X] (x y z : X) : (x*(y*((b z (b y z))*z))) = ((x*(K (b y (1:X)) z))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2370 x y z)) (e37 x y ((b z (b y z))*z))))
theorem e2372 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) z))*z) = (x*(z*(K (b y (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2365 y z))) (e2371 x y z)))
theorem e2373 [Identities X] (x y z : X) : (R x (K (b y (1:X)) z) z) = x :=
  (e2359 x (b y (1:X)) z x (e2372 x y z))
theorem e2374 [Identities X] (x y z : X) : (R x (K y z) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K j z) z)) (e97 (1:X) y))) (e2373 x (s (1:X) y) z))
theorem e2375 [Identities X] (x y z : X) : (R x y (K z y)) = x :=
  (e2358 x y z x (e2374 (x*y) z y))
theorem e2376 [Identities X] (x y z : X) : ((x*y)*(K z y)) = (x*(y*(K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K z y)))) (e2375 x y z))) (e72 x y (K z y))))
theorem e2377 [Identities X] (x y z : X) : (L (K x y) y z) = (K x y) :=
  (e230 z y (K x y) (K x y) (e2376 z y x))
theorem e2378 [Identities X] (x y z : X) : (b x (y*(T (b y x) z))) = (K (b (b x y) (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2360 (b x y) z)) (e581 x y z)))
theorem e2379 [Identities X] (x y z u : X) : (b (x*y) (x*(z*(T (b z y) u)))) = (K (b (b (x*y) (x*z)) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e257 x z y u))) (e2378 (x*y) (x*z) u))
theorem e2380 [Identities X] (x y z u : X) : (b (x*y) (x*(y*(z*(T (b z (1:X)) u))))) = (K (b (b (x*y) (x*(y*z))) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*j))) (e251 y z u))) (e2379 x y (y*z) u))
theorem e2381 [Identities X] (x y z u : X) : (b (x*y) (x*(y*(z*(T (b z (1:X)) u))))) = (K (b (L z y x) (1:X)) u) :=
  (Eq.trans (e2380 x y z u) (congrArg (fun j : X => (K (b j (1:X)) u)) (Eq.symm (e30 z y x))))
theorem e2382 [Identities X] (x y z u : X) : (b (x*y) (x*(y*(K (b z (1:X)) u)))) = (K (b (L z y x) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*(y*j)))) (e2360 z u))) (e2381 x y z u))
theorem e2383 [Identities X] (x y z u : X) : (L (K (b x (1:X)) y) z u) = (K (b (L x z u) (1:X)) y) :=
  (Eq.trans (e30 (K (b x (1:X)) y) z u) (e2382 u z x y))
theorem e2384 [Identities X] (x y z u : X) : (K (b (L (b x (1:X)) y z) (1:X)) u) = (L (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e1141 x u))) (e2383 (b x (1:X)) u y z)))
theorem e2385 [Identities X] (x y : X) : (K x y) = (b (s (y*x) y) x) :=
  (Eq.symm (Eq.trans (e1703 y x) (Eq.symm (e2347 x y))))
theorem e2386 [Identities X] (x y : X) : (b (x*(K y x)) x) = (K x y) :=
  (Eq.symm (Eq.trans (e2385 x y) (congrArg (fun j : X => (b j x)) (e2350 y x))))
theorem e2387 [Identities X] (x y : X) : ((x*(b y (T y x)))*(b (T y x) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(b y (T y x)))*j)) (e1702 x y))) (e3 (x*(b y (T y x))) x))
theorem e2388 [Identities X] (x y z : X) : (x*((b y (T y z))*(b (T y z) y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1243 y z)))) (e11 x))
theorem e2389 [Identities X] (x y z : X) : ((x*(b y (T y z)))*(b (T y z) y)) = (R x (b y (T y z)) (b (T y z) y)) :=
  (e16 (R x (b y (T y z)) (b (T y z) y)) ((b y (T y z))*(b (T y z) y)) ((x*(b y (T y z)))*(b (T y z) y)) ((x*(b y (T y z)))*(b (T y z) y)) (e72 x (b y (T y z)) (b (T y z) y)) (e2388 ((x*(b y (T y z)))*(b (T y z) y)) y z))
theorem e2390 [Identities X] (x y : X) : (R x (b y (T y x)) (b (T y x) y)) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e2387 x y)) (e2389 x y x)))
theorem e2391 [Identities X] (x y : X) : (R x (b (b (b (x*y) x) (1:X)) (b (b (x*y) x) (K y x))) (b (T (b (b (x*y) x) (1:X)) x) (b (b (x*y) x) (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b (b (b (x*y) x) (1:X)) j) (b (T (b (b (x*y) x) (1:X)) x) (b (b (x*y) x) (1:X))))) (e1889 x y))) (e2390 x (b (b (x*y) x) (1:X))))
theorem e2392 [Identities X] (x y : X) : (R x (K y x) (b (T (b (b (x*y) x) (1:X)) x) (b (b (x*y) x) (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (b (T (b (b (x*y) x) (1:X)) x) (b (b (x*y) x) (1:X))))) (e1906 x y))) (e2391 x y))
theorem e2393 [Identities X] (x y : X) : (R x (K y x) (b (b (x*y) (x*(T (b x (x*y)) x))) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K y x) j)) (e1881 (x*y) x x))) (e2392 x y))
theorem e2394 [Identities X] (x y : X) : (R x (K y x) (b (b (x*y) (x*(T y x))) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K y x) (b (b (x*y) (x*(T j x))) (1:X)))) (e9 x y))) (e2393 x y))
theorem e2395 [Identities X] (x y : X) : (R x (K y x) (b (b (x*y) (y*x)) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K y x) (b (b (x*y) j) (1:X)))) (e23 x y))) (e2394 x y))
theorem e2396 [Identities X] (x y : X) : (R x (K y x) (b (K y x) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K y x) (b j (1:X)))) (Eq.symm (e5 y x)))) (e2395 x y))
theorem e2397 (x y : X) : (b (x*y) (R x y (b y (1:X)))) = (b y (1:X)) :=
  (Eq.symm (e2 (x*y) (b (x*y) (R x y (b y (1:X)))) ((R x y (b y (1:X)))*(y*(b y (1:X)))) (b y (1:X)) (e36 (x*y) (R x y (b y (1:X))) y) (Eq.symm (e72 x y (b y (1:X))))))
theorem e2398 [Identities X] (x y : X) : (b (x*(K y x)) x) = (b (K y x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K y x)) j)) (e2396 x y))) (e2397 x (K y x)))
theorem e2399 [Identities X] (x y : X) : (b (K x y) (1:X)) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e2386 y x)) (e2398 y x)))
theorem e2400 [Identities X] (x y z u : X) : (K x (b (L (b y (1:X)) z u) (1:X))) = (b (L (K y x) z u) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2384 y z u x))) (e2399 (b (L (b y (1:X)) z u) (1:X)) x)))
theorem e2401 [Identities X] (x y : X) : (b (T (b (L (b x (1:X)) x y) (1:X)) y) (b (L (b x (1:X)) x y) (1:X))) = (b (K x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e1893 x y)))) (e1880 (L (b x (1:X)) x y) y)))
theorem e2402 [Identities X] (x y : X) : (T x (b (K y x) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2401 y x))) (e1676 x (b (L (b y (1:X)) y x) (1:X))))
theorem e2403 [Identities X] (x y : X) : ((b (K x y) (1:X))*y) = (y*(b (K x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (K x y) (1:X))*j)) (e2402 y x))) (e23 (b (K x y) (1:X)) y))
theorem e2404 [Identities X] (x y : X) : (b (x*(b (K y x) (1:X))) (b (K y x) (1:X))) = (L (b x (1:X)) x (b (K y x) (1:X))) :=
  (Eq.symm (Eq.trans (e38 x (b (K y x) (1:X))) (congrArg (fun j : X => (b j (b (K y x) (1:X)))) (e2403 y x))))
theorem e2405 [Identities X] (x y : X) : (L (b x (1:X)) x (s (T x y) x)) = (T (s (1:X) x) (T x y)) :=
  (Eq.trans (e110 x (T x y)) (e1873 x y))
theorem e2406 [Identities X] (x y : X) : (T (s (1:X) x) (T x (R y (b y (1:X)) x))) = (L (b x (1:X)) x (b y (s (x*y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (e426 x y))) (e2405 x (R y (b y (1:X)) x))))
theorem e2407 [Identities X] (x y : X) : (L (b x (1:X)) x (b y (s (x*y) x))) = (b x (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1755 x (R y (b y (1:X)) x))) (e2406 x y)))
theorem e2408 [Identities X] (x y : X) : (L (b x (1:X)) x (b (T y x) y)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x (b (T y x) j))) (e65 x y))) (e2407 x (T y x)))
theorem e2409 [Identities X] (x y : X) : (L (b x (1:X)) x (b (K y x) (1:X))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (e2401 y x))) (e2408 x (b (L (b y (1:X)) y x) (1:X))))
theorem e2410 [Identities X] (x y : X) : (b (x*(b (K y x) (1:X))) (b (K y x) (1:X))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2404 x y))) (e2409 x y))
theorem e2411 [Identities X] (x y : X) : (b (b (K x y) y) (b (K x y) (1:X))) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (K x y) (1:X)))) (e1922 y x))) (e2410 y x))
theorem e2412 [Identities X] (x y : X) : ((b (K x y) y)*(b y (1:X))) = (b (K x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (K x y) y)*j)) (e2411 x y))) (e3 (b (K x y) y) (b (K x y) (1:X))))
theorem e2413 (x y : X) : ((R x (b y (1:X)) y)*(K (b y (1:X)) y)) = ((x*(b y (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (b y (1:X)) y)*j)) (Eq.symm (e27 y)))) (e72 x (b y (1:X)) y))
theorem e2414 [Identities X] (x y : X) : ((x*(b (b y (1:X)) (1:X)))*(K (b y (1:X)) y)) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e15 x (b (b y (1:X)) (1:X))))) (e856 (x*(b (b y (1:X)) (1:X))) y)))
theorem e2415 [Identities X] (x y : X) : ((x*(b y (1:X)))*(b (b y (1:X)) (1:X))) = (R x (b y (1:X)) y) :=
  (e16 (R x (b y (1:X)) y) (K (b y (1:X)) y) ((x*(b y (1:X)))*y) ((x*(b y (1:X)))*(b (b y (1:X)) (1:X))) (e2413 x y) (e2414 (x*(b y (1:X))) y))
theorem e2416 [Identities X] (x y : X) : (R (b (K x y) y) (b y (1:X)) y) = ((b (K x y) (1:X))*(b (b y (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b y (1:X)) (1:X)))) (e2412 x y))) (e2415 (b (K x y) y) y)))
theorem e2417 [Identities X] (x y : X) : (s (b (K x y) y) (b (K x y) (1:X))) = y :=
  (e19 y (b (K x y) (1:X)) (b (K x y) y) (e1922 y x))
theorem e2418 [Identities X] (x y : X) : (s (b x (T y (b x (1:X)))) (b x (1:X))) = (b (b x (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (1:X)))) (e466 x y (b x (1:X))))) (e65 (b x (1:X)) (b (b x (1:X)) (b x y))))
theorem e2419 [Identities X] (x y : X) : (s (b (K x y) y) (b (K x y) (1:X))) = (b (b (K x y) (1:X)) (b (K x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (K x y) j) (b (K x y) (1:X)))) (e2402 y x))) (e2418 (K x y) y))
theorem e2420 [Identities X] (x y : X) : (b (b (K x y) (1:X)) (b (K x y) y)) = y :=
  (Eq.symm (Eq.trans (Eq.symm (e2417 x y)) (e2419 x y)))
theorem e2421 [Identities X] (x y z : X) : ((b (K x y) (1:X))*(T y z)) = (b (K x y) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (K x y) (1:X))*(T j z))) (e2420 x y))) (e466 (K x y) y z))
theorem e2422 [Identities X] (x y z : X) : (b (K x y) (T y (b y z))) = ((b (K x y) (1:X))*(b (b y z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (K x y) (1:X))*j)) (e145 y z))) (e2421 x y (b y z))))
theorem e2423 [Identities X] (x y z : X) : ((b (K x y) (1:X))*(b (b y z) z)) = (b (K x y) (b (b y z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e145 y z))) (e2422 x y z)))
theorem e2424 [Identities X] (x y : X) : (R (b (K x y) y) (b y (1:X)) y) = (b (K x y) (b (b y (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2416 x y))) (e2423 x y (1:X)))
theorem e2425 [Identities X] (x y z u : X) : ((x*(K x y))*(R (b (x*(K x y)) (x*y)) z u)) = ((R (R y x (K x y)) z u)*(x*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j z u)*(x*(K x y)))) (e1914 x y))) (e546 (x*y) (x*(K x y)) z u)))
theorem e2426 [Identities X] (x y z u : X) : ((x*(K x y))*(R (b (x*(K x y)) (x*y)) z u)) = (((R y z u)*x)*(K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2425 x y z u))) (e921 y x (K x y) z u))
theorem e2427 [Identities X] (x y z u : X) : (x*((K x y)*(R (b (K x y) y) z u))) = (((R y z u)*x)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2426 x y z u)) (e285 x (K x y) y z u)))
theorem e2428 [Identities X] (x y : X) : (x*((K x y)*(R (b (K x y) y) (b y (1:X)) y))) = (((T y (b y (1:X)))*x)*(K x y)) :=
  (Eq.trans (e2427 x y (b y (1:X)) y) (congrArg (fun j : X => ((j*x)*(K x y))) (e974 y)))
theorem e2429 [Identities X] (x y : X) : (x*((K x y)*(b (K x y) (b (b y (1:X)) (1:X))))) = (((T y (b y (1:X)))*x)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K x y)*j))) (e2424 x y))) (e2428 x y))
theorem e2430 [Identities X] (x y : X) : (K x y) = (b ((T y (b y (1:X)))*x) (x*(b (b y (1:X)) (1:X)))) :=
  (Eq.symm (e874 x (K x y) (b (b y (1:X)) (1:X)) ((T y (b y (1:X)))*x) (K x y) (e2429 x y)))
theorem e2431 (x y z : X) : (b ((T x (b x y))*z) (z*(b (b x y) y))) = (K z (b (b x y) y)) :=
  (Eq.symm (Eq.trans (e5 z (b (b x y) y)) (congrArg (fun j : X => (b j (z*(b (b x y) y)))) (Eq.symm (e1840 x y z)))))
theorem e2432 [Identities X] (x y : X) : (K x (b (b y (1:X)) (1:X))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2430 x y))) (e2431 y (1:X) x)))
theorem e2433 [Identities X] (x y z u : X) : (L (x*(s (y*(b x (1:X))) y)) z u) = (b y (T y (b (L x z u) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1623 (L x z u) y)) (e237 x z u y)))
theorem e2434 [Identities X] (x y z u : X) : (L (b x (T x (b y (1:X)))) z u) = (b x (T x (b (L y z u) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e1623 y x))) (e2433 y x z u))
theorem e2435 [Identities X] (x y z u : X) : (L (b x (T x (b y (1:X)))) z u) = (K x (b (L y z u) (1:X))) :=
  (Eq.trans (e2434 x y z u) (Eq.symm (e2348 x (b (L y z u) (1:X)))))
theorem e2436 [Identities X] (x y z u : X) : (L (K x (b y (1:X))) z u) = (K x (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (Eq.symm (e2348 x (b y (1:X)))))) (e2435 x y z u))
theorem e2437 [Identities X] (x y z u : X) : (K x (b (L (b y (1:X)) z u) (1:X))) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e2432 x y))) (e2436 x (b y (1:X)) z u)))
theorem e2438 [Identities X] (x y z u : X) : (b (L (K x y) z u) (1:X)) = (L (K y x) z u) :=
  (Eq.trans (Eq.symm (e2400 y x z u)) (e2437 y x z u))
theorem e2439 [Identities X] (x y z : X) : (L (K x y) x z) = (b (K y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2377 y x z))) (e2438 y x x z)))
theorem e2440 [Identities X] (x y z : X) : (L (K x y) x z) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2439 x y z))) (e2399 y x))
theorem e2441 [Identities X] (x y z : X) : ((x*y)*(K y z)) = (x*(y*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2440 y z x))) (e37 x y (K y z)))
theorem e2442 [Identities X] (x y z : X) : ((x*y)*(K y z)) = (x*(T y z)) :=
  (Eq.trans (e2441 x y z) (congrArg (fun j : X => (x*j)) (Eq.symm (e2349 y z))))
theorem e2443 [Identities X] (x y z : X) : ((s x y)*(T y z)) = (x*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y z))) (e17 x y))) (e2442 (s x y) y z)))
theorem e2444 [Identities X] (x y z : X) : (((s x y)*(T y z))*y) = (x*(T y z)) :=
  (Eq.trans (e393 (s x y) y z) (congrArg (fun j : X => (j*(T y z))) (e17 x y)))
theorem e2445 [Identities X] (x y z : X) : ((x*(K y z))*y) = (x*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e2443 x y z))) (e2444 x y z))
theorem e2446 [Identities X] (x y z u : X) : (x*(T y z)) = (u*y) → (x*(K y z)) = u :=
  fun h1 => (e18 (x*(K y z)) y u (Eq.trans (e2445 x y z) h1))
theorem e2447 [Identities X] (x y z u : X) : ((x*y)*(K y z)) = (u*y) → (x*(K y z)) = u :=
  fun h1 => (e2446 x y z u (Eq.trans (Eq.symm (e2442 x y z)) h1))
theorem e2448 [Identities X] (x y z u w : X) : (s (x*(y*(T (b y (b x (z*u))) w))) u) = ((s (x*y) u)*(T (b (s (x*y) u) z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (e357 x y (z*u) w))) (e755 (x*y) z u w))
theorem e2449 [Identities X] (x y z u : X) : ((s (x*y) x)*(T (b (s (x*y) x) z) u)) = (s (x*(y*(T (b y (T z x)) u))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*(T (b y j) u))) x)) (Eq.symm (e13 z x)))) (e2448 x y z x u)))
theorem e2450 [Identities X] (x y z : X) : (R (T (s x y) z) y (b y z)) = (b z (x*(b y z))) :=
  (Eq.trans (e55 (s x y) z y (b y z)) (e1180 x y z))
theorem e2451 [Identities X] (x y z : X) : ((b x (y*(b z x)))*x) = (((T (s y z) x)*z)*(b z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2450 y z x))) (e639 (T (s y z) x) z x))
theorem e2452 [Identities X] (x y z : X) : ((b x (y*(b z x)))*x) = ((z*(T (b z y) x))*(b z x)) :=
  (Eq.trans (e2451 x y z) (congrArg (fun j : X => (j*(b z x))) (e100 y z x)))
theorem e2453 [Identities X] (x y z : X) : (((s (x*y) x)*(T (b (s (x*y) x) z) y))*(b (s (x*y) x) y)) = ((b y (z*(b (T x y) x)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (z*j))*y)) (e1703 x y))) (e2452 y z (s (x*y) x))))
theorem e2454 [Identities X] (x y z : X) : ((s (x*(y*(T (b y (T z x)) y))) x)*(b (s (x*y) x) y)) = ((b y (z*(b (T x y) x)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s (x*y) x) y))) (e2449 x y z y))) (e2453 x y z))
theorem e2455 [Identities X] (x y z : X) : ((s (x*((b y (T z x))*y)) x)*(b (s (x*y) x) y)) = ((b y (z*(b (T x y) x)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*j) x)*(b (s (x*y) x) y))) (e23 y (b y (T z x))))) (e2454 x y z))
theorem e2456 [Identities X] (x y z : X) : ((s (x*((b y (T z x))*y)) x)*(b (T x y) x)) = ((b y (z*(b (T x y) x)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*((b y (T z x))*y)) x)*j)) (e1703 x y))) (e2455 x y z))
theorem e2457 [Identities X] (x y z : X) : ((s (x*(T ((b y z)*y) x)) x)*(b (T x y) x)) = ((b y (z*(b (T x y) x)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*j) x)*(b (T x y) x))) (Eq.symm (e2044 y z x)))) (e2456 x y z))
theorem e2458 [Identities X] (x y z : X) : ((b x (y*(b (T z x) z)))*x) = (((b x y)*x)*(b (T z x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T z x) z))) (e65 z ((b x y)*x)))) (e2457 z x y)))
theorem e2459 [Identities X] (x y z : X) : (((b x y)*x)*(b (T z x) z)) = ((b x (y*(K x z)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (y*j))*x)) (Eq.symm (e2347 x z)))) (e2458 x y z)))
theorem e2460 [Identities X] (x y z : X) : ((b x (y*(K x z)))*x) = (((b x y)*x)*(K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x y)*x)*j)) (Eq.symm (e2347 x z)))) (e2459 x y z)))
theorem e2461 [Identities X] (x y z : X) : (b x (y*(K x z))) = ((b x y)*(K x z)) :=
  (Eq.symm (e2447 (b x y) x z (b x (y*(K x z))) (Eq.symm (e2460 x y z))))
theorem e2462 [Identities X] (x y z : X) : (x*((b x y)*(K x z))) = (y*(K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2461 x y z))) (e3 x (y*(K x z))))
theorem e2463 [Identities X] (x y z : X) : ((x*y)*(K x z)) = (x*(y*(K x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*(K x z)))) (e9 x y))) (e2462 x (x*y) z)))
theorem e2464 [Identities X] (x y z : X) : (R x y (K x z)) = x :=
  (e830 x y (K x z) x (e2463 x y z))
theorem e2465 [Identities X] (x y z u w : X) : (((L x y z)*u)*(K x w)) = ((L x y z)*(u*(K x w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(u*(K x w)))) (e2464 x u w))) (e169 x u (K x w) y z)))
theorem e2466 [Identities X] (x y : X) : ((K x y)*(T y x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y x))) (Eq.symm (e2347 x y)))) (e1029 y x))
theorem e2467 [Identities X] (x y z : X) : ((R x (K y z) z)*(z*(K y z))) = ((x*(K y z))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (K y z) z)*j)) (e2354 y z))) (e72 x (K y z) z))
theorem e2468 [Identities X] (x y z : X) : ((x*(K y z))*z) = (x*(z*(K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(K y z)))) (e2374 x y z))) (e2467 x y z)))
theorem e2469 [Identities X] (x y z : X) : (b (x*(K y z)) (x*(z*(K y z)))) = z :=
  (e117 (x*(K y z)) z (x*(z*(K y z))) (e2468 x y z))
theorem e2470 [Identities X] (x y z : X) : (L (T x (K y x)) (K y x) z) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e2469 z y x)) (e151 z (K y x) x)))
theorem e2471 [Identities X] (x y z : X) : (L x (K y x) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K y x) z)) (e1070 x y))) (e2470 x y z))
theorem e2472 [Identities X] (x y z u : X) : ((x*(K y z))*(T z u)) = (x*((K y z)*(T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(T j u))) (e2471 z y x))) (e153 x (K y z) z u))
theorem e2473 [Identities X] (x y z : X) : ((x*(K y z))*(T z y)) = (x*z) :=
  (Eq.trans (e2472 x y z y) (congrArg (fun j : X => (x*j)) (e2466 y z)))
theorem e2474 [Identities X] (x y z : X) : ((x*(K y z))*(K z y)) = x :=
  (e16 x z ((x*(K y z))*(T z y)) ((x*(K y z))*(K z y)) (Eq.symm (e2473 x y z)) (e2445 (x*(K y z)) z y))
theorem e2475 [Identities X] (x y z : X) : (b (x*(K y z)) x) = (K z y) :=
  (e117 (x*(K y z)) (K z y) x (e2474 x y z))
theorem e2476 [Identities X] (x y z u w : X) : (b ((L x y z)*(u*(K x w))) ((L x y z)*u)) = (K w x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((L x y z)*u))) (e2465 x y z u w))) (e2475 ((L x y z)*u) x w))
theorem e2477 [Identities X] (x y z u w : X) : (K x (b (L (b y (1:X)) z u) (1:X))) = (b (w*(L (K y x) z u)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (w*j) w)) (e2384 y z u x))) (e2475 w (b (L (b y (1:X)) z u) (1:X)) x)))
theorem e2478 [Identities X] (x y z u w : X) : (b (x*(L (K y z) u w)) x) = (L (K z y) u w) :=
  (Eq.trans (Eq.symm (e2477 z y u w x)) (e2437 z y u w))
theorem e2479 [Identities X] (x y z u : X) : (b (x*(y*(K z u))) (x*y)) = (L (K u z) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e37 x y (K z u)))) (e2478 (x*y) z u y x))
theorem e2480 [Identities X] (x y z u w : X) : (L (K x y) z (L y u w)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2476 y u w z x)) (e2479 (L y u w) z y x)))
theorem e2481 [Identities X] (x y z : X) : (L (K x y) z y) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) z j)) (e2343 y (1:X)))) (e2480 x y z (1:X) (1:X)))
theorem e2482 (x y z : X) : (L x (s y x) z) = (b (z*(s y x)) (z*y)) :=
  (Eq.trans (e30 x (s y x) z) (congrArg (fun j : X => (b (z*(s y x)) (z*j))) (e17 y x)))
theorem e2483 [Identities X] (x y z : X) : (L (K x (b y z)) (b y z) y) = (K x (b (b z y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e164 y z))) (e2437 x (b y z) (b y z) y)))
theorem e2484 [Identities X] (x y z : X) : (K x (b (b y z) (1:X))) = (K x (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2377 x (b z y) z)) (e2483 x z y)))
theorem e2485 [Identities X] (x y z u : X) : (K x (b (L (b y z) y u) (1:X))) = (K x (b (u*z) (u*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (Eq.symm (e209 y z u)))) (e2484 x (u*y) (u*z)))
theorem e2486 [Identities X] (x y z u w : X) : (K x (b (L (b y z) u w) (1:X))) = (L (K x (b z y)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e2484 x y z))) (e2436 x (b y z) u w)))
theorem e2487 [Identities X] (x y z u : X) : (L (K x (b y z)) z u) = (K x (b (u*y) (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2485 x z y u)) (e2486 x z y z u)))
theorem e2488 [Identities X] (x y z u : X) : (K x (b (y*(s z u)) (y*z))) = (L (K x u) z y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x j) z y)) (e97 z u))) (e2487 x (s z u) z y)))
theorem e2489 [Identities X] (x y z u : X) : (K x (L y (s z y) u)) = (L (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2482 y z u)))) (e2488 x u z y))
theorem e2490 [Identities X] (x y z u : X) : (L (K x y) (z*y) u) = (K x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j u))) (e15 z y))) (e2489 x y (z*y) u)))
theorem e2491 [Identities X] (x y z : X) : (K x (L y z y)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2481 x y (z*y))) (e2490 x y z y)))
theorem e2492 [Identities X] (x y z : X) : (T x (L y z y)) = (x*(K x y)) :=
  (Eq.trans (e2349 x (L y z y)) (congrArg (fun j : X => (x*j)) (e2491 x y z)))
theorem e2493 [Identities X] (x y z : X) : (T x (L y z y)) = (T x y) :=
  (Eq.symm (Eq.trans (e2349 x y) (Eq.symm (e2492 x y z))))
theorem e2494 [Identities X] (x y z : X) : (T x (R y z y)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2340 y z))) (e2493 x (R y z y) z)))
theorem e2495 [Identities X] (x y z : X) : (T x (T y (b y z))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2310 y z))) (e2494 x (T y z) (b y z)))
theorem e2496 [Identities X] (x y z : X) : (T x (T (b y (1:X)) (y*z))) = (T x (T (b y (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2254 y z))) (e2495 x (b y (1:X)) z))
theorem e2497 [Identities X] (x y z : X) : (T (b x (T x (b y (1:X)))) z) = (K x (b (T y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2348 x (b (T y z) (1:X))))) (e1758 x y z)))
theorem e2498 [Identities X] (x y z : X) : (K x (b (T y z) (1:X))) = (T (K x (b y (1:X))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e2348 x (b y (1:X)))))) (e2497 x y z)))
theorem e2499 [Identities X] (x y z : X) : (x*(K y (b (T z x) (1:X)))) = ((K y (b z (1:X)))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2498 y z x)))) (e23 x (K y (b z (1:X)))))
theorem e2500 [Identities X] (x y z : X) : ((K x (b (s y z) (1:X)))*z) = (z*(K x (b (b z y) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*(K x (b j (1:X))))) (e43 y z))) (e2499 z x (s y z))))
theorem e2501 [Identities X] (x y z u : X) : (x*(K y z)) = u → (u*(K z y)) = x :=
  fun h1 => (e18 (u*(K z y)) (K y z) x (Eq.trans (e2474 u z y) (Eq.symm h1)))
theorem e2502 [Identities X] (x y z : X) : (L (K (b x y) z) (b x y) x) = (b y (x*(T (b x y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x y) x)) (Eq.symm (e2348 (b x y) z)))) (e215 x y (T (b x y) z)))
theorem e2503 [Identities X] (x y z : X) : (b x (y*(T (b y x) z))) = (K (b y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2440 (b y x) z y)) (e2502 y x z)))
theorem e2504 [Identities X] (x y z : X) : (K (b (b x y) (1:X)) z) = (K (b y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2503 x y z)) (e2378 x y z)))
theorem e2505 [Identities X] (x y z u : X) : (K (b (L (b x y) x z) (1:X)) u) = (K (b (z*y) (z*x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) u)) (Eq.symm (e209 x y z)))) (e2504 (z*x) (z*y) u))
theorem e2506 [Identities X] (x y z u w : X) : (K (b (L (b x y) z u) (1:X)) w) = (L (K (b y x) w) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e2504 x y w))) (e2383 (b x y) w z u)))
theorem e2507 [Identities X] (x y z u : X) : (L (K (b x y) z) y u) = (K (b (u*x) (u*y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2505 y x u z)) (e2506 y x y u z)))
theorem e2508 [Identities X] (x y z u : X) : (K (b (x*(s y z)) (x*y)) u) = (L (K z u) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j u) y x)) (e97 y z))) (e2507 (s y z) y u x)))
theorem e2509 [Identities X] (x y z u : X) : (K (L x (s y x) z) u) = (L (K x u) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e2482 x y z)))) (e2508 z y x u))
theorem e2510 [Identities X] (x y z u : X) : (L (K x y) (z*x) u) = (K (L x z u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j u) y)) (e15 z x))) (e2509 x (z*x) u y)))
theorem e2511 [Identities X] (x y z : X) : (L (K x y) z x) = (K x y) :=
  (e230 x z (K x y) (K x y) (e2463 x z y))
theorem e2512 [Identities X] (x y z : X) : (K (L x y x) z) = (K x z) :=
  (Eq.trans (Eq.symm (e2510 x z y x)) (e2511 x z (y*x)))
theorem e2513 [Identities X] (x y z : X) : (K (R x y x) z) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2340 x y))) (e2512 (R x y x) y z)))
theorem e2514 [Identities X] (x y z : X) : (K (T x (b x y)) z) = (K (T x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2310 x y))) (e2513 (T x y) (b x y) z))
theorem e2515 [Identities X] (x y z : X) : (K (b (b x y) y) z) = (K (T x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e145 x y))) (e2514 x y z))
theorem e2516 [Identities X] (x y z : X) : (x*(T (b x y) z)) = (y*(K (b x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x y) z))) (e3 x y))) (e2442 x (b x y) z)))
theorem e2517 [Identities X] (x y z : X) : ((K (s x y) z)*x) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e2347 (s x y) z)))) (e2032 z x y))
theorem e2518 [Identities X] (x y z : X) : ((K (s x y) z)*x) = (x*(K (b y x) z)) :=
  (Eq.trans (e2517 x y z) (e2516 y x z))
theorem e2519 [Identities X] (x y z : X) : (T (K (s x y) z) x) = (K (b y x) z) :=
  (e25 x (K (b y x) z) (K (s x y) z) (Eq.symm (e2518 x y z)))
theorem e2520 [Identities X] (x y z : X) : (K (b (b x y) y) z) = (T (K x z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K j z) y)) (e165 y x))) (e2519 y (b x y) z)))
theorem e2521 [Identities X] (x y z : X) : (K (T x y) z) = (T (K x z) y) :=
  (Eq.trans (Eq.symm (e2515 x y z)) (e2520 x y z))

end AimBound.Cert
