import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Adapted from FormalConjectures/ErdosProblems/1204.lean at
-- 9bc65daced6ad17f08f3fada894af359ce75c38b.

/-- A finite set is admissible when it omits a residue class modulo every prime. -/
def e1204IsAdmissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ S, (a : ZMod p) ≠ r

/-- The minimum possible largest term of an admissible set of positive size. -/
noncomputable def e1204MinLargestTerm (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset ℕ, S.card = k ∧ e1204IsAdmissible S ∧ ∀ a ∈ S, a ≤ m}

/-- Published exact minima for sizes 1 through 342, in order. -/
def e1204ExactLargestTerms : List ℕ :=
  [
    0, 2, 6, 8, 12, 16, 20, 26, 30, 32, 36, 42,
    48, 50, 56, 60, 66, 70, 76, 80, 84, 90, 94, 100,
    110, 114, 120, 126, 130, 136, 140, 146, 152, 156, 158, 162,
    168, 176, 182, 186, 188, 196, 200, 210, 212, 216, 226, 236,
    240, 246, 252, 254, 264, 270, 272, 278, 282, 288, 300, 304,
    310, 320, 324, 330, 336, 342, 350, 356, 366, 370, 378, 384,
    390, 392, 398, 410, 420, 422, 426, 432, 438, 446, 450, 452,
    462, 470, 476, 482, 486, 494, 504, 506, 512, 516, 518, 530,
    536, 546, 552, 558, 572, 576, 578, 590, 600, 602, 606, 612,
    616, 628, 634, 640, 646, 654, 656, 662, 672, 680, 686, 692,
    702, 708, 714, 722, 732, 740, 746, 750, 760, 768, 774, 780,
    784, 794, 804, 808, 812, 816, 818, 828, 840, 842, 848, 856,
    864, 872, 878, 882, 892, 902, 908, 912, 926, 930, 934, 946,
    952, 960, 970, 974, 986, 990, 998, 1002, 1012, 1022, 1026, 1032,
    1036, 1044, 1050, 1058, 1066, 1070, 1074, 1082, 1086, 1104, 1110, 1120,
    1124, 1130, 1142, 1146, 1150, 1162, 1168, 1176, 1182, 1188, 1194, 1200,
    1204, 1210, 1218, 1230, 1238, 1258, 1262, 1266, 1274, 1280, 1290, 1302,
    1308, 1316, 1320, 1328, 1332, 1338, 1344, 1350, 1352, 1358, 1364, 1370,
    1374, 1380, 1386, 1392, 1404, 1412, 1416, 1432, 1440, 1448, 1456, 1462,
    1470, 1476, 1482, 1486, 1494, 1508, 1512, 1522, 1530, 1536, 1552, 1560,
    1564, 1570, 1580, 1590, 1596, 1604, 1610, 1620, 1630, 1636, 1644, 1650,
    1656, 1666, 1672, 1680, 1686, 1692, 1700, 1706, 1716, 1720, 1728, 1736,
    1746, 1752, 1760, 1764, 1772, 1782, 1790, 1796, 1802, 1812, 1822, 1826,
    1836, 1842, 1848, 1854, 1862, 1870, 1876, 1882, 1890, 1894, 1900, 1914,
    1920, 1926, 1932, 1940, 1944, 1962, 1966, 1980, 1986, 1992, 2000, 2010,
    2016, 2022, 2026, 2034, 2046, 2050, 2060, 2064, 2072, 2076, 2086, 2100,
    2102, 2108, 2124, 2132, 2136, 2144, 2148, 2154, 2166, 2174, 2178, 2190,
    2200, 2204, 2210, 2220, 2226, 2230, 2244, 2252, 2256, 2262, 2266, 2270,
    2286, 2298, 2300, 2310, 2322, 2328
  ]

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 342 →
    e1204MinLargestTerm k = e1204ExactLargestTerms.getD (k - 1) 0
