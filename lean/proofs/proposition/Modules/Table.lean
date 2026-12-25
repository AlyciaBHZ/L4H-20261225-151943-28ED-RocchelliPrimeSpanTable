import Verify
namespace PrimeSpan

def offsets (p : ℕ) : ℕ × ℕ :=
  match p with
  | 3 => (2,5)
  | 5 => (3,7)
  | 7 => (5,11)
  | 11 => (7,13)
  | 13 => (11,17)
  | 17 => (13,19)
  | 19 => (17,23)
  | 23 => (19,29)
  | 29 => (23,31)
  | 31 => (29,37)
  | 37 => (31,41)
  | 41 => (37,43)
  | 43 => (41,47)
  | 47 => (43,53)
  | 53 => (47,59)
  | 59 => (53,61)
  | 61 => (59,67)
  | 67 => (61,71)
  | 71 => (67,73)
  | 73 => (71,79)
  | 79 => (73,83)
  | 83 => (79,89)
  | 89 => (83,97)
  | 97 => (89,101)
  | 101 => (97,103)
  | 103 => (101,107)
  | 107 => (103,109)
  | 109 => (107,113)
  | 113 => (109,127)
  | 127 => (113,131)
  | 131 => (127,137)
  | 137 => (131,139)
  | 139 => (137,149)
  | 149 => (139,151)
  | 151 => (149,157)
  | 157 => (151,163)
  | 163 => (157,167)
  | 167 => (163,173)
  | 173 => (167,179)
  | 179 => (173,181)
  | 181 => (179,191)
  | 191 => (181,193)
  | 193 => (191,197)
  | 197 => (193,199)
  | 199 => (197,211)
  | 211 => (199,223)
  | 223 => (211,227)
  | 227 => (223,229)
  | 229 => (227,233)
  | 233 => (229,239)
  | 239 => (233,241)
  | 241 => (239,251)
  | 251 => (241,257)
  | 257 => (251,263)
  | 263 => (257,269)
  | 269 => (263,271)
  | 271 => (269,277)
  | 277 => (271,281)
  | 281 => (277,283)
  | 283 => (281,293)
  | 293 => (283,307)
  | 307 => (293,311)
  | 311 => (307,313)
  | 313 => (311,317)
  | 317 => (313,331)
  | 331 => (317,337)
  | 337 => (331,347)
  | 347 => (337,349)
  | 349 => (347,353)
  | 353 => (349,359)
  | 359 => (353,367)
  | 367 => (359,373)
  | 373 => (367,379)
  | 379 => (373,383)
  | 383 => (379,389)
  | 389 => (383,397)
  | 397 => (389,401)
  | 401 => (397,409)
  | 409 => (401,419)
  | 419 => (409,421)
  | 421 => (419,431)
  | 431 => (421,433)
  | 433 => (431,439)
  | 439 => (433,443)
  | 443 => (439,449)
  | 449 => (443,457)
  | 457 => (449,461)
  | 461 => (457,463)
  | 463 => (461,467)
  | 467 => (463,479)
  | 479 => (467,487)
  | 487 => (479,491)
  | 491 => (487,499)
  | 499 => (491,503)
  | 503 => (499,509)
  | 509 => (503,521)
  | 521 => (509,523)
  | 523 => (521,541)
  | 541 => (523,547)
  | 547 => (541,557)
  | 557 => (547,563)
  | 563 => (557,569)
  | 569 => (563,571)
  | 571 => (569,577)
  | 577 => (571,587)
  | 587 => (577,593)
  | 593 => (587,599)
  | 599 => (593,601)
  | 601 => (599,607)
  | 607 => (601,613)
  | 613 => (607,617)
  | 617 => (613,619)
  | 619 => (617,631)
  | 631 => (619,641)
  | 641 => (631,643)
  | 643 => (641,647)
  | 647 => (643,653)
  | 653 => (647,659)
  | _ => (0,0)

def row (p : ℕ) : Bool := check p (offsets p).1 (offsets p).2

lemma good (p : ℕ) (h : row p = true) : p ∈ rocSpanList ↔ rocShortSpan p :=
  valid p _ _ h

lemma part0 : (List.range 50).all (fun j => row (0+j)) = true := by decide +kernel

lemma part50 : (List.range 50).all (fun j => row (50+j)) = true := by decide +kernel

lemma part100 : (List.range 50).all (fun j => row (100+j)) = true := by decide +kernel

lemma part150 : (List.range 50).all (fun j => row (150+j)) = true := by decide +kernel

lemma part200 : (List.range 50).all (fun j => row (200+j)) = true := by decide +kernel

lemma part250 : (List.range 50).all (fun j => row (250+j)) = true := by decide +kernel

lemma part300 : (List.range 50).all (fun j => row (300+j)) = true := by decide +kernel

lemma part350 : (List.range 50).all (fun j => row (350+j)) = true := by decide +kernel

lemma part400 : (List.range 50).all (fun j => row (400+j)) = true := by decide +kernel

lemma part450 : (List.range 50).all (fun j => row (450+j)) = true := by decide +kernel

lemma part500 : (List.range 50).all (fun j => row (500+j)) = true := by decide +kernel

lemma part550 : (List.range 50).all (fun j => row (550+j)) = true := by decide +kernel

lemma part600 : (List.range 50).all (fun j => row (600+j)) = true := by decide +kernel

lemma part650 : (List.range 4).all (fun j => row (650+j)) = true := by decide +kernel

lemma certified (p : ℕ) (h : p ≤ 653) : row p = true := by
  by_cases h0 : p < 50
  · have e := List.all_eq_true.mp part0 (p-0) (List.mem_range.mpr (by omega))
    change row (0+(p-0)) = true at e
    rwa [show 0+(p-0)=p by omega] at e
  by_cases h50 : p < 100
  · have e := List.all_eq_true.mp part50 (p-50) (List.mem_range.mpr (by omega))
    change row (50+(p-50)) = true at e
    rwa [show 50+(p-50)=p by omega] at e
  by_cases h100 : p < 150
  · have e := List.all_eq_true.mp part100 (p-100) (List.mem_range.mpr (by omega))
    change row (100+(p-100)) = true at e
    rwa [show 100+(p-100)=p by omega] at e
  by_cases h150 : p < 200
  · have e := List.all_eq_true.mp part150 (p-150) (List.mem_range.mpr (by omega))
    change row (150+(p-150)) = true at e
    rwa [show 150+(p-150)=p by omega] at e
  by_cases h200 : p < 250
  · have e := List.all_eq_true.mp part200 (p-200) (List.mem_range.mpr (by omega))
    change row (200+(p-200)) = true at e
    rwa [show 200+(p-200)=p by omega] at e
  by_cases h250 : p < 300
  · have e := List.all_eq_true.mp part250 (p-250) (List.mem_range.mpr (by omega))
    change row (250+(p-250)) = true at e
    rwa [show 250+(p-250)=p by omega] at e
  by_cases h300 : p < 350
  · have e := List.all_eq_true.mp part300 (p-300) (List.mem_range.mpr (by omega))
    change row (300+(p-300)) = true at e
    rwa [show 300+(p-300)=p by omega] at e
  by_cases h350 : p < 400
  · have e := List.all_eq_true.mp part350 (p-350) (List.mem_range.mpr (by omega))
    change row (350+(p-350)) = true at e
    rwa [show 350+(p-350)=p by omega] at e
  by_cases h400 : p < 450
  · have e := List.all_eq_true.mp part400 (p-400) (List.mem_range.mpr (by omega))
    change row (400+(p-400)) = true at e
    rwa [show 400+(p-400)=p by omega] at e
  by_cases h450 : p < 500
  · have e := List.all_eq_true.mp part450 (p-450) (List.mem_range.mpr (by omega))
    change row (450+(p-450)) = true at e
    rwa [show 450+(p-450)=p by omega] at e
  by_cases h500 : p < 550
  · have e := List.all_eq_true.mp part500 (p-500) (List.mem_range.mpr (by omega))
    change row (500+(p-500)) = true at e
    rwa [show 500+(p-500)=p by omega] at e
  by_cases h550 : p < 600
  · have e := List.all_eq_true.mp part550 (p-550) (List.mem_range.mpr (by omega))
    change row (550+(p-550)) = true at e
    rwa [show 550+(p-550)=p by omega] at e
  by_cases h600 : p < 650
  · have e := List.all_eq_true.mp part600 (p-600) (List.mem_range.mpr (by omega))
    change row (600+(p-600)) = true at e
    rwa [show 600+(p-600)=p by omega] at e
  by_cases h650 : p < 654
  · have e := List.all_eq_true.mp part650 (p-650) (List.mem_range.mpr (by omega))
    change row (650+(p-650)) = true at e
    rwa [show 650+(p-650)=p by omega] at e
  omega

theorem sorted : rocSpanList.Pairwise (· < ·) := by decide +kernel

theorem small : rocSpanList.all (fun n => decide (n ≤ 653)) = true := by decide +kernel
end PrimeSpan
