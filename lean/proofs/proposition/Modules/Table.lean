import Target
namespace SpanTable
def neighbors (p : ℕ) : ℕ × ℕ :=
  let w := (0xa1e930000000000000000000000000a0e8d000000000000000a0687000009de830000000000000000000000000000000000000000000009ae8100000000000000000000000000000000000000000000000000000009a677000009966b00000000000000097e69000000000000000000000000096665000000000000000000000000095e5f0000094659000000000000000000000000092e570000000000000000000000000906510000000000000000000000000000000000000000000008ee4b00000000000000000000000008e641000008ce3b00000000000000000000000008b639000000000000000000000000088e330000000000000000000000000000000000000000000008762d000000000000000000000000082e2300000000000000000000000000000000000000000000000000000000000000000000000000000000000008261d000007f60b00000000000000000000000000000000000000000000000000000007de0900000000000000000000000007cdfd0000000000000007adf70000000000000000000000000000000000079df300000000000000077deb0000000000000000000000000000000000074de7000000000000000000000000000000000000000000000000000000073ddf000000000000000735d300000725cf000000000000000705cd000000000000000000000000000000000006edc900000000000000000000000006ddc10000000000000006c5bb00000000000000000000000006bdb700000695b100000000000000000000000000000000000000000000068daf00000665a5000000000000000000000000000000000000000000000645a3000000000000000000000000000000000006359900000000000000061591000000000000000000000000000000000005fd8d00000000000000000000000005ed850000000000000005d57f00000000000000000000000005bd7b000000000000000000000000059d75000000000000000000000000000000000005856f00000000000000000000000005756700000000000000056d61000005455d00000000000000000000000000000000000000000000052d5b00000000000000000000000004f551000000000000000000000000000000000000000000000000000000000000000004e54b0000000000000004dd3d000004cd39000000000000000495370000000000000000000000000000000000000000000000000000000000000000046d3300000000000000000000000000000000000000000000046525000004551b00000000000000043d190000000000000000000000000435150000041d0f00000000000000000000000004050d00000000000000000000000003ed0700000000000000000000000003c5010000000000000000000000000000000000000000000003bcfb000003a4f10000000000000000000000000394ef00000000000000038ce90000037ce500000000000000034ce3000000000000000000000000000000000000000000000000000000031cdf0000000000000000000000000000000000000000000000000000000314d300000304c70000000000000002fcc5000002d4c10000000000000000000000000000000000000000000002ccbf000002b4b5000000000000000000000000029cb3000000000000000000000000028cad000000000000000274a7000000000000000000000000025ca300000000000000000000000002549d0000022c97000000000000000000000000000000000000000000000224950000020c8b00000000000000000000000001fc890000000000000001c483000000000000000000000000000000000000000000000000000000000000000001b47f0000000000000001ac710000019c6d0000000000000001946b0000018467000000000000000164650000000000000000000000000000000000014c61000000000000000000000000013c5900000000000000012453000000000000000000000000011c4f0000010c490000000000000000f44700000000000000000000000000ec43000000d43d00000000000000000000000000bc3b00000000000000000000000000ac350000000000000000a42f000000942b00000000000000007c290000000000000000000000000074250000005c1f000000000000000000000000004c1d00000000000000004417000000341300000000000000002c110000001c0d0000000000000000140b0000000c070000000805000000000000000 : ℕ) >>> (20*p)
  (w/1024%1024,w%1024)
def gap (a b : ℕ) : Bool :=
  (List.range (b-a-1)).all (fun j => !decide (a+1+j).Prime)
def check (p : ℕ) : Bool :=
  let (q,r) := neighbors p
  let bit := decide (p ∈ rocSpanList)
  if p ≤ 2 ∨ ¬p.Prime then !bit
  else decide q.Prime && decide r.Prime && decide (q < p) && decide (p < r)
    && gap q p && gap p r &&
    (if bit then decide (271829^(r-q) < p^2 * 100000^(r-q))
     else decide (p^2 * 100000^(r-q) ≤ 271828^(r-q)))
theorem combine {i a b : ℕ}
    (l : (List.range' i a).all check = true)
    (r : (List.range' (i+a) b).all check = true) :
    (List.range' i (a+b)).all check = true := by
  rw [← List.range'_append_1, List.all_append, l, r]; rfl
theorem part0to20 : (List.range' 0 20).all check = true := by decide +kernel
theorem part20to40 : (List.range' 20 20).all check = true := by decide +kernel
theorem part0to40 : (List.range' 0 40).all check = true := combine (i:=0) (a:=20) (b:=20) part0to20 part20to40
theorem part40to60 : (List.range' 40 20).all check = true := by decide +kernel
theorem part60to81 : (List.range' 60 21).all check = true := by decide +kernel
theorem part40to81 : (List.range' 40 41).all check = true := combine (i:=40) (a:=20) (b:=21) part40to60 part60to81
theorem part0to81 : (List.range' 0 81).all check = true := combine (i:=0) (a:=40) (b:=41) part0to40 part40to81
theorem part81to101 : (List.range' 81 20).all check = true := by decide +kernel
theorem part101to122 : (List.range' 101 21).all check = true := by decide +kernel
theorem part81to122 : (List.range' 81 41).all check = true := combine (i:=81) (a:=20) (b:=21) part81to101 part101to122
theorem part122to142 : (List.range' 122 20).all check = true := by decide +kernel
theorem part142to163 : (List.range' 142 21).all check = true := by decide +kernel
theorem part122to163 : (List.range' 122 41).all check = true := combine (i:=122) (a:=20) (b:=21) part122to142 part142to163
theorem part81to163 : (List.range' 81 82).all check = true := combine (i:=81) (a:=41) (b:=41) part81to122 part122to163
theorem part0to163 : (List.range' 0 163).all check = true := combine (i:=0) (a:=81) (b:=82) part0to81 part81to163
theorem part163to183 : (List.range' 163 20).all check = true := by decide +kernel
theorem part183to204 : (List.range' 183 21).all check = true := by decide +kernel
theorem part163to204 : (List.range' 163 41).all check = true := combine (i:=163) (a:=20) (b:=21) part163to183 part183to204
theorem part204to224 : (List.range' 204 20).all check = true := by decide +kernel
theorem part224to245 : (List.range' 224 21).all check = true := by decide +kernel
theorem part204to245 : (List.range' 204 41).all check = true := combine (i:=204) (a:=20) (b:=21) part204to224 part224to245
theorem part163to245 : (List.range' 163 82).all check = true := combine (i:=163) (a:=41) (b:=41) part163to204 part204to245
theorem part245to265 : (List.range' 245 20).all check = true := by decide +kernel
theorem part265to286 : (List.range' 265 21).all check = true := by decide +kernel
theorem part245to286 : (List.range' 245 41).all check = true := combine (i:=245) (a:=20) (b:=21) part245to265 part265to286
theorem part286to306 : (List.range' 286 20).all check = true := by decide +kernel
theorem part306to327 : (List.range' 306 21).all check = true := by decide +kernel
theorem part286to327 : (List.range' 286 41).all check = true := combine (i:=286) (a:=20) (b:=21) part286to306 part306to327
theorem part245to327 : (List.range' 245 82).all check = true := combine (i:=245) (a:=41) (b:=41) part245to286 part286to327
theorem part163to327 : (List.range' 163 164).all check = true := combine (i:=163) (a:=82) (b:=82) part163to245 part245to327
theorem part0to327 : (List.range' 0 327).all check = true := combine (i:=0) (a:=163) (b:=164) part0to163 part163to327
theorem part327to347 : (List.range' 327 20).all check = true := by decide +kernel
theorem part347to367 : (List.range' 347 20).all check = true := by decide +kernel
theorem part327to367 : (List.range' 327 40).all check = true := combine (i:=327) (a:=20) (b:=20) part327to347 part347to367
theorem part367to387 : (List.range' 367 20).all check = true := by decide +kernel
theorem part387to408 : (List.range' 387 21).all check = true := by decide +kernel
theorem part367to408 : (List.range' 367 41).all check = true := combine (i:=367) (a:=20) (b:=21) part367to387 part387to408
theorem part327to408 : (List.range' 327 81).all check = true := combine (i:=327) (a:=40) (b:=41) part327to367 part367to408
theorem part408to428 : (List.range' 408 20).all check = true := by decide +kernel
theorem part428to449 : (List.range' 428 21).all check = true := by decide +kernel
theorem part408to449 : (List.range' 408 41).all check = true := combine (i:=408) (a:=20) (b:=21) part408to428 part428to449
theorem part449to469 : (List.range' 449 20).all check = true := by decide +kernel
theorem part469to490 : (List.range' 469 21).all check = true := by decide +kernel
theorem part449to490 : (List.range' 449 41).all check = true := combine (i:=449) (a:=20) (b:=21) part449to469 part469to490
theorem part408to490 : (List.range' 408 82).all check = true := combine (i:=408) (a:=41) (b:=41) part408to449 part449to490
theorem part327to490 : (List.range' 327 163).all check = true := combine (i:=327) (a:=81) (b:=82) part327to408 part408to490
theorem part490to510 : (List.range' 490 20).all check = true := by decide +kernel
theorem part510to531 : (List.range' 510 21).all check = true := by decide +kernel
theorem part490to531 : (List.range' 490 41).all check = true := combine (i:=490) (a:=20) (b:=21) part490to510 part510to531
theorem part531to551 : (List.range' 531 20).all check = true := by decide +kernel
theorem part551to572 : (List.range' 551 21).all check = true := by decide +kernel
theorem part531to572 : (List.range' 531 41).all check = true := combine (i:=531) (a:=20) (b:=21) part531to551 part551to572
theorem part490to572 : (List.range' 490 82).all check = true := combine (i:=490) (a:=41) (b:=41) part490to531 part531to572
theorem part572to592 : (List.range' 572 20).all check = true := by decide +kernel
theorem part592to613 : (List.range' 592 21).all check = true := by decide +kernel
theorem part572to613 : (List.range' 572 41).all check = true := combine (i:=572) (a:=20) (b:=21) part572to592 part592to613
theorem part613to633 : (List.range' 613 20).all check = true := by decide +kernel
theorem part633to654 : (List.range' 633 21).all check = true := by decide +kernel
theorem part613to654 : (List.range' 613 41).all check = true := combine (i:=613) (a:=20) (b:=21) part613to633 part633to654
theorem part572to654 : (List.range' 572 82).all check = true := combine (i:=572) (a:=41) (b:=41) part572to613 part613to654
theorem part490to654 : (List.range' 490 164).all check = true := combine (i:=490) (a:=82) (b:=82) part490to572 part572to654
theorem part327to654 : (List.range' 327 327).all check = true := combine (i:=327) (a:=163) (b:=164) part327to490 part490to654
theorem part0to654 : (List.range' 0 654).all check = true := combine (i:=0) (a:=327) (b:=327) part0to327 part327to654
theorem table : (List.range 654).all check = true := by
  rw [List.range_eq_range']; exact part0to654
theorem bounded : ∀ p ∈ rocSpanList, p ≤ 653 := by decide +kernel
theorem ordered (i j : ℕ) (lt : i < j) (b : j < 57) :
    rocSpanList.getD i 0 < rocSpanList.getD j 0 := by
  have ord : rocSpanList.Pairwise (· < ·) := by decide +kernel
  have len : rocSpanList.length = 57 := by decide
  have a : i < rocSpanList.length := by omega
  have c : j < rocSpanList.length := by omega
  rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ c]
  exact List.pairwise_iff_getElem.mp ord i j a c lt
end SpanTable
