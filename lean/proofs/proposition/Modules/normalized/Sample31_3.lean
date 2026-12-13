import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 17897639760 =
      [0, 7285037760, 7394587200, 10133323200, 11803952160, 12187375200, 12187375200, 28619791200, 28893664800, 33576903360, 37383746400, 39848608800, 40012932960, 45490404960, 45545179680, 53569676160, 56993096160, 57321744480, 61566785280, 71015424480, 71234523360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 3 17897639760 = 16432416000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 3 0 16432416000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 3 1 16432416000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 3 2 16432416000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 3 3 16432416000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 3 4 16432416000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 3 5 16432416000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 3 6 16432416000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 3 7 16432416000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 3 8 16432416000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 3 9 16432416000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 3 10 16432416000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 3 11 16432416000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 3 12 16432416000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 3 13 16432416000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 3 14 16432416000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 3 15 16432416000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 3 16 16432416000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 3 17 16432416000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 3 18 16432416000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 3 19 16432416000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 3 20 16432416000 = true := by
  decide +kernel

theorem exactSample_31_3 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16432416000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 3 (by decide) 16432416000 17897639760 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
